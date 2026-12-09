import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordModel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Candidate native syntax. Each record describes exactly one constant-arity
gate or one paid input-preparation query. Pure expected words and Plan values
below are specifications; the machine must actually construct their bytes. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix
abbrev Bits := List Bool

inductive Opcode where
  | h (wire : ℕ)
  | x (wire : ℕ)
  | t (wire : ℕ)
  | tdg (wire : ℕ)
  | rzPi (wire : ℕ)
  | cx (control target : ℕ)
  | rotation (label : Fin 2) (cosine sine denominator : ℕ) (adjoint : Bool)
  | pauli (label : Fin 2) (wire : ℕ) (axis : Fin 4)
  | phase (first second third : Fin 4) (adjoint : Bool)
  | mark
  | forward
  | backward
  deriving DecidableEq, Repr

def Opcode.fields : Opcode → List ℕ
  | .h w => [1,w]
  | .x w => [2,w]
  | .t w => [3,w]
  | .tdg w => [4,w]
  | .rzPi w => [5,w]
  | .cx c target => [6,c,target]
  | .rotation j c s d a => [7,j.val,c,s,d,if a then 1 else 0]
  | .pauli j w a => [8,j.val,w,a.val]
  | .phase a b c inv => [9,a.val,b.val,c.val,if inv then 1 else 0]
  | .mark => [10]
  | .forward => [11]
  | .backward => [12]

def encodeOpcode (op : Opcode) : Bits := op.fields.flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits
def encodeBlock (ops : List Opcode) : Bits := ops.flatMap encodeOpcode
def header (n : ℕ) : Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n
def encode (n : ℕ) (ops : List Opcode) : Bits :=
  header n ++ encodeBlock ops ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0

def Opcode.adjoint : Opcode → Opcode
  | .h w => .h w
  | .x w => .x w
  | .t w => .tdg w
  | .tdg w => .t w
  | .rzPi w => .rzPi w
  | .cx c target => .cx c target
  | .rotation j c s d a => .rotation j c s d (!a)
  | .pauli j w a => .pauli j w a
  | .phase a b c inv => .phase a b c (!inv)
  | .mark => .mark
  | .forward => .backward
  | .backward => .forward

def adjoint (ops : List Opcode) : List Opcode := ops.reverse.map Opcode.adjoint

def Opcode.Legal (n : ℕ) : Opcode → Prop
  | .h w | .x w | .t w | .tdg w | .rzPi w => w < 2*n+3
  | .cx c target => c < 2*n+3 ∧ target < 2*n+3 ∧ c ≠ target
  | .rotation _ c s d _ => 0 < d ∧ c*c+s*s=d*d
  | .pauli _ w _ => 2 ≤ w ∧ w < 2+n
  | .phase _ _ _ _ | .mark | .forward | .backward => True

def Legal (n : ℕ) (ops : List Opcode) : Prop := ∀ op ∈ ops, op.Legal n

def pauliBits {n : ℕ} (p : Fin n → Fin 4) : Bits :=
  (List.ofFn p).flatMap (fun a => [a.val.testBit 0,a.val.testBit 1])
def basisBits {n : ℕ} (i₀ : Reg n) : Bits := List.ofFn i₀

/-- Every field is physically framed; the first field is exactly the old
numeric stream, not a precomputed schedule or an initial backend table. -/
def combinedInput (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : Bits :=
  [rawScheduleInputStream A Ω T E Z,n.bits,pauliBits p,pauliBits q,
    basisBits i₀,rounds.bits].flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed

def appendCopies : List ℕ → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Plan
  | [] => .literal []
  | i::is => .append (.copy i) (appendCopies is)

/-- Only fixed syntax is literal. All seven byte buffers and the round bits
must be produced and framed by the actual preceding machine. -/
def fixedPlan : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Plan :=
  .append (.copy 0)
    (.append (.repeat (.parameter 7) (appendCopies [1,5,3,6,2,4]))
      (.append (appendCopies [1,5]) (.literal (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0))))

def toffoli (a b target : ℕ) : List Opcode :=
  [.h target,.cx b target,.tdg target,.cx a target,.t target,
   .cx b target,.tdg target,.cx a target,.t b,.t target,.h target,
   .cx a b,.t a,.tdg b,.cx a b]

def andStage (m stage : ℕ) : List Opcode :=
  if stage=0 then toffoli 0 1 m
  else toffoli (stage+1) (m+stage-1) (m+stage)

def andSteps (m : ℕ) : List Opcode :=
  (List.range (m-1)).flatMap (andStage m)

def zeroReflectionSteps (m : ℕ) : List Opcode :=
  if m=0 then [] else if m=1 then [.rzPi 0] else
    (List.range m).map Opcode.x ++ andSteps m ++ [.rzPi (2*m-2)] ++
      adjoint (andSteps m) ++ (List.range m).map Opcode.x ++
      [.x m,.rzPi m,.x m]

def sourceFlips {n : ℕ} (i₀ : Reg n) : List Opcode :=
  (List.ofFn (fun i : Fin n => i)).flatMap
    (fun i => if i₀ i then [.x (2+i.val)] else [])

/-- Reverse the actual chronological source list into matrix-product order. -/
def source {n : ℕ} (i₀ : Reg n) : List Opcode :=
  (sourceFlips i₀ ++ zeroReflectionSteps (2+n) ++ sourceFlips i₀).reverse

def physicalAA (W src : List Opcode) (rounds : ℕ) : List Opcode :=
  let round := W ++ [.forward] ++ src ++ [.backward] ++ adjoint W ++ [.mark]
  (List.replicate rounds round).flatten ++ W ++ [.forward]

def planParameters (n : ℕ) (W src : List Opcode) (rounds : ℕ) : List Bits :=
  [header n,encodeBlock W,encodeBlock (adjoint W),encodeBlock src,
    encodeBlock [.mark],encodeBlock [.forward],encodeBlock [.backward],rounds.bits]

/-- The original input and preprocessing are included even when the emitted
word is short. The exponent is a candidate until the complete machine is fixed. -/
def budgetParameter (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : ℕ :=
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  1+(combinedInput A Ω T E Z n p q i₀ rounds).length+W^5+
    (rounds+1)*(n+W^5+1)*(1+(2*n+3).bits.length)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
