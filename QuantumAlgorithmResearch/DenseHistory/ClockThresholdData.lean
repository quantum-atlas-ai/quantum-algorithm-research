import QuantumAlgorithmResearch.DenseHistory.ClockHornerData
import QuantumAlgorithmResearch.DenseHistory.ClockCachedDivision
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual threshold arithmetic and endpoint clipping on the same raw clock input.
The final XORs reverse the output into the comparator's MSB-first convention.
No data-dependent threshold frame or grid-sized lookup table is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

def clockIndexWidth (n : ℕ) : ℕ := booleanSignedExprWidth n (clockIndexExpr n)

theorem clockIndexWidth_le_square (n : ℕ) : clockIndexWidth n ≤ clockSquareWidth n := by
  change booleanSignedExprWidth n (clockIndexExpr n) ≤ 2*max
    (booleanSignedExprWidth n (clockIndexExpr n)) (booleanSignedExprWidth n (clockIndexExpr n))
  omega

def clockThresholdWidth (n : ℕ) (cs : List ℤ) (E : ℕ) : ℕ := max (clockHornerWidth n cs) E.size

def clockIndexSource (n : ℕ) (cs : List ℤ) : Fin (1*(n+1)) → Fin (n+(clockHornerProgram n cs).nodes) := fun k =>
  if hk : k.val < n then ⟨k.val,by omega⟩ else (clockHornerProgram n cs).zero

def clockIndexProgram (n : ℕ) (cs : List ℤ) : BooleanDAGWord n (clockIndexWidth n+1) :=
  let h := clockHornerProgram n cs
  let zero := h.zero
  let source : Fin (1*(n+1)) → Fin (n+h.nodes) := fun k =>
    if hk : k.val < n then ⟨k.val,by omega⟩ else zero
  booleanDAGAppendWord h.graph source
    (booleanSignedExprProgram n (clockIndexExpr n))

/-- The cached producer retains the original graph, outputs and zero wire.
The zero wire is captured before the splice callback, rather than rebuilding
the full Horner program for each sentinel source reference. -/
theorem clock_index_program_eq_original (n : ℕ) (cs : List ℤ) :
    clockIndexProgram n cs =
      booleanDAGAppendWord (clockHornerProgram n cs).graph (clockIndexSource n cs)
        (booleanSignedExprProgram n (clockIndexExpr n)) := rfl

structure ClockThresholdState (n W : ℕ) where
  nodes : ℕ
  graph : BooleanDAG n nodes
  numerator : Fin (W+1) → Fin (n+nodes)
  midpoint : Fin (W+1) → Fin (n+nodes)
  zero : Fin (n+nodes)
  one : Fin (n+nodes)

def clockThresholdState (n : ℕ) (cs : List ℤ) (E : ℕ) : ClockThresholdState n (clockThresholdWidth n cs E) :=
  let h := clockHornerProgram n cs
  let p := clockIndexProgram n cs
  let W := clockThresholdWidth n cs E
  let lift : Fin (n+h.nodes) → Fin (n+(p.nodes+1)) := Fin.castLE (by
    dsimp only [h,p,clockIndexProgram,booleanDAGAppendWord]; omega)
  let zero := lift h.zero
  let value : Fin (clockHornerWidth n cs+1) → Fin (n+(p.nodes+1)) := fun j => lift (h.output j)
  let argument : Fin (clockIndexWidth n+1) → Fin (n+(p.nodes+1)) := fun j => Fin.castSucc (p.output j)
  ⟨p.nodes+1,p.graph.snoc (.constant true),
    booleanSignedWordPadTo (clockHornerWidth n cs) W (by dsimp only [W,clockThresholdWidth]; omega) zero value,
    booleanSignedWordPadTo (clockIndexWidth n) W (by
      have hx := clockIndexWidth_le_square n
      dsimp only [W,clockThresholdWidth,clockHornerWidth]; omega) zero argument,
    zero,⟨n+p.nodes,by omega⟩⟩

def clockThresholdLiteral {n W : ℕ} (p : ClockThresholdState n W) (E : ℕ) : Fin (W+1) → Fin (n+p.nodes) :=
  Fin.snoc (fun k => if booleanWordEncode W E k then p.one else p.zero) p.zero

def clockThresholdSource {n W : ℕ} (p : ClockThresholdState n W) (E : ℕ) :
    Fin (3*(W+1)) → Fin (n+p.nodes) := fun k =>
  let j : Fin (W+1) := ⟨k.val%(W+1),Nat.mod_lt _ (by omega)⟩
  if k.val/(W+1)=0 then p.numerator j
  else if k.val/(W+1)=1 then clockThresholdLiteral p E j else p.midpoint j

def clockThresholdNumeratorExpr (primitive : Bool) : BooleanSignedExpr 3 :=
  if primitive then .neg (.mul (.input 2) (.input 0)) else .input 0
def clockThresholdDenominatorExpr (n : ℕ) (primitive : Bool) : BooleanSignedExpr 3 :=
  if primitive then .shift (.input 1) (n+1) else .input 1

def clockThresholdExpr (n bits : ℕ) (primitive : Bool) : BooleanSignedExpr 3 :=
  .ratio (.shift (.add (clockThresholdDenominatorExpr n primitive) (clockThresholdNumeratorExpr primitive)) bits)
    (.shift (clockThresholdDenominatorExpr n primitive) 1)

def clockThresholdOutputWidth (n bits W : ℕ) (primitive : Bool) : ℕ :=
  booleanSignedExprWidth W (clockThresholdExpr n bits primitive)

theorem clockThresholdOutputWidth_ge (n bits W : ℕ) (primitive : Bool) :
    bits < clockThresholdOutputWidth n bits W primitive := by
  unfold clockThresholdOutputWidth clockThresholdExpr
  simp only [booleanSignedExprWidth]
  omega

def clockThresholdArithmetic (n : ℕ) (cs : List ℤ) (E bits : ℕ) (primitive : Bool) :
    BooleanDAGWord n (clockThresholdOutputWidth n bits (clockThresholdWidth n cs E) primitive+1) :=
  let p := clockThresholdState n cs E
  let h := CachedThresholdDivision.cachedTopRatio (clockThresholdWidth n cs E)
    (clockThresholdExpr n bits primitive)
  let q := booleanDAGAppendWord p.graph (clockThresholdSource p E) h
  ⟨q.nodes,q.graph,q.output,Fin.castLE (by dsimp only [q,booleanDAGAppendWord]; omega) p.zero⟩

/-- Whole-program identity after replacing the top-level division assembly.
The children, graph, every output wire and zero wire keep their old meaning. -/
theorem clock_threshold_arithmetic_eq_original (n : ℕ) (cs : List ℤ) (E bits : ℕ)
    (primitive : Bool) :
    clockThresholdArithmetic n cs E bits primitive =
      (let p := clockThresholdState n cs E
       let h := booleanSignedExprProgram (clockThresholdWidth n cs E) (clockThresholdExpr n bits primitive)
       let q := booleanDAGAppendWord p.graph (clockThresholdSource p E) h
       ⟨q.nodes,q.graph,q.output,
         Fin.castLE (by dsimp only [q,booleanDAGAppendWord]; omega) p.zero⟩) := rfl

def clockThresholdArithmeticWord (n : ℕ) (cs : List ℤ) (E bits : ℕ) (primitive : Bool) (x : Reg n) :
    Reg (clockThresholdOutputWidth n bits (clockThresholdWidth n cs E) primitive+1) :=
  let p := clockThresholdArithmetic n cs E bits primitive
  fun j => booleanDAGValue p.graph x (p.output j)

def clockThresholdArithmeticValue (n : ℕ) (cs : List ℤ) (E bits : ℕ) (primitive : Bool) (x : Reg n) : ℤ :=
  let U := clockThresholdOutputWidth n bits (clockThresholdWidth n cs E) primitive
  let a := clockThresholdArithmeticWord n cs E bits primitive x
  booleanWordSignedValue U (fun j => a j.castSucc) (a (Fin.last U))

def clockThresholdModelNumerator (n : ℕ) (cs : List ℤ) (primitive : Bool) (j : ℕ) : ℤ :=
  let a := clockMidpointNumerator (2^n) j
  let P := integerHorner cs (a^2)
  if primitive then -a*P else P
def clockThresholdModelDenominator (n E : ℕ) (primitive : Bool) : ℕ :=
  if primitive then 2^(n+1)*E else E

/-- If the nonnegative quotient equals 2^bits, its low bits are zero and its
overflow bit is one. XOR therefore clips to all ones without a branch table. -/
def clockThresholdClipPrefix {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ) (hb : bits < U) :
    (i : ℕ) → i ≤ bits → BooleanDAG n (p.nodes+i)
  | 0, _ => p.graph
  | i+1, hi =>
    let g := clockThresholdClipPrefix p bits hb i (by omega)
    let lift : Fin (n+p.nodes) → Fin (n+(p.nodes+i)) := Fin.castLE (by omega)
    g.snoc (.xor (lift (p.output ⟨bits-1-i,by omega⟩)) (lift (p.output ⟨bits,by omega⟩)))

def clockThresholdClip {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ) (hb : bits < U) :
    BooleanDAGWord n bits :=
  ⟨p.nodes+bits,clockThresholdClipPrefix p bits hb bits (le_refl bits),
    (fun j => ⟨n+p.nodes+j.val,by have := j.isLt; omega⟩),Fin.castLE (by omega) p.zero⟩

def clockWeightProgram (n m d bits : ℕ) (primitive : Bool) : BooleanDAGWord n bits :=
  let cs := clockIntegerCoefficients (2^n) m d
  let E := clockIntegerDenominator (2^n) m d
  clockThresholdClip (clockThresholdArithmetic n cs E bits primitive) bits
    (clockThresholdOutputWidth_ge _ _ _ _)

def clockWeightWord (n m d bits : ℕ) (primitive : Bool) (x : Reg n) : Reg bits :=
  let p := clockWeightProgram n m d bits primitive
  fun j => booleanDAGValue p.graph x (p.output j)

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
