import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacroModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleInputModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPrecisionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionModel
set_option backward.isDefEq.respectTransparency false
/-! A fixed complete raw-schedule program and its execution specifications.
All code compilation below precedes the original runtime inputs. No semantic
schedule, trace, decoded precision or computed binary table is a runtime input.
No interpreter-correctness premise is included in the proposed specification.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackMacro BitStackComposition

abbrev Register := Fin 190
abbrev FractionRegister := Fin 53

-- Static code-address arithmetic only, never a runtime instruction.
def reg (n : ℕ) : Register := ⟨n % 190, Nat.mod_lt _ (by decide)⟩
def work (n : ℕ) : Register := reg (158+n)

structure PairPorts where
  num : Register
  den : Register

def fraction (f : FractionRegister) : PairPorts :=
  ⟨reg (32+2*f.val), reg (33+2*f.val)⟩

abbrev signedEncoding := rawScheduleSignedEncoding
abbrev Command := BitStackMacro.Macro 190

def seqs (xs : List Command) : Command := xs.foldr Macro.seq .skip

def branch (flag : Register) (no yes : Command) : Command :=
  .ifFlag flag .skip no yes

def singlePort (r : Register) : Fin 1 ↪ Register :=
  ⟨fun _ => r,by intro i j _; exact Subsingleton.elim i j⟩

/- Globalizing a tiny real program is static instruction renaming. Its Atom
ports are the identity on all 190 data stacks, so no generic distinctness
proof is hidden in this definition. Concrete wrapper proofs must show the
small port map is injective when invoking its original execution theorem. -/
def globalAtom {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (p : Fin s) (port : Fin k → Register) : Atom 190 where
  states := s
  arity := 190
  body := fun pc => mapInstruction id port (P pc)
  entry := p
  ports := Function.Embedding.refl Register

def copy (src dst : Register) : Command :=
  .atom (globalAtom binaryCopyProgram 0 ![src,dst,reg 188])

def clear (r : Register) : Command := .atom
  ⟨2,1,rawScheduleClearProgram,0,singlePort r⟩

def reverseMove (src dst : Register) : Command :=
  .atom (globalAtom rawScheduleReverseProgram 0 ![src,dst])

def pushBit (r : Register) (b : Bool) : Command := .atom
  ⟨2,1,rawSchedulePushProgram b,0,singlePort r⟩

def dropHead (r : Register) : Command := .atom
  ⟨2,1,rawScheduleDropProgram,0,singlePort r⟩

-- Only literal constants from the fixed command term call this constructor.
def literal (r : Register) (bits : List Bool) : Command :=
  seqs (bits.reverse.map (pushBit r))
def constSigned (r : Register) (z : ℤ) : Command := literal r (signedEncoding z)

def workPorts (k : ℕ) (h : k≤22) : Fin k ↪ Register :=
  ⟨fun i => ⟨158+i.val,by have hi := i.isLt; omega⟩,
   by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    change 158+i.val=158+j.val at hv
    omega⟩
def clearWork : Command := seqs ((List.range 22).map (fun i => clear (work i)))

inductive SignedOp where
  | add | sub | mul | le

def signedKernel : SignedOp → Atom 190
  | .add => ⟨106,8,binarySignedArithmeticProgram,0,workPorts 8 (by decide)⟩
  | .sub => ⟨106,8,binarySignedArithmeticProgram,1,workPorts 8 (by decide)⟩
  | .mul => ⟨189,9,binarySignedMulProgram,0,workPorts 9 (by decide)⟩
  | .le => ⟨36,3,binarySignedLeProgram,27,workPorts 3 (by decide)⟩

def signedResult : SignedOp → Register
  | .add | .sub => work 5
  | .mul => work 3
  | .le => work 2

def signedBinary (op : SignedOp) (x y dst : Register) : Command := seqs
  [copy x (work 0),copy y (work 1),.atom (signedKernel op),
   copy (signedResult op) dst,clearWork]

def signedView (srcUnsigned dstSigned : Register) : Command :=
  seqs [copy srcUnsigned dstSigned,pushBit dstSigned false]

def fadd (x y z : PairPorts) : Command := seqs
  [signedBinary .mul x.num y.den (reg 180),
   signedBinary .mul y.num x.den (reg 181),
   signedBinary .add (reg 180) (reg 181) z.num,
   signedBinary .mul x.den y.den z.den,clear (reg 180),clear (reg 181)]

def fsub (x y z : PairPorts) : Command := seqs
  [signedBinary .mul x.num y.den (reg 180),
   signedBinary .mul y.num x.den (reg 181),
   signedBinary .sub (reg 180) (reg 181) z.num,
   signedBinary .mul x.den y.den z.den,clear (reg 180),clear (reg 181)]

def fmul (x y z : PairPorts) : Command := seqs
  [signedBinary .mul x.num y.num z.num,signedBinary .mul x.den y.den z.den]

def finv (x z : PairPorts) : Command := seqs
  [signedBinary .le x.num (reg 151) (reg 182),
   signedBinary .le (reg 151) x.num (reg 183),
   signedBinary .sub (reg 151) x.num (reg 180),
   signedBinary .sub (reg 151) x.den (reg 181),
   branch (reg 182)
     (seqs [copy x.den z.num,copy x.num z.den,clear (reg 183)])
     (branch (reg 183)
       (seqs [copy (reg 181) z.num,copy (reg 180) z.den])
       (seqs [constSigned z.num 0,constSigned z.den 1])),
   clear (reg 180),clear (reg 181),clear (reg 182),clear (reg 183)]

def fdiv (x y z : PairPorts) : Command := seqs
  [finv y ⟨reg 186,reg 187⟩,fmul x ⟨reg 186,reg 187⟩ z,
   clear (reg 186),clear (reg 187)]

def fabs (x z : PairPorts) : Command := seqs
  [signedBinary .le x.num (reg 151) (reg 182),
   signedBinary .sub (reg 151) x.num (reg 180),
   branch (reg 182) (copy x.num z.num) (copy (reg 180) z.num),
   copy x.den z.den,clear (reg 180),clear (reg 182)]

def precision (x : PairPorts) (dst : Register) : Command := seqs
  [copy x.num (work 0),copy x.den (work 1),dropHead (work 1),
   .atom ⟨93,9,binaryRawPrecisionProgram,0,workPorts 9 (by decide)⟩,
   copy (work 2) dst,clearWork]

def bracket : Command := seqs
  [copy (fraction 28).num (work 0),dropHead (work 0),
   copy (fraction 28).den (work 1),dropHead (work 1),
   copy (reg 138) (work 2),
   .atom ⟨471,22,binaryBisectionProgram,0,workPorts 22 (by decide)⟩,
   copy (work 6) (reg 144),copy (work 7) (reg 145),
   copy (work 4) (reg 146),clearWork]

def promoteBracket (low : Bool) (dst : FractionRegister) : Command := seqs
  [signedView (if low then reg 144 else reg 145) (fraction dst).num,
   signedView (reg 146) (fraction dst).den]

def phasePrecision : Command := seqs
  [signedView (reg 139) (reg 180),signedView (reg 140) (reg 181),
   signedBinary .add (reg 180) (reg 180) (reg 147),
   signedBinary .add (reg 147) (reg 153) (reg 148),
   signedBinary .add (reg 148) (reg 181) (reg 149),
   clear (reg 180),clear (reg 181)]

def retryFuel : Command := seqs
  [signedView (reg 143) (reg 180),
   signedBinary .mul (reg 155) (reg 180) (reg 150),clear (reg 180)]

-- All 43 computed fraction registers F10..F52 occur exactly once below.
-- F0..F4 are the five inputs; F5..F9 are the five fixed fraction literals.
def rawScheduleCommands : Command := seqs
  [fabs (fraction 0) (fraction 10),
   fabs (fraction 1) (fraction 11),
   fabs (fraction 2) (fraction 12),
   fadd (fraction 11) (fraction 10) (fraction 13),
   fmul (fraction 1) (fraction 1) (fraction 14),
   fmul (fraction 0) (fraction 0) (fraction 15),
   fsub (fraction 14) (fraction 15) (fraction 16),
   fdiv (fraction 16) (fraction 1) (fraction 17),
   fdiv (fraction 13) (fraction 17) (fraction 18),
   fadd (fraction 5) (fraction 18) (fraction 19),
   fdiv (fraction 12) (fraction 17) (fraction 20),
   fmul (fraction 17) (fraction 17) (fraction 21),
   finv (fraction 21) (fraction 22),
   fadd (fraction 20) (fraction 22) (fraction 23),
   fmul (fraction 13) (fraction 23) (fraction 24),
   fadd (fraction 12) (fraction 24) (fraction 25),
   fdiv (fraction 0) (fraction 1) (fraction 26),
   fmul (fraction 26) (fraction 26) (fraction 27),
   fsub (fraction 5) (fraction 27) (fraction 28),
   fmul (fraction 6) (fraction 1) (fraction 29),
   fmul (fraction 29) (fraction 19) (fraction 30),
   fmul (fraction 30) (fraction 25) (fraction 31),
   fdiv (fraction 31) (fraction 3) (fraction 32),
   precision (fraction 32) (reg 138),bracket,
   promoteBracket false 33,
   fmul (fraction 1) (fraction 33) (fraction 34),
   fmul (fraction 34) (fraction 2) (fraction 35),
   fabs (fraction 35) (fraction 36),
   fmul (fraction 7) (fraction 36) (fraction 37),
   precision (fraction 37) (reg 139),
   fmul (fraction 19) (fraction 19) (fraction 38),
   fmul (fraction 6) (fraction 38) (fraction 39),
   fdiv (fraction 39) (fraction 3) (fraction 40),
   precision (fraction 40) (reg 140),phasePrecision,
   fadd (fraction 19) (fraction 5) (fraction 41),
   fmul (fraction 8) (fraction 19) (fraction 42),
   fmul (fraction 42) (fraction 41) (fraction 43),
   fdiv (fraction 43) (fraction 3) (fraction 44),
   precision (fraction 44) (reg 141),
   promoteBracket true 45,
   fmul (fraction 1) (fraction 45) (fraction 46),
   fadd (fraction 1) (fraction 0) (fraction 47),
   fdiv (fraction 47) (fraction 46) (fraction 48),
   fadd (fraction 5) (fraction 48) (fraction 49),
   fmul (fraction 49) (fraction 49) (fraction 50),
   fmul (fraction 9) (fraction 50) (fraction 51),
   precision (fraction 51) (reg 142),
   finv (fraction 4) (fraction 52),
   precision (fraction 52) (reg 143),retryFuel]

def initInputFraction (f : FractionRegister) (inputPair : ℕ) : Command := seqs
  [copy (reg (22+2*inputPair)) (fraction f).num,
   signedView (reg (23+2*inputPair)) (fraction f).den]

def initLiteralFraction (f : FractionRegister) (src : Register) : Command := seqs
  [copy src (fraction f).num,copy (reg 152) (fraction f).den]

def loadConstants : Command := seqs
  [constSigned (reg 151) 0,constSigned (reg 152) 1,
   constSigned (reg 153) 2,constSigned (reg 154) 4,
   constSigned (reg 155) 8,constSigned (reg 156) 16,
   constSigned (reg 157) 1024]

def initFractions : Command := seqs
  [initInputFraction 0 0,initInputFraction 1 1,initInputFraction 2 2,
   initInputFraction 3 3,initInputFraction 4 4,
   initLiteralFraction 5 (reg 152),initLiteralFraction 6 (reg 156),
   initLiteralFraction 7 (reg 153),initLiteralFraction 8 (reg 157),
   initLiteralFraction 9 (reg 154)]

def outputFraction (f : FractionRegister) (first : ℕ) : Command := seqs
  [copy (fraction f).num (reg first),copy (fraction f).den (reg (first+1))]

def copy22 : Command := seqs
  [outputFraction 28 0,outputFraction 17 2,outputFraction 19 4,
   outputFraction 25 6,outputFraction 34 8,outputFraction 35 10,
   outputFraction 46 12,outputFraction 49 14,
   signedView (reg 138) (reg 16),signedView (reg 139) (reg 17),
   copy (reg 149) (reg 18),signedView (reg 141) (reg 19),
   signedView (reg 142) (reg 20),copy (reg 150) (reg 21)]

/- Parent tiny parser includes reversal from field scratch to destination.
State 7 is its only halt; state 8 is a real pop self-loop reject sink.
The proposed contracts only require termination for valid physical inputs. -/
def parseField (dst : Register) : Command :=
  .atom (globalAtom rawScheduleParseFieldProgram 0 ![reg 185,reg 189,dst])

def parseTen : Command :=
  seqs ((List.range 10).map (fun i => parseField (reg (22+i))))

def clearWorkKeepInputs : Command :=
  seqs ((List.range 158).map (fun i => clear (reg (32+i))))

def fullCommands : Command := seqs
  [reverseMove (reg 184) (reg 185),parseTen,loadConstants,initFractions,
   rawScheduleCommands,copy22,clearWorkKeepInputs]

-- Concrete finite program term, fixed before all A/Ω/T/E/Z inputs.
def rawScheduleCompiled : Compiled 190 := compile fullCommands
def rawScheduleProgram : Fin rawScheduleCompiled.states →
    BitStackInstruction rawScheduleCompiled.states 191 := rawScheduleCompiled.program
def rawScheduleEntry : Fin rawScheduleCompiled.states := rawScheduleCompiled.entry
def rawScheduleExit : Fin rawScheduleCompiled.states := rawScheduleCompiled.exit

def serializeField (src : Register) : Command :=
  .atom (globalAtom rawScheduleSerializeFieldProgram 0 ![src,reg 185])

def serializedCommands : Command := seqs
  [fullCommands,seqs ((List.range 22).map (fun i => serializeField (reg i))),
   seqs ((List.range 10).map (fun i => clear (reg (22+i))))]

def rawScheduleSerializedCompiled : Compiled 190 := compile serializedCommands
def rawScheduleSerializedProgram : Fin rawScheduleSerializedCompiled.states →
    BitStackInstruction rawScheduleSerializedCompiled.states 191 :=
  rawScheduleSerializedCompiled.program

def structuralInputs (A Ω T E Z : BinaryRationalInput) : List (List Bool) :=
  List.ofFn (rawScheduleStructuralInputs A Ω T E Z)
abbrev inputStream := rawScheduleInputStream
abbrev outputStream := rawScheduleOutputStream

def rawInput (c : Command) (A Ω T E Z : BinaryRationalInput) :
    BitStackConfig (compile c).states 191 :=
  ⟨(compile c).entry,
   Function.update (fun _ => []) 184 (inputStream A Ω T E Z).reverse⟩

def outputTapes (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    Fin 191 → List Bool := fun i =>
  if i.val<22 then signedEncoding (r.integers.getD i.val 0)
  else if i.val<32 then (structuralInputs A Ω T E Z).getD (i.val-22) []
  else []

def primaryOutput (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    BitStackConfig rawScheduleCompiled.states 191 :=
  ⟨rawScheduleExit,outputTapes A Ω T E Z r⟩

def serializedOutputTapes (r : RawGeneratedSchedule) : Fin 191 → List Bool :=
  Function.update (fun _ => []) 185 (outputStream r).reverse

def serializedOutput (r : RawGeneratedSchedule) :
    BitStackConfig rawScheduleSerializedCompiled.states 191 :=
  ⟨rawScheduleSerializedCompiled.exit, serializedOutputTapes r⟩

/- These end-to-end specifications concern only original physical inputs.
The compiler definition never invokes their truth or takes their desired
outputs as runtime inputs. The cubic bound counts primitive source steps. -/
def RawScheduleProducerSpecification : Prop :=
  ∃ C : ℕ, 0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    let fuel := C*W^3
    let first := rawInput fullCommands A Ω T E Z
    let last := primaryOutput A Ω T E Z r
    bitStackRun rawScheduleProgram fuel first=last ∧
    rawScheduleProgram last.pc=.halt ∧
    (∀ extra,bitStackRun rawScheduleProgram (fuel+extra) first=last) ∧
    (∀ i : Fin 22,last.tapes ⟨i.val,by omega⟩=
      signedEncoding (r.integers.getD i.val 0)) ∧
    (∀ i : Fin 10,last.tapes ⟨22+i.val,by omega⟩=
      (structuralInputs A Ω T E Z).getD i.val []) ∧
    (∀ i : Fin 191, 32 ≤ i.val → last.tapes i = []) ∧
    (∀ j,(bitStackRun rawScheduleProgram j first).tapes 190=[]) ∧
    (∀ j,j≤fuel → bitStackStoredBits (bitStackRun rawScheduleProgram j first)
      ≤ 2*L+10+fuel)

def RawScheduleSerializedSpecification : Prop :=
  ∃ C : ℕ, 0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    let fuel := C*W^3
    let first := rawInput serializedCommands A Ω T E Z
    let last := serializedOutput r
    bitStackRun rawScheduleSerializedProgram fuel first=last ∧
    rawScheduleSerializedProgram last.pc=.halt ∧
    (∀ extra,bitStackRun rawScheduleSerializedProgram (fuel+extra) first=last) ∧
    last.tapes 185=(outputStream r).reverse ∧
    (∀ i : Fin 191,i≠185 → last.tapes i=[]) ∧
    (∀ j,(bitStackRun rawScheduleSerializedProgram j first).tapes 190=[]) ∧
    (∀ j,j≤fuel → bitStackStoredBits
      (bitStackRun rawScheduleSerializedProgram j first) ≤ 2*L+10+fuel)

def RawScheduleProducerPackage : Prop :=
  BitStackMacro.MacroCompilerSpecification ∧
    RawScheduleProducerSpecification ∧ RawScheduleSerializedSpecification

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
