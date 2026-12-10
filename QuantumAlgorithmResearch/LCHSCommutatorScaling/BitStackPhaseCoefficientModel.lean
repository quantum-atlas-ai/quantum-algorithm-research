import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPhaseCostModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackIntegerCoefficientModel
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! One real program produces the raw phase and the integer coefficient table.
Phase output tapes become the table's first two sources through actual ports;
there is no separately initialized phase value or free copy. Six other signed
fraction fields are supplied inputs at this boundary, not free upstream work. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped BigOperators

/-- Keep finite stack indices identical across the model and its consumers. -/
theorem phaseCoefficientStacks_neZero : NeZero 43 := ⟨by decide⟩

attribute [local instance] phaseCoefficientStacks_neZero

def phaseCoefficientLeftPorts : Fin 36 ↪ Fin 42 :=
  ⟨fun i => ⟨i.val,by omega⟩,by intro i j h; apply Fin.ext; exact congrArg (fun x : Fin 42 => x.val) h⟩
def phaseCoefficientRightPorts : Fin 23 ↪ Fin 42 :=
  ⟨![6,7,36,37,38,39,40,41,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],by decide⟩

def binaryPhaseCoefficientProgram : Fin 4560 → BitStackInstruction 4560 43 :=
  seqProgram binaryRawGeneratedPhaseProgram binaryIntegerCoefficientProgram
    phaseCoefficientLeftPorts phaseCoefficientRightPorts 0

def phaseCoefficientInputFrame (nn : Bool) (ns ds ps ks : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 42 → List Bool :=
  ![nn::ns,ds,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],fn 0::fs 0,fn 1::fs 1,fn 2::fs 2,fn 3::fs 3,fn 4::fs 4,fn 5::fs 5]
def binaryPhaseCoefficientInput (nn : Bool) (ns ds ps ks : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 4560 43 :=
  seqInput (q:=1622) 0 (phaseCoefficientInputFrame nn ns ds ps ks fn fs)

def phaseCoefficientSourceSigns (y : ℤ × ℤ) (fn : Fin 6 → Bool) : Fin 8 → Bool :=
  ![decide (y.1<0),decide (y.2<0),fn 0,fn 1,fn 2,fn 3,fn 4,fn 5]
def phaseCoefficientSourceMagnitudes (y : ℤ × ℤ) (fs : Fin 6 → List Bool) : Fin 8 → List Bool :=
  ![y.1.natAbs.bits,y.2.natAbs.bits,fs 0,fs 1,fs 2,fs 3,fs 4,fs 5]
def phaseCoefficientTable (y : ℤ × ℤ) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : ℤ × ℤ × ℤ :=
  let v := fun i => binarySignedValue (fn i) (fs i)
  integerCoefficientTuple y.1 y.2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def phaseCoefficientOutputFrame (nn : Bool) (ns ds ps ks : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (z : IntegerHornerRecord)
    (y : ℤ × ℤ) (c : ℤ × ℤ × ℤ) : Fin 42 → List Bool :=
  ![nn::ns,ds,ps,ks,denominatorScaleTape ds ks,[],decide (y.1<0)::y.1.natAbs.bits,decide (y.2<0)::y.2.natAbs.bits,[],decide (z.re<0)::z.re.natAbs.bits,decide (z.im<0)::z.im.natAbs.bits,z.den.bits,[],[],[],[],[],decide (c.1<0)::c.1.natAbs.bits,decide (c.2.1<0)::c.2.1.natAbs.bits,decide (c.2.2<0)::c.2.2.natAbs.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],fn 0::fs 0,fn 1::fs 1,fn 2::fs 2,fn 3::fs 3,fn 4::fs 4,fn 5::fs 5]
def binaryPhaseCoefficientOutput (nn : Bool) (ns ds ps ks : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (z : IntegerHornerRecord)
    (y : ℤ × ℤ) (c : ℤ × ℤ × ℤ) : BitStackConfig 4560 43 :=
  ⟨4559,Fin.snoc (phaseCoefficientOutputFrame nn ns ds ps ks fn fs z y c) []⟩

def binaryPhaseCoefficientBudget (nn : Bool) (ns ds ps ks : List Bool)
    (fs : Fin 6 → List Bool) : ℕ :=
  binaryRawGeneratedPhaseBudget nn ns ds ps ks+1+
    binaryIntegerCoefficientBudget (phaseCoefficientSourceMagnitudes (rawPhaseValue nn ns ds ps ks) fs)
def phaseCoefficientFieldWidth (fs : Fin 6 → List Bool) : ℕ := ∑ i, (fs i).length

/-- Every raw phase input and six raw signed fields, with only D>0. -/
def BinaryPhaseCoefficientContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0 < binaryLSBValue ds →
    let z := rawPhaseRecord nn ns ds ps ks
    let y := rawPhaseValue nn ns ds ps ks
    let c := phaseCoefficientTable y fn fs
    let fuel := binaryPhaseCoefficientBudget nn ns ds ps ks fs
    let input := binaryPhaseCoefficientInput nn ns ds ps ks fn fs
    let run := bitStackRun binaryPhaseCoefficientProgram fuel input
    run = binaryPhaseCoefficientOutput nn ns ds ps ks fn fs z y c ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    run.tapes 4 = denominatorScaleTape ds ks ∧
    (∀ i : Fin 6, run.tapes ⟨36+i.val,by omega⟩ = fn i::fs i) ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) = c ∧
    run.tapes 9 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 10 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 11 = z.den.bits ∧
    (run.tapes 17).length = 1+c.1.natAbs.size ∧
    (run.tapes 18).length = 1+c.2.1.natAbs.size ∧ (run.tapes 19).length = 1+c.2.2.natAbs.size ∧
    (∀ i : Fin 43, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 6 → i ≠ 7 →
      i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 17 → i ≠ 18 → i ≠ 19 →
      (∀ j : Fin 6, i.val ≠ 36+j.val) → run.tapes i = []) ∧
    binaryPhaseCoefficientProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseCoefficientProgram (fuel+extra) input =
      binaryPhaseCoefficientOutput nn ns ds ps ks fn fs z y c) ∧
    (∀ j, (bitStackRun binaryPhaseCoefficientProgram j input).tapes 42 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPhaseCoefficientProgram j input) ≤
      ns.length+ds.length+ps.length+ks.length+phaseCoefficientFieldWidth fs+7+fuel)

/-- Actual combined phase/table cost and phase error at the original schedule
shape. The six other fields are charged by their physical magnitude length. -/
def PhaseCoefficientSourceCostContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (h : ℕ),
    0 < binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)| ≤
      (2 : ℚ)^(binaryLSBValue ks)/2 →
    binaryLSBValue ps = 2*binaryLSBValue ks+2+h →
    let p := binaryLSBValue ps
    let s := binaryLSBValue ks
    let fuel := binaryPhaseCoefficientBudget nn ns ds ps ks fs
    let run := bitStackRun binaryPhaseCoefficientProgram fuel
      (binaryPhaseCoefficientInput nn ns ds ps ks fn fs)
    fuel ≤ rawPhaseSourceBudget ns.length ds.length ps.length ks.length p s+1+
      8192*(2*p+phaseCoefficientFieldWidth fs+5)^2 ∧
    ‖gaussianRatComplex (integerDyadicValue p
        (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖ ≤
      1/(2 : ℝ)^h

/-- All integer sources are supplied encodings, not free preprocessing. -/
def PhaseCoefficientAllIntConsumer : Prop :=
  ∀ (N : ℤ) (D p s : ℕ) (v : Fin 6 → ℤ), 0 < D →
    let nn := decide (N<0)
    let ns := N.natAbs.bits
    let fn := fun i => decide (v i<0)
    let fs := fun i => (v i).natAbs.bits
    let z := integerTaylorRecord N (D*2^s) p
    let y := integerDyadicSquares (2^p) (integerHornerRound (2^p) z) s
    let run := bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget nn ns D.bits p.bits s.bits fs)
      (binaryPhaseCoefficientInput nn ns D.bits p.bits s.bits fn fs)
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) =
        integerCoefficientTuple y.1 y.2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def PhaseCoefficientPackage : Prop :=
  BinaryPhaseCoefficientContract ∧ PhaseCoefficientSourceCostContract ∧ PhaseCoefficientAllIntConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
