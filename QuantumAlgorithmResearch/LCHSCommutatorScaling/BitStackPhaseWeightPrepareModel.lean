import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseCoefficientModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackWeightPrepareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCoefficientWordModel
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! One paid sequential program, with no initially supplied phase, integer
table, weight, tail, clock, or rotation record. The original phase fields and
binary PREPARE precision remain supplied sources at this boundary. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition
open QuantumAlgorithmResearch.DenseHistory

/-- Keep finite stack indices identical across the model and its consumers. -/
theorem phaseWeightPrepareStacks_neZero : NeZero 91 := ⟨by decide⟩

attribute [local instance] phaseWeightPrepareStacks_neZero

def phaseWeightLeftPorts : Fin 43 ↪ Fin 90 :=
  ⟨fun i => ⟨i.val,by omega⟩,by intro i j h; apply Fin.ext; exact congrArg (fun x : Fin 90 => x.val) h⟩
def phaseWeightRightPorts : Fin 50 ↪ Fin 90 :=
  ⟨![17,18,19,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89],by decide⟩

def binaryPhaseWeightPrepareProgram : Fin 7457 → BitStackInstruction 7457 91 :=
  seqProgram binaryPhaseCoefficientProgram binaryWeightPrepareProgram phaseWeightLeftPorts phaseWeightRightPorts 0

def phaseWeightInputFrame (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 90 → List Bool := fun i =>
  if h : i.val<43 then (binaryPhaseCoefficientInput nn ns ds ps ss fn fs).tapes ⟨i.val,h⟩
  else if i.val=43 then qs else []
def binaryPhaseWeightPrepareInput (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 7457 91 :=
  seqInput (q:=2897) 0 (phaseWeightInputFrame nn ns ds ps ss qs fn fs)

def phaseWeightCoefficients (nn : Bool) (ns ds ps ss : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 3 → ℤ :=
  let c := phaseCoefficientTable (rawPhaseValue nn ns ds ps ss) fn fs
  ![c.1,c.2.1,c.2.2]
def phaseWeightSigns (nn : Bool) (ns ds ps ss : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 3 → Bool :=
  fun i => decide (phaseWeightCoefficients nn ns ds ps ss fn fs i<0)
def phaseWeightMagnitudes (nn : Bool) (ns ds ps ss : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 3 → List Bool :=
  fun i => (phaseWeightCoefficients nn ns ds ps ss fn fs i).natAbs.bits

def phaseWeightPhaseOutput (nn : Bool) (ns ds ps ss : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 4560 43 :=
  binaryPhaseCoefficientOutput nn ns ds ps ss fn fs (rawPhaseRecord nn ns ds ps ss)
    (rawPhaseValue nn ns ds ps ss) (phaseCoefficientTable (rawPhaseValue nn ns ds ps ss) fn fs)
def phaseWeightPrepareOutput (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 2897 50 :=
  binaryWeightPrepareOutput (phaseWeightSigns nn ns ds ps ss fn fs)
    (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs

def phaseWeightMiddleFrame (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 90 → List Bool :=
  framedTapes phaseWeightLeftPorts (phaseWeightPhaseOutput nn ns ds ps ss fn fs).tapes
    (phaseWeightInputFrame nn ns ds ps ss qs fn fs)
def binaryPhaseWeightPrepareOutput (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 7457 91 :=
  ⟨7456,Fin.snoc (framedTapes phaseWeightRightPorts
    (phaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes
    (phaseWeightMiddleFrame nn ns ds ps ss qs fn fs)) []⟩

def phaseWeightPhaseView (run : BitStackConfig 7457 91) : BitStackConfig 4560 43 :=
  ⟨4559,fun i => run.tapes (phaseWeightLeftPorts i).castSucc⟩
def phaseWeightPrepareView (run : BitStackConfig 7457 91) : BitStackConfig 2897 50 :=
  ⟨2896,fun i => run.tapes (phaseWeightRightPorts i).castSucc⟩

def binaryPhaseWeightPrepareBudget (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : ℕ :=
  binaryPhaseCoefficientBudget nn ns ds ps ss fs+1+
    binaryWeightPrepareBudget (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs

def phaseWeightPrepareSourceBudget (ns ds ps ss qs : List Bool) (fs : Fin 6 → List Bool) : ℕ :=
  let p := binaryLSBValue ps
  let s := binaryLSBValue ss
  let k := binaryLSBValue qs
  let L := phaseCoefficientFieldWidth fs
  rawPhaseSourceBudget ns.length ds.length ps.length ss.length p s+1+
    8192*(2*p+L+5)^2+1+134217728*(k+1)*(3*(p+L+2)+qs.length+k+3)^2

def BinaryPhaseWeightPrepareContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0 < binaryLSBValue ds →
    let fuel := binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs
    let input := binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPhaseWeightPrepareProgram fuel input
    run = binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    phaseWeightPhaseView run = phaseWeightPhaseOutput nn ns ds ps ss fn fs ∧
    phaseWeightPrepareView run = phaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    run.tapes 43 = qs ∧
    0 < binaryLSBValue ((phaseWeightPrepareView run).tapes 19) ∧
    0 < binaryLSBValue ((phaseWeightPrepareView run).tapes 30) ∧
    (∀ i : Fin 91, i.val=5 ∨ i.val=8 ∨ (12 ≤ i.val ∧ i.val<17) ∨
      (20 ≤ i.val ∧ i.val<36) ∨ i.val=42 ∨ 71 ≤ i.val → run.tapes i = []) ∧
    binaryPhaseWeightPrepareProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseWeightPrepareProgram (fuel+extra) input =
      binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs) ∧
    (∀ j, (bitStackRun binaryPhaseWeightPrepareProgram j input).tapes 90 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPhaseWeightPrepareProgram j input)  ≤
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7+fuel)

def PhaseWeightPrepareDataConsumer : Prop :=
  ∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0 < binaryLSBValue ds →
    let C := phaseWeightCoefficients nn ns ds ps ss fn fs
    let w := rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)
    let run := bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      cs = rationalPayoffCS (rationalWeightRatio w j) (binaryLSBValue qs) ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w (binaryLSBValue qs) j

def PhaseWeightPrepareSourceCostConsumer : Prop :=
  ∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (h : ℕ),
    0 < binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)|  ≤  (2 : ℚ)^(binaryLSBValue ss)/2 →
    binaryLSBValue ps = 2*binaryLSBValue ss+2+h →
    let v := phaseWeightMagnitudes nn ns ds ps ss fn fs
    let fuel := binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPhaseWeightPrepareProgram fuel
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)
    (v 0).length+(v 1).length+(v 2).length  ≤  3*(binaryLSBValue ps+phaseCoefficientFieldWidth fs+2) ∧
    fuel  ≤  phaseWeightPrepareSourceBudget ns ds ps ss qs fs ∧
    ‖gaussianRatComplex (phaseCoefficientReadPhase (binaryLSBValue ps) (phaseWeightPhaseView run)) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖  ≤  1/(2 : ℝ)^h

def RawLchsPhaseWeightPrepareConsumer : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput), 0<A.value → A.value<Ω.value →
    let r := (computedRawSchedule A Ω T E Z).value
    let v := rawScheduleCoefficientFields A Ω r
    let nn := decide (r.phaseArgument.num<0)
    let fn := fun i => decide (v i<0)
    let fs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn r.phaseArgument.num.natAbs.bits r.phaseArgument.den.natAbs.bits
        r.phasePrecision.bits r.phaseScale.bits r.prepareBits.bits fn fs)
      (binaryPhaseWeightPrepareInput nn r.phaseArgument.num.natAbs.bits r.phaseArgument.den.natAbs.bits
        r.phasePrecision.bits r.phaseScale.bits r.prepareBits.bits fn fs)
    let c := phaseCoefficientReadTable (phaseWeightPhaseView run)
    let d := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    let u := phaseCoefficientCommonScale r.phasePrecision v
    phaseCoefficientReadPhase r.phasePrecision (phaseWeightPhaseView run) =
      rationalGeneratedPhase A.value Ω.value T.value E.value ∧
    0<u ∧ c=(u*d.1,u*d.2.1,u*d.2.2) ∧
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      rationalThreeLabelRotationData j cs.1 cs.2 =
        rationalThreeLabelGateData (rationalRescaledWeights d.1 d.2.1 d.2.2) r.prepareBits j

def PhaseWeightPreparePackage : Prop := BinaryPhaseWeightPrepareContract ∧
  PhaseWeightPrepareDataConsumer ∧ PhaseWeightPrepareSourceCostConsumer ∧ RawLchsPhaseWeightPrepareConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
