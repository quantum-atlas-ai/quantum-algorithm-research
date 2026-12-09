import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseWeightPrepareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSelectPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual PREPARE and SELECT data feed the original finite local word.
Data-register Pauli labels, basis input and amplification rounds remain metadata
inputs to this semantic word factory; byte-stream/controller generation and
upstream schedule/field production remain separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition Matrix

def preparedWordLeftPorts : Fin 91 ↪ Fin 95 :=
  ⟨fun i => ⟨i.val,by omega⟩,by intro i j h; apply Fin.ext; exact congrArg (fun x : Fin 95 => x.val) h⟩
def preparedWordRightPorts : Fin 7 ↪ Fin 95 := ⟨![17,18,19,91,92,93,94],by decide⟩

def binaryPreparedWordProgram : Fin 7489 → BitStackInstruction 7489 96 :=
  seqProgram binaryPhaseWeightPrepareProgram binarySelectPhaseProgram preparedWordLeftPorts preparedWordRightPorts 0

def preparedWordInputFrame (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 95 → List Bool := fun i =>
  if h : i.val<91 then (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs).tapes ⟨i.val,h⟩ else []
def binaryPreparedWordInput (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 7489 96 :=
  seqInput (q:=32) 0 (preparedWordInputFrame nn ns ds ps ss qs fn fs)
def preparedWordMiddleFrame (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : Fin 95 → List Bool :=
  framedTapes preparedWordLeftPorts (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes
    (preparedWordInputFrame nn ns ds ps ss qs fn fs)
def binaryPreparedWordOutput (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : BitStackConfig 7489 96 :=
  ⟨7488,Fin.snoc (framedTapes preparedWordRightPorts
    (binarySelectPhaseOutput (phaseWeightCoefficients nn ns ds ps ss fn fs)).tapes
    (preparedWordMiddleFrame nn ns ds ps ss qs fn fs)) []⟩
def binaryPreparedWordBudget (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) : ℕ :=
  binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs+1+14

def preparedWordDataView (run : BitStackConfig 7489 96) : BitStackConfig 7457 91 :=
  ⟨7456,fun i => run.tapes (preparedWordLeftPorts i).castSucc⟩
def preparedWordSelectView (run : BitStackConfig 7489 96) : BitStackConfig 32 7 :=
  ⟨31,fun i => run.tapes (preparedWordRightPorts i).castSucc⟩
def preparedWordReadCS (run : BitStackConfig 7489 96) (j : Fin 2) : ℚ × ℚ :=
  weightPrepareReadCS (phaseWeightPrepareView (preparedWordDataView run)) j

def preparedWordPrepare (n : ℕ) (run : BitStackConfig 7489 96) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  [ .gate (localPhysicalLift n (TensorGate (gaussianSmallMatrix (rationalThreeLabelRotationData 1
      (preparedWordReadCS run 1).1 (preparedWordReadCS run 1).2)) (1 : Matrix (Reg n) (Reg n) ℂ))),
    .gate (localPhysicalLift n (TensorGate (gaussianSmallMatrix (rationalThreeLabelRotationData 0
      (preparedWordReadCS run 0).1 (preparedWordReadCS run 0).2)) (1 : Matrix (Reg n) (Reg n) ℂ))) ]
def preparedWordPhaseMatrix (n : ℕ) (run : BitStackConfig 7489 96) :
    Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ := fun x y =>
  if x.2=y.2 then gaussianRatComplex (selectPhaseTableData (preparedWordSelectView run) x.1 y.1) else 0

def preparedWordSelect (n : ℕ) (p q : Fin n → Fin 4) (run : BitStackConfig 7489 96) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  .gate (localPhysicalLift n (preparedWordPhaseMatrix n run)) ::
    ((List.ofFn (fun i : Fin n => LocalSelectCode.pauli 0 i (p i)) ++
      List.ofFn (fun i : Fin n => LocalSelectCode.pauli 1 i (q i))).reverse.map
      (fun g => .gate (localPhysicalLift n (localSelectMatrix g))))
def preparedWordLCU (n : ℕ) (p q : Fin n → Fin 4) (run : BitStackConfig 7489 96) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  adjointCircuit (preparedWordPrepare n run) ++ preparedWordSelect n p q run ++ preparedWordPrepare n run

def preparedPhysicalAAWord (n : ℕ) (p q : Fin n → Fin 4) (run : BitStackConfig 7489 96)
    (i₀ : Reg n) (r : ℕ) : List (AdjointStep (LocalPhysicalRegister n)) :=
  let W := preparedWordLCU n p q run
  let round := W ++ [.forward] ++ localPhysicalSourceWord n i₀ ++ [.backward] ++
    adjointCircuit W ++ localPhysicalMarkWord n
  (List.replicate r round).flatten ++ W ++ [.forward]

/-- Complete data-producing program, with both retained full output views. -/
def BinaryPreparedWordContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0<binaryLSBValue ds →
    let C := phaseWeightCoefficients nn ns ds ps ss fn fs
    let fuel := binaryPreparedWordBudget nn ns ds ps ss qs fn fs
    let input := binaryPreparedWordInput nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPreparedWordProgram fuel input
    run=binaryPreparedWordOutput nn ns ds ps ss qs fn fs ∧
    preparedWordDataView run=binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    preparedWordSelectView run=binarySelectPhaseOutput C ∧
    selectPhaseTableData (preparedWordSelectView run)=rationalSelectPhaseTable (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) ∧
    (∀ j : Fin 2, rationalThreeLabelRotationData j (preparedWordReadCS run j).1 (preparedWordReadCS run j).2 =
      rationalThreeLabelGateData (rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)) (binaryLSBValue qs) j) ∧
    (∀ i : Fin 96, i.val=5 ∨ i.val=8 ∨ (12 ≤ i.val ∧ i.val<17) ∨ (20 ≤ i.val ∧ i.val<36) ∨
      i.val=42 ∨ (71 ≤ i.val ∧ i.val<91) ∨ 94 ≤ i.val → run.tapes i=[]) ∧
    binaryPreparedWordProgram run.pc=.halt ∧
    (∀ extra, bitStackRun binaryPreparedWordProgram (fuel+extra) input=binaryPreparedWordOutput nn ns ds ps ss qs fn fs) ∧
    (∀ j, (bitStackRun binaryPreparedWordProgram j input).tapes 95=[]) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPreparedWordProgram j input) ≤
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7+fuel)

def PreparedWordSourceCostConsumer : Prop :=
  ∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (h : ℕ),
    0<binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)| ≤ (2 : ℚ)^(binaryLSBValue ss)/2 →
    binaryLSBValue ps=2*binaryLSBValue ss+2+h →
    let fuel := binaryPreparedWordBudget nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPreparedWordProgram fuel (binaryPreparedWordInput nn ns ds ps ss qs fn fs)
    fuel ≤ phaseWeightPrepareSourceBudget ns ds ps ss qs fs+15 ∧
    ‖gaussianRatComplex (phaseCoefficientReadPhase (binaryLSBValue ps)
        (phaseWeightPhaseView (preparedWordDataView run))) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖ ≤ 1/(2 : ℝ)^h

def PreparedWordConsumer : Prop :=
  ∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0<binaryLSBValue ds →
    let C := phaseWeightCoefficients nn ns ds ps ss fn fs
    let run := bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
      (binaryPreparedWordInput nn ns ds ps ss qs fn fs)
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ),
      let actual := preparedPhysicalAAWord n p q run i₀ r
      let plain := localPhysicalAAWord n p q (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) (binaryLSBValue qs) i₀ r
      actual=plain ∧ adjointQueryCount actual=2*r+1 ∧
      adjointGateCount actual=(2*r+1)*(2*n+5)+r*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ)

def RawLchsPreparedWordConsumer : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput), 0<A.value → A.value<Ω.value →
    let schedule := (computedRawSchedule A Ω T E Z).value
    let v := rawScheduleCoefficientFields A Ω schedule
    let nn := decide (schedule.phaseArgument.num<0)
    let fn := fun i => decide (v i<0)
    let fs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryPreparedWordProgram
      (binaryPreparedWordBudget nn schedule.phaseArgument.num.natAbs.bits schedule.phaseArgument.den.natAbs.bits
        schedule.phasePrecision.bits schedule.phaseScale.bits schedule.prepareBits.bits fn fs)
      (binaryPreparedWordInput nn schedule.phaseArgument.num.natAbs.bits schedule.phaseArgument.den.natAbs.bits
        schedule.phasePrecision.bits schedule.phaseScale.bits schedule.prepareBits.bits fn fs)
    let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ),
      let actual := preparedPhysicalAAWord n p q run i₀ r
      let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 schedule.prepareBits i₀ r
      actual=plain ∧ adjointQueryCount actual=adjointQueryCount plain ∧
      adjointGateCount actual=adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ)

def PreparedWordPackage : Prop := BinarySelectPhaseContract ∧ BinaryPreparedWordContract ∧
  PreparedWordSourceCostConsumer ∧ PreparedWordConsumer ∧ RawLchsPreparedWordConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
