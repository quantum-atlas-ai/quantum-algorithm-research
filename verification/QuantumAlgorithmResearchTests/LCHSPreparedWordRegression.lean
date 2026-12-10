import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPreparedWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete independent G96, real even/odd/zero SELECT cases and the same
phase/table/prepare/SELECT producer's actual output codes and finite-word count. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
noncomputable section
namespace Qatlib.Tests.LCHSPreparedWord
open QuantumAlgorithmResearch.LCHSCommutatorScaling Matrix
open scoped Classical

def G96 : Prop :=
  (∀ C : Fin 3 → ℤ,
    let input := binarySelectPhaseInput C
    let run := bitStackRun binarySelectPhaseProgram 14 input
    run=binarySelectPhaseOutput C ∧
    (∀ i : Fin 3, run.tapes ⟨i.val,by omega⟩ = decide (C i<0)::(C i).natAbs.bits) ∧
    (∀ i : Fin 3, run.tapes ⟨3+i.val,by omega⟩ = selectPhaseCode C i) ∧
    (∀ i : Fin 3, (run.tapes ⟨3+i.val,by omega⟩).length=2) ∧
    selectPhaseTableData run=rationalSelectPhaseTable (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) ∧
    binarySelectPhaseProgram run.pc=.halt ∧
    (∀ extra, bitStackRun binarySelectPhaseProgram (14+extra) input=binarySelectPhaseOutput C) ∧
    (∀ j, (bitStackRun binarySelectPhaseProgram j input).tapes 6=[]) ∧
    (∀ j, j ≤ 14 → bitStackStoredBits (bitStackRun binarySelectPhaseProgram j input) ≤
      (C 0).natAbs.size+(C 1).natAbs.size+(C 2).natAbs.size+3+14)) ∧
  (∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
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
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7+fuel)) ∧
  (∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (h : ℕ),
    0<binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)| ≤ (2 : ℚ)^(binaryLSBValue ss)/2 →
    binaryLSBValue ps=2*binaryLSBValue ss+2+h →
    let fuel := binaryPreparedWordBudget nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPreparedWordProgram fuel (binaryPreparedWordInput nn ns ds ps ss qs fn fs)
    fuel ≤ phaseWeightPrepareSourceBudget ns ds ps ss qs fs+15 ∧
    ‖gaussianRatComplex (phaseCoefficientReadPhase (binaryLSBValue ps)
        (phaseWeightPhaseView (preparedWordDataView run))) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖ ≤ 1/(2 : ℝ)^h) ∧
  (∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0<binaryLSBValue ds →
    let C := phaseWeightCoefficients nn ns ds ps ss fn fs
    let run := bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
      (binaryPreparedWordInput nn ns ds ps ss qs fn fs)
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ),
      let actual := preparedPhysicalAAWord n p q run i₀ r
      let plain := localPhysicalAAWord n p q (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) (binaryLSBValue qs) i₀ r
      actual=plain ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount actual=2*r+1 ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount actual=(2*r+1)*(2*n+5)+r*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O actual *ᵥ ψ=Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O plain *ᵥ ψ)) ∧
  (∀ (A Ω T E Z : BinaryRationalInput), 0<A.value → A.value<Ω.value →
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
      actual=plain ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount actual=Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount plain ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount actual=Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O actual *ᵥ ψ=Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O plain *ᵥ ψ))


example : G96 := by
  have h := binary_stack_prepared_word_execution
  dsimp (config := {proj := false}) only [G96,PreparedWordPackage,BinarySelectPhaseContract,
    BinaryPreparedWordContract,PreparedWordSourceCostConsumer,PreparedWordConsumer,RawLchsPreparedWordConsumer] at h ⊢
  with_reducible exact h

private theorem phase_codes_of_eq (actual : BitStackConfig 32 7) (C : Fin 3 → ℤ)
    (hr : actual=binarySelectPhaseOutput C) (a b c : List Bool)
    (h0 : selectPhaseCode C 0=a) (h1 : selectPhaseCode C 1=b) (h2 : selectPhaseCode C 2=c) :
    actual.tapes 3=a ∧ actual.tapes 4=b ∧ actual.tapes 5=c := by
  rw [hr]
  exact ⟨h0,h1,h2⟩

private theorem phase_codes (C : Fin 3 → ℤ) (a b c : List Bool)
    (h0 : selectPhaseCode C 0=a) (h1 : selectPhaseCode C 1=b) (h2 : selectPhaseCode C 2=c) :
    let run := bitStackRun binarySelectPhaseProgram 14 (binarySelectPhaseInput C)
    run.tapes 3=a ∧ run.tapes 4=b ∧ run.tapes 5=c := by
  have h := binary_stack_select_phase_execution
  unfold BinarySelectPhaseContract at h
  have hr := h C
  with_reducible exact (phase_codes_of_eq
    (bitStackRun binarySelectPhaseProgram 14 (binarySelectPhaseInput C))
    C hr.1 a b c h0 h1 h2)

/-- Negative even middle magnitude restores its zero low bit. -/
example :
    let run := bitStackRun binarySelectPhaseProgram 14 (binarySelectPhaseInput ![30,-48,-12])
    run.tapes 3=[false,false] ∧ run.tapes 4=[true,true] ∧ run.tapes 5=[true,false] := by
  exact phase_codes ![30,-48,-12] [false,false] [true,true] [true,false] (by decide) (by decide) (by decide)

/-- Positive odd middle magnitude restores its one low bit; real zero is +1. -/
example :
    let run := bitStackRun binarySelectPhaseProgram 14 (binarySelectPhaseInput ![-1,3,0])
    run.tapes 3=[true,false] ∧ run.tapes 4=[false,true] ∧ run.tapes 5=[false,false] := by
  exact phase_codes ![-1,3,0] [true,false] [false,true] [false,false] (by decide) (by decide) (by decide)

/-- Zero middle magnitude follows its paid empty branch, with one halt pad. -/
example :
    let run := bitStackRun binarySelectPhaseProgram 14 (binarySelectPhaseInput ![0,0,0])
    run.tapes 3=[false,false] ∧ run.tapes 4=[false,false] ∧ run.tapes 5=[false,false] := by
  exact phase_codes ![0,0,0] [false,false] [false,false] [false,false] (by decide) (by decide) (by decide)

/-- The complete producer does not load any of its C or SELECT-code outputs. -/
example (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    ∀ i : Fin 96, i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ 91 ≤ i.val →
      (binaryPreparedWordInput nn ns ds ps ss qs fn fs).tapes i=[] := by
  intro i hi
  fin_cases i <;> first | rfl | (dsimp only at hi; omega)

private theorem codes_of_view (actual : BitStackConfig 7489 96) (C : Fin 3 → ℤ)
    (hr : preparedWordSelectView actual=binarySelectPhaseOutput C) (a b c : List Bool)
    (h0 : selectPhaseCode C 0=a) (h1 : selectPhaseCode C 1=b) (h2 : selectPhaseCode C 2=c) :
    actual.tapes 91=a ∧ actual.tapes 92=b ∧ actual.tapes 93=c := by
  have e0 : actual.tapes 91=selectPhaseCode C 0 := congrArg (fun a : BitStackConfig 32 7 => a.tapes 3) hr
  have e1 : actual.tapes 92=selectPhaseCode C 1 := congrArg (fun a : BitStackConfig 32 7 => a.tapes 4) hr
  have e2 : actual.tapes 93=selectPhaseCode C 2 := congrArg (fun a : BitStackConfig 32 7 => a.tapes 5) hr
  exact ⟨e0.trans h0,e1.trans h1,e2.trans h2⟩

private theorem actual_codes (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) (a b c : List Bool)
    (h0 : selectPhaseCode (phaseWeightCoefficients nn ns ds ps ss fn fs) 0=a)
    (h1 : selectPhaseCode (phaseWeightCoefficients nn ns ds ps ss fn fs) 1=b)
    (h2 : selectPhaseCode (phaseWeightCoefficients nn ns ds ps ss fn fs) 2=c) :
    let run := bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
      (binaryPreparedWordInput nn ns ds ps ss qs fn fs)
    run.tapes 91=a ∧ run.tapes 92=b ∧ run.tapes 93=c := by
  have h := binary_prepared_word_execution
  unfold BinaryPreparedWordContract at h
  have hr := h nn ns ds ps ss qs fn fs hD
  with_reducible exact (codes_of_view
    (bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
      (binaryPreparedWordInput nn ns ds ps ss qs fn fs))
    (phaseWeightCoefficients nn ns ds ps ss fn fs) hr.2.2.1 a b c h0 h1 h2)

private def fields : Fin 6 → ℤ := ![1,2,2,1,3,2]
private def signs : Fin 6 → Bool := fun i => decide (fields i<0)
private def mags : Fin 6 → List Bool := fun i => (fields i).natAbs.bits
private theorem reference_table : phaseWeightCoefficients true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
    signs mags=![30,-48,-12] := by funext i; fin_cases i <;> decide

/-- Same actual nonzero phase/table/prepare run, now also producing its SELECT phases. -/
example :
    let run := bitStackRun binaryPreparedWordProgram
      (binaryPreparedWordBudget true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits signs mags)
      (binaryPreparedWordInput true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits signs mags)
    run.tapes 91=[false,false] ∧ run.tapes 92=[true,true] ∧ run.tapes 93=[true,false] := by
  exact actual_codes true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits
    signs mags (by decide) [false,false] [true,true] [true,false]
    (by simpa only [reference_table] using (show selectPhaseCode ![30,-48,-12] 0=[false,false] by decide))
    (by simpa only [reference_table] using (show selectPhaseCode ![30,-48,-12] 1=[true,true] by decide))
    (by simpa only [reference_table] using (show selectPhaseCode ![30,-48,-12] 2=[true,false] by decide))

/-- Metadata for the finite word does not introduce extra input-oracle calls. -/
example (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool)
    (hD : 0<binaryLSBValue ds) (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ) :
    let run := bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
      (binaryPreparedWordInput nn ns ds ps ss qs fn fs)
    adjointQueryCount (preparedPhysicalAAWord n p q run i₀ r)=2*r+1 := by
  have h := prepared_word_machine_word
  unfold PreparedWordConsumer at h
  with_reducible exact (h nn ns ds ps ss qs fn fs hD n p q i₀ r).2.1

end Qatlib.Tests.LCHSPreparedWord
