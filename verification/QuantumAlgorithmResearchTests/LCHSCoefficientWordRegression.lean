import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCoefficientWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Independent complete G88 types and actual signed readout/finite-word cases. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Qatlib.Tests.LCHSCoefficientWord
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

def G88 : Prop :=
  (∀ (N : ℤ) (D k s : ℕ) (v : Fin 6 → ℤ),
    0 < D → 0 < v 1 → 0 < v 3 → 0 < v 4 → 0 < v 5 →
    let run := phaseCoefficientMachineRun N D k s v
    let c := phaseCoefficientReadTable run
    let z := phaseCoefficientReadPhase k run
    let d := phaseCoefficientReference z v
    let u := phaseCoefficientCommonScale k v
    0 < u ∧ c = (u*d.1,u*d.2.1,u*d.2.2) ∧
    ∀ (n : ℕ) (P Q : Fin n → Fin 4) (b : ℕ) (i₀ : Reg n) (r : ℕ),
      let actual := localPhysicalAAWord n P Q c.1 c.2.1 c.2.2 b i₀ r
      let plain := localPhysicalAAWord n P Q d.1 d.2.1 d.2.2 b i₀ r
      actual = plain ∧
      adjointQueryCount actual = adjointQueryCount plain ∧
      adjointGateCount actual = adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), evaluate O actual *ᵥ ψ = evaluate O plain *ᵥ ψ)) ∧
  (∀ (A Ω T E Z : BinaryRationalInput), 0 < A.value → A.value < Ω.value →
    let schedule := (computedRawSchedule A Ω T E Z).value
    let v := rawScheduleCoefficientFields A Ω schedule
    let run := phaseCoefficientMachineRun schedule.phaseArgument.num schedule.phaseArgument.den.natAbs
      schedule.phasePrecision schedule.phaseScale v
    let c := phaseCoefficientReadTable run
    let d := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    let u := phaseCoefficientCommonScale schedule.phasePrecision v
    phaseCoefficientReadPhase schedule.phasePrecision run =
      rationalGeneratedPhase A.value Ω.value T.value E.value ∧
    0 < u ∧ c = (u*d.1,u*d.2.1,u*d.2.2) ∧
    ∀ (n : ℕ) (P Q : Fin n → Fin 4) (b : ℕ) (i₀ : Reg n) (r : ℕ),
      let actual := localPhysicalAAWord n P Q c.1 c.2.1 c.2.2 b i₀ r
      let plain := localPhysicalAAWord n P Q d.1 d.2.1 d.2.2 b i₀ r
      actual = plain ∧
      adjointQueryCount actual = adjointQueryCount plain ∧
      adjointGateCount actual = adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), evaluate O actual *ᵥ ψ = evaluate O plain *ᵥ ψ))

example : G88 := by
  unfold G88
  have h := binary_stack_phase_coefficient_word
  unfold PhaseCoefficientWordPackage PhaseCoefficientWordContract RawLchsCoefficientWordContract at h
  with_reducible exact h

/-- The actual negative phase is read from the program and generates the same
finite word at every precision and amplification round. -/
example (n : ℕ) (P Q : Fin n → Fin 4) (b : ℕ) (i₀ : Reg n) (r : ℕ) :
    let v : Fin 6 → ℤ := ![1,2,2,1,3,2]
    let run := phaseCoefficientMachineRun (-2) 3 3 1 v
    let c := phaseCoefficientReadTable run
    c = (30,-48,-12) ∧ phaseCoefficientCommonScale 3 v = 48 ∧
    localPhysicalAAWord n P Q c.1 c.2.1 c.2.2 b i₀ r =
      localPhysicalAAWord n P Q (5/8) (-1) (-1/4) b i₀ r := by
  let v : Fin 6 → ℤ := ![1,2,2,1,3,2]
  let run := phaseCoefficientMachineRun (-2) 3 3 1 v
  have hz : phaseCoefficientReadPhase 3 run = (5/8,-3/4) := by
    have h := phase_coefficient_machine_phase_value (-2) 3 3 1 v (by decide)
    have he : rationalPhaseApprox (((-2 : ℤ) : ℚ)/(3 : ℚ)) 1 3 = (5/8,-3/4) := by
      norm_num [rationalPhaseApprox,dyadicPhaseSquares,dyadicRound,dyadicFloor,
        rationalPhaseTaylor,rationalPhasePower,Finset.sum_range_succ,Nat.factorial,squareGaussianRat]
    exact h.trans he
  have h := phase_coefficient_machine_word (-2) 3 3 1 v
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only at h
  rw [hz] at h
  have hd : phaseCoefficientReference (5/8,-3/4) v = (5/8,-1,-1/4) := by
    change ((5/8 : ℚ), (2/1 : ℚ)*(-3/4)/(3/2), (1/2 : ℚ)*(-3/4)/(3/2)) = _
    norm_num
  rw [hd] at h
  have hc : phaseCoefficientReadTable run = (30,-48,-12) := by
    have hc := h.2.1
    have hS : phaseCoefficientCommonScale 3 v = 48 := by
      change (2 : ℚ)^3*2*1*3 = 48
      norm_num
    rw [hS] at hc
    norm_num only at hc
    exact hc
  dsimp only
  refine ⟨hc,?_,?_⟩
  · change (2 : ℚ)^3*2*1*3 = 48
    norm_num
  · with_reducible exact (h.2.2 n P Q b i₀ r).1

/-- Zero Taylor terms are a legal readout case. Word equality alone does not
assert a successful physical trial outside the original accuracy domain. -/
example :
    let v : Fin 6 → ℤ := ![0,2,2,1,3,2]
    let run := phaseCoefficientMachineRun 0 1 0 0 v
    phaseCoefficientReadPhase 0 run = (0,0) ∧ phaseCoefficientReadTable run = (0,0,0) := by
  let v : Fin 6 → ℤ := ![0,2,2,1,3,2]
  let run := phaseCoefficientMachineRun 0 1 0 0 v
  have hz : phaseCoefficientReadPhase 0 run = (0,0) := by
    have h := phase_coefficient_machine_phase_value 0 1 0 0 v (by decide)
    have he : rationalPhaseApprox ((0 : ℤ) : ℚ) 0 0 = (0,0) := by
      norm_num [rationalPhaseApprox,dyadicPhaseSquares,dyadicRound,dyadicFloor,rationalPhaseTaylor]
    exact h.trans he
  have h := phase_coefficient_machine_table_scale 0 1 0 0 v
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only at h ⊢
  rw [hz] at h
  refine ⟨hz,?_⟩
  simpa [phaseCoefficientReference] using h.2

#print axioms binary_stack_phase_coefficient_word
#print axioms raw_lchs_phase_coefficient_word
end Qatlib.Tests.LCHSCoefficientWord
