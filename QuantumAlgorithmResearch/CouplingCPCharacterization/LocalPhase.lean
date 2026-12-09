import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalColumns
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # One common phase for the prescribed fixed-angle free/blocked isometry -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
set_option autoImplicit false
set_option maxHeartbeats 4000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

noncomputable def occupiedMass : ℝ := (2 - Real.sqrt 2) / 4
noncomputable def vacantMass : ℝ := (2 + Real.sqrt 2) / 4

theorem sine_mass : cv sineCoeff * star (cv sineCoeff) = (occupiedMass : ℂ) := by
  simp [cv, sineCoeff, occupiedMass]
  ring_nf
  norm_num [sqrt2_sq, Complex.I_sq]
  ring

theorem cosine_mass : cv cosineCoeff * star (cv cosineCoeff) = (vacantMass : ℂ) := by
  simp [cv, cosineCoeff, vacantMass]
  ring_nf
  norm_num [sqrt2_sq, Complex.I_sq]
  ring

theorem sine_cosine_ratio : cv sineCoeff = ((Real.sqrt 2 - 1 : ℝ) : ℂ) * cv cosineCoeff := by
  simp [cv, sineCoeff, cosineCoeff]
  ring_nf
  norm_num [sqrt2_sq]
  ring

theorem fixed_angle_mass_ratio : occupiedMass / vacantMass = 3 - 2 * Real.sqrt 2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs := Real.sqrt_nonneg 2
  have hv : vacantMass ≠ 0 := by unfold vacantMass; positivity
  apply (div_eq_iff hv).mpr
  dsimp [occupiedMass, vacantMass]
  nlinarith

private theorem mass_positive : 0 < occupiedMass ∧ 0 < vacantMass ∧ 0 < Real.sqrt 2 - 1 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs := Real.sqrt_nonneg 2
  dsimp [occupiedMass, vacantMass]
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem mass_sqrt_relation : Real.sqrt occupiedMass =
    (Real.sqrt 2 - 1) * Real.sqrt vacantMass := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hb := Real.sq_sqrt (le_of_lt mass_positive.1)
  have he := Real.sq_sqrt (le_of_lt mass_positive.2.1)
  have hb0 := Real.sqrt_nonneg occupiedMass
  have he0 := Real.sqrt_nonneg vacantMass
  have hp := mass_positive.2.2
  have hmass : occupiedMass = (Real.sqrt 2 - 1) ^ 2 * vacantMass := by
    dsimp [occupiedMass, vacantMass]
    nlinarith [sq_nonneg (Real.sqrt 2 - 1)]
  have hsq : ((Real.sqrt 2 - 1) * Real.sqrt vacantMass) ^ 2 = occupiedMass := by
    rw [mul_pow, he, ← hmass]
  nlinarith [mul_nonneg (le_of_lt hp) he0]

/-- A proof-side phase; no physical conditional phase is removed for free. -/
noncomputable def commonPhase : ℂ := cv cosineCoeff / (Real.sqrt vacantMass : ℂ)

theorem commonPhase_amplitudes :
    commonPhase * star commonPhase = 1 ∧
      cv sineCoeff = commonPhase * (Real.sqrt occupiedMass : ℂ) ∧
      cv cosineCoeff = commonPhase * (Real.sqrt vacantMass : ℂ) := by
  let c : ℂ := (Real.sqrt vacantMass : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Real.sqrt_ne_zero'.mpr mass_positive.2.1)
  have hcstar : star c = c := by simp [c]
  have hcsq : c * c = (vacantMass : ℂ) := by
    dsimp only [c]
    rw [← pow_two]
    exact_mod_cast Real.sq_sqrt (le_of_lt mass_positive.2.1)
  have hC : commonPhase * c = cv cosineCoeff := div_mul_cancel₀ _ hc
  refine ⟨?_, ?_, hC.symm⟩
  · unfold commonPhase
    change (cv cosineCoeff / c) * star (cv cosineCoeff / c) = 1
    have hconj : star (cv cosineCoeff / c) = star (cv cosineCoeff) / c := by
      simp [c, RCLike.star_def]
    rw [hconj]
    rw [div_mul_div_comm, cosine_mass, ← hcsq, div_self (mul_ne_zero hc hc)]
  · rw [sine_cosine_ratio, mass_sqrt_relation, Complex.ofReal_mul]
    change ((Real.sqrt 2 - 1 : ℝ) : ℂ) * cv cosineCoeff =
      commonPhase * (((Real.sqrt 2 - 1 : ℝ) : ℂ) * c)
    rw [mul_left_comm, hC]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
