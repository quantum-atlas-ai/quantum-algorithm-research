import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDiagonal
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseFixed
import Qatlib.Foundations.PureStateMath.BornBridge.PhyslibStates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Every pure fixed density is an actual phase-modulated qsample -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false
open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The standard pure-density predicate supplies a vector, rather than assuming one. -/
theorem pure_density_vector (A : Matrix Ω Ω ℂ) (hpsd : A.PosSemidef)
    (htr : Matrix.trace A = 1) (hid : A * A = A) :
    ∃ v : Ω → ℂ, A = fun x y => v x * star (v y) := by
  let ρ : MState Ω := Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState Ω ⟨A, hpsd, htr⟩
  have hm : ρ.m = A := rfl
  have hp : ρ.purity = 1 := by
    apply Subtype.ext
    change (Matrix.trace (ρ.m * ρ.m)).re = 1
    rw [hm, hid, htr]
    rfl
  obtain ⟨ψ, hψ⟩ := (MState.pure_iff_purity_one ρ).mpr hp
  refine ⟨ψ, ?_⟩
  have h := congrArg MState.m hψ
  ext x y
  simpa only [hm, MState.pure_apply, starRingEnd_apply] using congrFun (congrFun h x) y

theorem pure_fixed_phase_representation {S : CouplingSource Ω} (π : StationaryLaw S)
    (hi : Irreducible S) (A : Matrix Ω Ω ℂ) (hpsd : A.PosSemidef)
    (htr : Matrix.trace A = 1) (hid : A * A = A) (hfix : weightedLift S π A = A) :
    ∃ z : Ω → ℂ, UnitPhases z ∧ A = phaseProjector π z := by
  obtain ⟨v, hv⟩ := pure_density_vector A hpsd htr hid
  let z : Ω → ℂ := fun x => v x / sourceAmplitude π x
  have hdiag (x : Ω) : Complex.normSq (v x) = π.prob x := by
    have h := weightedLift_fixed_diagonal π hi A hfix x
    rw [htr, mul_one, hv] at h
    change v x * (starRingEnd ℂ) (v x) = (π.prob x : ℂ) at h
    rw [Complex.mul_conj] at h
    exact_mod_cast h
  have hamp (x : Ω) : Complex.normSq (sourceAmplitude π x) = π.prob x := by
    simp [sourceAmplitude, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (le_of_lt (π.positive x))]
  refine ⟨z, ?_, ?_⟩
  · intro x
    dsimp [z]
    rw [Complex.normSq_div, hdiag, hamp, div_self (ne_of_gt (π.positive x))]
  · rw [hv]
    ext x y
    simp [phaseProjector, z, sourceAmplitude_ne_zero, mul_div_cancel₀]

/-- Classification of all pure fixed densities of the same source lift. -/
theorem pure_fixed_iff_phase_support {S : CouplingSource Ω} (π : StationaryLaw S)
    (hi : Irreducible S) (A : Matrix Ω Ω ℂ) :
    (A.PosSemidef ∧ Matrix.trace A = 1 ∧ A * A = A ∧ weightedLift S π A = A) ↔
      ∃ z : Ω → ℂ, UnitPhases z ∧ A = phaseProjector π z ∧
        ∀ a b x y, 0 < S.coupling a b x y → phaseCoherence z a b = phaseCoherence z x y := by
  constructor
  · rintro ⟨hpsd, htr, hid, hfix⟩
    obtain ⟨z, hz, hAz⟩ := pure_fixed_phase_representation π hi A hpsd htr hid hfix
    refine ⟨z, hz, hAz, (phaseProjector_fixed_iff π z hz).mp ?_⟩
    rwa [← hAz]
  · rintro ⟨z, hz, rfl, hs⟩
    obtain ⟨hpsd, htr, hid⟩ := phaseProjector_density π z hz
    exact ⟨hpsd, htr, hid, (phaseProjector_fixed_iff π z hz).mpr hs⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
