import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.HarmlessFailureProgramming
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockModel
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! An explicit countable ordinary-unitary family, all with original Hilbert
amplitude 3/5. Its state reflections are pairwise different even modulo scalar
phase. A finite program-only processor cannot implement them all with positive
success and harmless repaired failures. No continuity or uniform success is used.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

/-- Rational unit-circle points; each natural label gives a distinct phase. -/
noncomputable def programPhase (t : ℕ) : ℂ :=
  ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I)

/-- Ordinary two-dimensional unitary, with a fixed target-coordinate amplitude. -/
noncomputable def programOracle (t : ℕ) : Operator 2 :=
  !![(3/5:ℂ), -(4/5:ℂ) * star (programPhase t);
      (4/5:ℂ) * programPhase t, (3/5:ℂ)]

noncomputable def programTargetProjector : Operator 2 := Matrix.diagonal ![1,0]

/-- Reflection about the actual state prepared by that ordinary oracle. -/
noncomputable def programReflection (t : ℕ) : Operator 2 :=
  1 - (2:ℂ) • outerProduct (ApplyGate (programOracle t) (Qatlib.Foundations.PureStateMath.Ket 0))

private theorem phase_den_ne_zero (t : ℕ) : (t : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp at hh

/-- Each rational phase is on the unit circle. -/
theorem programPhase_norm (t : ℕ) : ‖programPhase t‖ = 1 := by
  have hc : (t : ℂ) + Complex.I = star ((t : ℂ) - Complex.I) := by simp
  rw [programPhase, norm_div, hc, norm_star, div_self (norm_ne_zero_iff.mpr (phase_den_ne_zero t))]

/-- No finite truncation loses distinctness of the target phases. -/
theorem programPhase_injective : Function.Injective programPhase := by
  intro t u h
  have he := (div_eq_div_iff (phase_den_ne_zero t) (phase_den_ne_zero u)).mp h
  have hi := congrArg Complex.im he
  simp [Complex.mul_im] at hi
  have ht : (t : ℝ) = (u : ℝ) := by linarith
  exact_mod_cast ht

private theorem phase_star_mul (t : ℕ) : star (programPhase t) * programPhase t = 1 := by
  change (starRingEnd ℂ) (programPhase t) * programPhase t = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, programPhase_norm]
  norm_num

/-- The constructed original oracle is genuinely unitary. -/
theorem programOracle_unitary (t : ℕ) :
    programOracle t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hz : (starRingEnd ℂ) (programPhase t) * programPhase t = 1 := phase_star_mul t
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [programOracle, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.conjTranspose_apply, map_ofNat, map_div₀, RCLike.star_def]
  all_goals ring_nf
  all_goals linear_combination (16/25:ℂ) * hz

/-- The original projector/input amplitude is exactly known and interior. -/
theorem programOracle_amplitude (t : ℕ) :
    poissonBlockAmplitude programTargetProjector (Qatlib.Foundations.PureStateMath.Ket 0) (programOracle t) = 3/5 := by
  norm_num [poissonBlockAmplitude, programTargetProjector, programOracle,
    branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, ApplyGate, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  norm_num

/-- The target is the actual unit-vector reflection, including its full data space. -/
theorem programReflection_unitary (t : ℕ) :
    programReflection t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h := outerProduct_reflection_unitary
    (normalized_applyGate (programOracle_unitary t) (normalized_ket 0))
  have he : programReflection t =
      -ReflectionAbout (outerProduct (ApplyGate (programOracle t) (Qatlib.Foundations.PureStateMath.Ket 0))) := by
    simp [programReflection, ReflectionAbout, neg_sub]
  rw [he]
  exact (-(⟨_, h⟩ : Matrix.unitaryGroup (Fin 2) ℂ)).property

private theorem reflection_formula (t : ℕ) : programReflection t =
    !![(7/25:ℂ), -(24/25:ℂ) * star (programPhase t);
       -(24/25:ℂ) * programPhase t, -(7/25:ℂ)] := by
  have hz : (starRingEnd ℂ) (programPhase t) * programPhase t = 1 := phase_star_mul t
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [programReflection, programOracle, outerProduct, ApplyGate, Qatlib.Foundations.PureStateMath.Ket,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, map_ofNat, map_div₀, RCLike.star_def]
  all_goals ring_nf
  all_goals linear_combination -(32/25:ℂ) * hz

/-- Every two distinct labels yield nonscalar relative reflections. -/
theorem programReflections_nonscalar (t u : ℕ) (hne : t ≠ u) :
    ¬ ∃ c : ℂ, (programReflection t)ᴴ * programReflection u = c • (1 : Operator 2) := by
  have hoff : ((programReflection t)ᴴ * programReflection u) 0 1 =
      (168/625:ℂ) * (star (programPhase t) - star (programPhase u)) := by
    rw [reflection_formula, reflection_formula]
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      map_ofNat, map_div₀, RCLike.star_def]
    ring
  rintro ⟨c, hc⟩
  have he := congrFun (congrFun hc 0) 1
  rw [hoff] at he
  norm_num at he
  have hz : star (programPhase t) = star (programPhase u) := by
    exact sub_eq_zero.mp he
  exact hne (programPhase_injective (star_injective hz))

/-- A single finite program-only processor cannot exactly herald this family
with positive success for every oracle and harmless known-repaired failures. -/
theorem program_only_harmless_failure_impossible
    {P S F : Type*} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
    [Fintype F] [DecidableEq F]
    (V : Matrix (Fin 2 × (S ⊕ F)) (Fin 2 × P) ℂ) (hV : Vᴴ * V = 1)
    (q : ℕ → Qatlib.Foundations.PureStateMath.QState P) (v : ℕ → Qatlib.Foundations.PureStateMath.QState S) (w : ℕ → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ t, HarmlessProgramRealizes V (programReflection t) (q t) (v t) (w t))
    (hpositive : ∀ t, 0 < branchMass (v t)) : False := by
  have h := harmless_program_target_card_le (J := Fin (Fintype.card S + 1)) V hV
    (fun j => programReflection j.val) (fun j => q j.val)
    (fun j => v j.val) (fun j => w j.val)
    (fun j => hspec j.val) (fun j => hpositive j.val) (by
      intro i j hij
      exact programReflections_nonscalar i.val j.val (fun h => hij (Fin.ext h)))
  simp only [Fintype.card_fin] at h
  omega
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
