import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonFiniteSource
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MpsAdaptation.MpsTransfer

/-!
# One joint spectral source for the finite Poisson clock

One diagonalization of the literal unitary supplies the basis, phases, initial
spectral state and its Born weights. All truncated cross moments refer to those
same witnesses; no second existential moment representation is selected.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Classical BigOperators

/-- The literal Poisson clock produces one compatible spectral basis, state and
finite distribution, with the complete truncated sesquilinear moment law. -/
theorem poisson_joint_spectral_source (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (W : Operator (N+2)) (z : Fin (N+2) → ℂ)
      (gamma : Qatlib.Foundations.PureStateMath.QState (Fin (N+2))) (p : FinDist (Fin (N+2))),
      W ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ ∧
      (∀ j, ‖z j‖ = 1) ∧ (∀ j, gamma j = star (W 0 j)) ∧
      (∀ j, p.prob j = Complex.normSq (gamma j)) ∧ Qatlib.Foundations.PureStateMath.Normalized gamma ∧
      W *ᵥ gamma = Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2)) ∧
      poissonClock N s * W = W * Matrix.diagonal z ∧
      ∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j : ℂ) * star (z j ^ a) * z j ^ b) =
          (s : ℂ)^(a-b+(b-a)) := by
  obtain ⟨W, z, hleft, hright, hz, hspec⟩ :=
    exists_unitary_phase_diagonalization (poissonClock N s)
      (poissonClock_unitary N s hs)
  let gamma : Qatlib.Foundations.PureStateMath.QState (Fin (N+2)) :=
    W.conjTranspose *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2))
  have hgamma (j : Fin (N+2)) : gamma j = star (W 0 j) := by
    simp [gamma, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, Matrix.conjTranspose_apply]
  have hrow : ∑ j, Complex.normSq (W 0 j) = 1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, mul_comm] using
      congrArg (fun A : Operator (N+2) => A 0 0) hleft
  have hmass : ∑ j, Complex.normSq (gamma j) = 1 := by
    simp_rw [hgamma, Complex.star_def, Complex.normSq_conj]
    exact hrow
  let p : FinDist (Fin (N+2)) :=
    ⟨fun j => Complex.normSq (gamma j),
      fun j => Complex.normSq_nonneg (gamma j), hmass⟩
  have hp (j : Fin (N+2)) : p.prob j = Complex.normSq (W 0 j) := by
    change Complex.normSq (gamma j) = Complex.normSq (W 0 j)
    rw [hgamma, Complex.star_def, Complex.normSq_conj]
  have hnormalized : Qatlib.Foundations.PureStateMath.Normalized gamma := by
    simpa only [Qatlib.Foundations.PureStateMath.Normalized, Complex.normSq_eq_norm_sq] using hmass
  have hprepare : W *ᵥ gamma = Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2)) := by
    change W *ᵥ (W.conjTranspose *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2))) = _
    rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have hintertwine : poissonClock N s * W = W * Matrix.diagonal z := by
    rw [hspec, Matrix.mul_assoc, hright, Matrix.mul_one]
  have hm (t : ℕ) (ht : t ≤ N+1) :
      ∑ j, (p.prob j : ℂ) * z j ^ t = (s : ℂ) ^ t := by
    calc
      (∑ j, (p.prob j : ℂ) * z j ^ t) = (poissonClock N s ^ t) 0 0 := by
        rw [unitary_diagonalization_pow (poissonClock N s) W z
          hleft hright hspec t, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
        simp_rw [hp]
        change (∑ j, (Complex.normSq (W 0 j) : ℂ) * z j ^ t) =
          ∑ j, (W 0 j * z j ^ t) * (starRingEnd ℂ) (W 0 j)
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.normSq_eq_conj_mul_self]
        ring
      _ = (s : ℂ) ^ t := poissonClock_return N s t ht
  refine ⟨W, z, gamma, p, ?_, hz, hgamma, (fun _ => rfl),
    hnormalized, hprepare, hintertwine, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hleft
  · intro a b ha hb
    by_cases hab : a ≤ b
    · have he (j : Fin (N+2)) :
          (p.prob j : ℂ) * star (z j ^ a) * z j ^ b =
            (p.prob j : ℂ) * z j ^ (b-a) := by
        rw [mul_assoc, phase_power_cross_of_le (z j) (hz j) a b hab]
      simp_rw [he]
      rw [hm (b-a) (by omega), Nat.sub_eq_zero_of_le hab, zero_add]
    · have hba : b ≤ a := by omega
      have he (j : Fin (N+2)) :
          star (z j ^ a) * z j ^ b = star (z j ^ (a-b)) := by
        have h := congrArg star (phase_power_cross_of_le (z j) (hz j) b a hba)
        simpa [star_mul, mul_comm] using h
      simp_rw [mul_assoc, he]
      have hstar : (∑ j, (p.prob j : ℂ) * star (z j ^ (a-b))) =
          star (∑ j, (p.prob j : ℂ) * z j ^ (a-b)) := by
        simp [map_sum, star_mul, mul_comm]
      rw [hstar, hm (a-b) (by omega), Nat.sub_eq_zero_of_le hba, add_zero]
      simp

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
