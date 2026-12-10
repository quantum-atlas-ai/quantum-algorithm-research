module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackPathConsumers
public import Mathlib.Algebra.Group.Semiconj.Defs
/-! # Removing reachable-support projectors from finite feedback paths

Only one-sided invariance is used. Transition behaviour outside the response
span remains unrestricted, as do all failure blocks of the full macro.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {R I O : Type} [Fintype R] [DecidableEq R]

/-- Every supported transition power agrees on the actual reachable input. -/
theorem feedback_supported_power (P T : Matrix R R ℂ) (B : Matrix R I ℂ)
    (hP : P * P = P) (hB : P * B = B) (hT : P * T * P = T * P) (t : ℕ) :
    P * (P * T * P) ^ t * P * B = T ^ t * B := by
  have hs : SemiconjBy P (P * T * P) T := by
    change P * (P * T * P) = T * P
    calc
      _ = (P * P) * T * P := by simp only [Matrix.mul_assoc]
      _ = T * P := by rw [hP, hT]
  rw [(hs.pow_right t).eq]
  calc
    T ^ t * P * P * B = T ^ t * ((P * P) * B) := by simp only [Matrix.mul_assoc]
    _ = T ^ t * B := by rw [hP, hB]

/-- G25: the actual finite path series has its source transfer meaning. -/
theorem feedback_supported_series (P T : Matrix R R ℂ)
    (B : Matrix R I ℂ) (C : Matrix O R ℂ) (L : ℕ)
    (hP : P * P = P) (hB : P * B = B) (hT : P * T * P = T * P) :
    (∀ t : ℕ, P * (P * T * P) ^ t * P * B = T ^ t * B) ∧
    C * P * (∑ t ∈ Finset.range L, (P * T * P) ^ t) * P * B =
      C * (∑ t ∈ Finset.range L, T ^ t) * B := by
  refine ⟨feedback_supported_power P T B hP hB hT, ?_⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _ht
  simpa only [Matrix.mul_assoc] using
    congrArg (fun A => C * A) (feedback_supported_power P T B hP hB hT t)

end QuantumAlgorithmResearch.MultivarNorm
