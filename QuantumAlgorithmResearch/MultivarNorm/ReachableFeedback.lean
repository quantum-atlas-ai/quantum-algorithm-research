module

public import QuantumAlgorithmResearch.MultivarNorm.SupportedPath

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Full-unitary feedback yields the reachable transfer polynomial

The state and external blocks are compressions of the complete macro. No
closed-column equation drops its arbitrary failure or completion components.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H R I O : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

/-- G26: finite internal paths of the real word equal the source transfer series. -/
theorem feedback_reachable_corner (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (A : Matrix H R ℂ) (L : Matrix H O ℂ) (J : Matrix H I ℂ) (P : Matrix R R ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hps : OrderedFeedbackPorts U ps)
    (hA : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry A) (hLA : Lᴴ * A = 0) (hAJ : Aᴴ * J = 0)
    (hN : feedbackActiveProjector ps = A * P * Aᴴ)
    (hP : P * P = P) (hB : P * (Aᴴ * U * J) = Aᴴ * U * J)
    (hT : P * (Aᴴ * U * A) * P = (Aᴴ * U * A) * P) :
    compress L (evaluate U (feedbackCircuit ps)) J =
      compress L U J + (Lᴴ * U * A) *
        (∑ t ∈ Finset.range ps.length, (Aᴴ * U * A) ^ t) * (Aᴴ * U * J) := by
  let N := feedbackActiveProjector ps
  let T := Aᴴ * U * A
  let R₀ := P * T * P
  let Q := N * U * N
  have hN₀ : N = A * P * Aᴴ := hN
  have hAA : Aᴴ * A = 1 := hA
  have hNA : N * A = A * P := by
    calc
      _ = A * P * (Aᴴ * A) := by rw [hN₀]; simp only [Matrix.mul_assoc]
      _ = A * P := by rw [hAA, Matrix.mul_one]
  have hQA : Q * A = A * R₀ := by
    calc
      _ = N * U * (N * A) := by simp only [Q, Matrix.mul_assoc]
      _ = A * R₀ := by
        rw [hNA, hN₀]
        simp only [R₀, T, Matrix.mul_assoc]
  have hpow : ∀ t : ℕ, Q ^ t * A = A * R₀ ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        calc
          _ = Q ^ t * (Q * A) := by rw [pow_succ, Matrix.mul_assoc]
          _ = (Q ^ t * A) * R₀ := by rw [hQA, Matrix.mul_assoc]
          _ = A * (R₀ ^ t * R₀) := by rw [ih, Matrix.mul_assoc]
          _ = A * R₀ ^ (t + 1) := by rw [pow_succ]
  have hcornerpow (t : ℕ) : Aᴴ * Q ^ t * A = R₀ ^ t := by
    rw [Matrix.mul_assoc, hpow, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have hterm (t : ℕ) :
      Lᴴ * U * N * Q ^ t * N * U * J = (Lᴴ * U * A) * T ^ t * (Aᴴ * U * J) := by
    calc
      _ = (Lᴴ * U * A) * P * (Aᴴ * Q ^ t * A) * P * (Aᴴ * U * J) := by
        rw [hN₀]
        simp only [Matrix.mul_assoc]
      _ = (Lᴴ * U * A) * (P * (P * T * P) ^ t * P * (Aᴴ * U * J)) := by
        rw [hcornerpow]
        simp only [R₀, Matrix.mul_assoc]
      _ = (Lᴴ * U * A) * T ^ t * (Aᴴ * U * J) := by
        rw [feedback_supported_power P T (Aᴴ * U * J) hP hB hT t]
        simp only [Matrix.mul_assoc]
  have hLN : Lᴴ * N = 0 := by
    rw [hN₀]
    simpa only [Matrix.mul_assoc, Matrix.zero_mul] using
      congrArg (fun X => X * P * Aᴴ) hLA
  have hNJ : N * J = 0 := by
    rw [hN₀, Matrix.mul_assoc, Matrix.mul_assoc, hAJ, Matrix.mul_zero, Matrix.mul_zero]
  rw [feedback_paths_compress U ps L J hU hps hLN hNJ]
  congr 1
  simp only [feedbackPathSum, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _ht
  exact hterm t

end QuantumAlgorithmResearch.MultivarNorm
