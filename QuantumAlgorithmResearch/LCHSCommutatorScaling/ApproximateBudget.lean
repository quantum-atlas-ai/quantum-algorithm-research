import QuantumAlgorithmResearch.LCHSCommutatorScaling.Precision
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! # Paid accesses for the actual approximate-coefficient circuit

The coefficient perturbation theorem supplies the positive mass of the same
approximate circuit used here. Its window uses the physical norm lower bound
`1 / D`; all forward and inverse accesses are charged for that window. The
ledger does not provide finite-bit coefficient generation or local synthesis.
-/
set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem approximate_repeated_counts (k : ℕ) (g : StaticLchsInstruction)
    (xs : List StaticLchsInstruction) :
    ((List.replicate k xs).flatten).count g = k * xs.count g := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih,
      Nat.add_mul, Nat.one_mul]
    omega

/-- G16: the actual approximate coefficients have a nonempty bounded window,
with both directions of every input, SELECT, and coefficient access retained. -/
theorem rescaled_lcu_approximate_access_budget
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I) (d : Fin 3 → ℂ) (δ : ℝ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν)
    (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) (hδ : 0 < δ) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let D := 1 + (|ω| + |a|) / ν
    (∑ j, ‖d j - coeff j‖) ≤ δ → δ ≤ 1 / (2 * D) →
    let α := coefficientMass d
    let m := staticLchsWindow α (1 / D)
    0 < m ∧ (m : ℝ) ≤ 2 * D * (D + δ) + 1 ∧
    ∀ j : Fin m,
      ((staticLchsWord j.val).count .inputF +
        (staticLchsWord j.val).count .inputB : ℝ) ≤ 4 * D * (D + δ) + 3 ∧
      ((staticLchsWord j.val).count .selectF +
        (staticLchsWord j.val).count .selectB : ℝ) ≤ 4 * D * (D + δ) + 3 ∧
      (staticLchsWord j.val).count .coefF = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .coefB = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .reflect = j.val ∧
      (staticLchsWord j.val).count .mark = j.val ∧
      (staticLchsWord j.val).length = 10 * j.val + 4 := by
  dsimp only
  intro hcoeff hδD
  let D := 1 + (|ω| + |a|) / ν
  let α := coefficientMass d
  let m := staticLchsWindow α (1 / D)
  obtain ⟨hα, hαupper, _, _⟩ := rescaled_lcu_approximate_physical_output
    I P Q B a ω ν t i₀ d δ hP hQ hPP hQQ hPQ hB hν hsq hδ hcoeff hδD
  change α ≤ D + δ at hαupper
  have hD : 0 < D := by dsimp [D]; positivity
  have hτ : 0 < 1 / D := by positivity
  obtain ⟨hm, hwindow⟩ := static_lchs_window_bound α (1 / D) hα hτ
  have hratio : 2 * α / (1 / D) = 2 * D * α := by
    field_simp
  have hmb : (m : ℝ) ≤ 2 * D * (D + δ) + 1 := by
    calc
      (m : ℝ) ≤ 2 * α / (1 / D) + 1 := hwindow
      _ = 2 * D * α + 1 := by rw [hratio]
      _ ≤ 2 * D * (D + δ) + 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hαupper (show 0 ≤ 2 * D by positivity)) (le_refl 1)
  refine ⟨hm, hmb, ?_⟩
  intro j
  obtain ⟨_, _, hsf, hsb, hif, hib, hcf, hcb, _, hlen⟩ :=
    static_lchs_actual_expanded_prepare_select_amplification I 3 d
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) B 0 i₀ j.val hα (rescaledUnitaries_unitary P Q hP hQ) hB
  have hj : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt.le
  refine ⟨?_, ?_, hcf, hcb, ?_, ?_, hlen⟩
  · rw [hif, hib]
    push_cast
    linarith
  · rw [hsf, hsb]
    push_cast
    linarith
  · simp [staticLchsWord, approximate_repeated_counts]
  · simp [staticLchsWord, approximate_repeated_counts]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
