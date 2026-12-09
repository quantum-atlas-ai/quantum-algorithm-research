module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailSecular
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetFourRailSecularRegression

open Matrix
open Qatlib.Foundations.PureStateMath.Reflection
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators

private noncomputable def b : ℝ := (2 - Real.sqrt 2) / 4

private theorem sqrt_two_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 := by
  exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private theorem fixed_weak_mass :
    (7 / 8 : ℝ) * b + 1 / 16 = (16 - 7 * Real.sqrt 2) / 32 := by
  unfold b
  ring

private theorem endpoint_denominator_positive : 0 < 16 - 7 * Real.sqrt 2 := by
  linarith only [sqrt_two_bounds.2]

/-- For the measured pi-over-four LCHS phase, every marked joint
weight table satisfies the exact weak-payload distance certificate once
its positive outlier is supplied by the secular equation. -/
theorem paid_phase_secular_exact_constant
    (w v : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (htotal : (∑ i, w i) + (∑ i, v i) = 1) (z : ℝ) (hz : 0 < z)
    (hsec : (1 - b) * (∑ i, w i / (z + w i / 2)) +
      b * (∑ i, v i / (z + v i / 2)) = b + (1 - 2 * b) * (∑ i, w i)) :
    let q := b + (1 - 2 * b) * (∑ i, w i)
    let p := (7 / 8 : ℝ) * q + 1 / 16
    z / (16 * p) ≤ 7 / (4 * (16 - 7 * Real.sqrt 2)) := by
  have hb : (1 / 8 : ℝ) ≤ b := by unfold b; linarith only [sqrt_two_bounds.2]
  have hb' : b ≤ (1 / 4 : ℝ) := by unfold b; linarith only [sqrt_two_bounds.1]
  have h := four_rail_one_eighth_secular_bound b hb hb' w v hw hv htotal z hz hsec
  have he : (7 / 8 : ℝ) / (16 * ((7 / 8 : ℝ) * b + 1 / 16)) =
      7 / (4 * (16 - 7 * Real.sqrt 2)) := by
    rw [fixed_weak_mass]
    have hh : (16 : ℝ) * ((16 - 7 * Real.sqrt 2) / 32) =
        (16 - 7 * Real.sqrt 2) / 2 := by ring
    rw [hh]
    have hhalf : 0 < ((16 - 7 * Real.sqrt 2) / 2 : ℝ) :=
      div_pos endpoint_denominator_positive (by norm_num)
    field_simp [endpoint_denominator_positive.ne', hhalf.ne']
    ring
  simpa only [he] using h

/-- The uniform weak table supplies the exact outlier and mass that
attain the certified distance in the scalar comparison. -/
theorem paid_phase_uniform_weak_certificate :
    ((1 - b) * (∑ _ : Fin 4, (0 : ℝ) / ((7 / 8 : ℝ) + 0 / 2)) +
      b * (∑ _ : Fin 4, (1 / 4 : ℝ) / ((7 / 8 : ℝ) + (1 / 4 : ℝ) / 2)) = b) ∧
    (7 / 8 : ℝ) * b + 1 / 16 = (16 - 7 * Real.sqrt 2) / 32 := by
  exact ⟨four_rail_uniform_weak_secular b, fixed_weak_mass⟩

/-- The actual rank-one versus diagonal comparison on the two
marked payload blocks derives the secular bound from its eigenvector. -/
theorem paid_phase_marked_eigenvector_bound
    (w v : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (htotal : (∑ i, w i) + (∑ i, v i) = 1)
    (q : ℝ) (hq : 0 < q) (hmass : q = b + (1 - 2 * b) * (∑ i, w i))
    (u f : Fin 4 → ℂ)
    (hu : ∀ i, Complex.normSq (u i) = (1 - b) * w i / q)
    (hf : ∀ i, Complex.normSq (f i) = b * v i / q)
    (x : Fin 4 ⊕ Fin 4 → ℂ) (hx : x ≠ 0) (z : ℝ) (hz : 0 < z)
    (heig : fourRailMarkedDifference w v u f *ᵥ x = (z : ℂ) • x) :
    z / (16 * ((7 / 8 : ℝ) * q + 1 / 16)) ≤ 7 / (4 * (16 - 7 * Real.sqrt 2)) := by
  have hs := four_rail_marked_outlier_secular b q hq w v hw hv u f hu hf x hx z hz heig
  rw [hmass] at hs ⊢
  exact paid_phase_secular_exact_constant w v hw hv htotal z hz hs

/-- When the only populated rail carries one weak payload, the
matching and mismatching coordinates have opposite half eigenvalues.
The full half trace norm is one half. -/
theorem single_rail_full_half_trace_norm :
    let ψ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    let R := Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ))
    (outerProduct ψ - R).traceNorm / 2 = (1 / 2 : ℝ) := by
  intro ψ R
  let d : Fin 2 → ℝ := fun _ => 1 / 2
  have htr : Matrix.trace (outerProduct ψ) = 1 := by
    norm_num [Qatlib.Foundations.PureStateMath.BornBridge.trace_outerProduct,
      Fin.sum_univ_two, ψ]
  have hsum : (∑ i, d i) = 1 := by norm_num [d, Fin.sum_univ_two]
  have hzero : ψ 1 = 0 := by simp [ψ]
  obtain ⟨hz, hroot⟩ := half_trace_norm_pure_minus_diagonal_secular ψ d htr
    (fun i => show 0 ≤ d i by norm_num [d]) hsum 1 hzero (by norm_num [d])
  let z := (outerProduct ψ - R).traceNorm / 2
  have hR : Matrix.diagonal (fun i => (d i : ℂ)) = R := by
    simp [R, d]
  rw [hR] at hz hroot
  change 0 < z at hz
  change (∑ i, Complex.normSq (ψ i) / (z + d i)) = 1 at hroot
  have heq : (1 : ℝ) / (z + 1 / 2) = 1 := by
    simpa [Fin.sum_univ_two, ψ, d] using hroot
  have hden : z + 1 / 2 ≠ 0 := by linarith
  have h := (div_eq_iff hden).mp heq
  change z = 1 / 2
  linarith

end Qatlib.Tests.NormalizedTargetFourRailSecularRegression
