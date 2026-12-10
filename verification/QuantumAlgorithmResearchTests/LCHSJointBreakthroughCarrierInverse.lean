module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCarrierInverse

import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCarrierInverse

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The actual frequency phase used by a finite LCHS rule. -/
noncomputable def carrierPhase (k x : ℝ) : ℂ :=
  Complex.exp (((-k * x : ℝ) : ℂ) * Complex.I)

/-- An exponentially normalized right-anchored primitive sample of a scalar transfer. -/
noncomputable def carrierPrimitive (Y x : ℝ) (q : ℕ) (f : ℝ → ℂ) : ℂ :=
  (Real.exp x : ℂ) *
    if q = 0 then f x
    else (-1 : ℂ) ^ q * ∫ y in x..Y,
      ((((y - x) ^ (q - 1) / ((q - 1).factorial : ℝ) : ℝ) : ℂ) * f y)

/-- The finite coefficient-to-sample map with the absolute weight norm
on its input and the supremum norm on its output. -/
noncomputable def carrierSampleMap {I S : Type*} [Fintype I]
    (C : Matrix S I ℂ) : (PiLp 1 (fun _ : I => ℂ)) →L[ℂ] (S → ℂ) := by
  let e := WithLp.linearEquiv 1 ℂ (I → ℂ)
  letI : FiniteDimensional ℂ (PiLp 1 (fun _ : I => ℂ)) := e.symm.finiteDimensional
  exact ((Matrix.mulVecLin C).comp e.toLinearMap).toContinuousLinearMap

private theorem carrierSampleMap_apply {I S : Type*} [Fintype I]
    (C : Matrix S I ℂ) (w : PiLp 1 (fun _ : I => ℂ)) (s : S) :
    carrierSampleMap C w s = ∑ i, C s i * w i := by
  change Matrix.mulVecLin C (fun i => w i) s = _
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]

private theorem carrierSampleMap_sub_le {I S : Type*} [Fintype I] [Fintype S]
    (C₀ C : Matrix S I ℂ) (η : ℝ) (hη : 0 ≤ η) (hentry : ∀ s i, ‖C₀ s i - C s i‖ ≤ η) :
    ‖carrierSampleMap C₀ - carrierSampleMap C‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro w
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hη (norm_nonneg w))).2
  intro s
  simp only [sub_apply, Pi.sub_apply, carrierSampleMap_apply,
    ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    ‖∑ i, (C₀ s i - C s i) * w i‖ ≤ ∑ i, ‖(C₀ s i - C s i) * w i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, η * ‖w i‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hentry s i) (norm_nonneg (w i))
    _ = η * ‖w‖ := by rw [PiLp.norm_eq_of_L1, Finset.mul_sum]

private theorem carrier_zero_order_sample {I : Type*} [Fintype I]
    (k : I → ℝ) (x Y : ℝ) (φ : ℝ → ℂ) (c : PiLp 1 (fun _ : I => ℂ))
    (h : carrierPrimitive Y x 0 (fun y => φ y - (Real.exp (-y) : ℂ)) +
      ∑ i, carrierPrimitive Y x 0 (fun y => φ y * carrierPhase (k i) y) * c i = 0) :
    φ x * (1 + ∑ i, c i * carrierPhase (k i) x) = (Real.exp (-x) : ℂ) := by
  simp only [carrierPrimitive] at h
  let u : ℂ := (Real.exp x : ℂ)
  let g : ℂ := ∑ i, c i * carrierPhase (k i) x
  have hsum : u * (φ x * g) = ∑ i, u * (φ x * carrierPhase (k i) x) * c i := by
    dsimp only [g]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have heq :
      u * (φ x * (1 + g) - (Real.exp (-x) : ℂ)) =
        u * (φ x - (Real.exp (-x) : ℂ)) + u * (φ x * g) := by ring
  have hz : u * (φ x * (1 + g) - (Real.exp (-x) : ℂ)) = 0 := by
    rw [heq, hsum]
    exact h
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)

/-- A perturbed primitive sample system admits exact cancellation with
controlled absolute correction mass. The same weights give a relative
error bound for the actual finite-frequency correction throughout the window. -/
theorem actual_carrier_corrects_primitive_samples {I S : Type*} [Fintype I] [Fintype S]
    (k : I → ℝ) (x : S → ℝ) (q : S → ℕ) (Y : ℝ) (φ : ℝ → ℂ)
    (C₀ : Matrix S I ℂ) (B : (S → ℂ) →L[ℂ] (PiLp 1 (fun _ : I => ℂ)))
    (M η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsmall : η * M < 1)
    (hB : ‖B‖ ≤ M) (h₀ : (carrierSampleMap C₀).comp B = ContinuousLinearMap.id ℂ (S → ℂ))
    (hentry : ∀ s i, ‖C₀ s i - carrierPrimitive Y (x s) (q s)
      (fun y => φ y * carrierPhase (k i) y)‖ ≤ η)
    (hsample : ∀ s, ‖carrierPrimitive Y (x s) (q s)
      (fun y => φ y - (Real.exp (-y) : ℂ))‖ ≤ δ)
    (hφ : ∀ t ∈ Set.Icc 0 Y, ‖(Real.exp t : ℂ) * φ t - 1‖ ≤ δ) :
    ∃ c : PiLp 1 (fun _ : I => ℂ),
      ‖c‖ ≤ (M / (1 - η * M)) * δ ∧
      (∀ s, carrierPrimitive Y (x s) (q s) (fun y => φ y - (Real.exp (-y) : ℂ)) +
        ∑ i, carrierPrimitive Y (x s) (q s) (fun y => φ y * carrierPhase (k i) y) * c i = 0) ∧
      (∀ s, q s = 0 → φ (x s) * (1 + ∑ i, c i * carrierPhase (k i) (x s)) =
        (Real.exp (-(x s)) : ℂ)) ∧
      ∀ t ∈ Set.Icc 0 Y,
        ‖(Real.exp t : ℂ) * (φ t * (1 + ∑ i, c i * carrierPhase (k i) t)) - 1‖ ≤
          δ + (1 + δ) * ((M / (1 - η * M)) * δ) := by
  let C : Matrix S I ℂ := fun s i =>
    carrierPrimitive Y (x s) (q s) (fun y => φ y * carrierPhase (k i) y)
  let v : S → ℂ := fun s =>
    carrierPrimitive Y (x s) (q s) (fun y => φ y - (Real.exp (-y) : ℂ))
  have hv : ‖v‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 hsample
  have hC : ‖carrierSampleMap C₀ - carrierSampleMap C‖ ≤ η :=
    carrierSampleMap_sub_le C₀ C η hη hentry
  obtain ⟨R, hR, hRnorm⟩ := exact_right_inverse_of_sample_perturbation
    (carrierSampleMap C) (carrierSampleMap C₀) B M η hB hη hsmall h₀ hC
  let c := R (-v)
  have hcnorm : ‖c‖ ≤ (M / (1 - η * M)) * δ := calc
    ‖c‖ ≤ ‖R‖ * ‖-v‖ := R.le_opNorm _
    _ ≤ (M / (1 - η * M)) * δ := by
      rw [norm_neg]
      exact mul_le_mul hRnorm hv (norm_nonneg v) ((norm_nonneg R).trans hRnorm)
  have hcancel : carrierSampleMap C c = -v := by
    change ((carrierSampleMap C).comp R) (-v) = -v
    exact DFunLike.congr_fun hR (-v)
  have hmatches (s : S) : v s + ∑ i, C s i * c i = 0 := by
    have hs := congrFun hcancel s
    rw [Pi.neg_apply, carrierSampleMap_apply] at hs
    rw [hs, add_neg_cancel]
  refine ⟨c, hcnorm, hmatches, ?_, ?_⟩
  · intro s hs
    apply carrier_zero_order_sample k (x s) Y φ c
    simpa only [v, C, hs] using hmatches s
  · intro t ht
    let z : ℂ := (Real.exp t : ℂ) * φ t
    let g : ℂ := ∑ i, c i * carrierPhase (k i) t
    have hz : ‖z - 1‖ ≤ δ := hφ t ht
    have hz_norm : ‖z‖ ≤ 1 + δ := calc
      ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + δ := by simpa only [norm_one, add_comm] using add_le_add_right hz 1
    have hg : ‖g‖ ≤ ‖c‖ := calc
      ‖g‖ ≤ ∑ i, ‖c i * carrierPhase (k i) t‖ := norm_sum_le _ _
      _ = ‖c‖ := by
        simp only [carrierPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          PiLp.norm_eq_of_L1]
    have hsplit : (Real.exp t : ℂ) * (φ t * (1 + g)) - 1 = (z - 1) + z * g := by
      dsimp only [z]
      ring
    change ‖(Real.exp t : ℂ) * (φ t * (1 + g)) - 1‖ ≤ _
    rw [hsplit]
    calc
      ‖(z - 1) + z * g‖ ≤ ‖z - 1‖ + ‖z * g‖ := norm_add_le _ _
      _ ≤ δ + (1 + δ) * ((M / (1 - η * M)) * δ) := by
        rw [norm_mul]
        exact add_le_add hz (mul_le_mul hz_norm (hg.trans hcnorm) (norm_nonneg g)
          (add_nonneg zero_le_one hδ))

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
