import QuantumAlgorithmResearch.CouplingWarmStart.FiniteRandomness
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! The actual bounded selector drives the original local mixed-source updates. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Actual fair-bit selector mass multiplies each local source call. -/
noncomputable def hcSelectedMap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (L : ℕ) (η : Matrix (Fin 2) (Fin 2) ℂ) : MatrixMap (Reg n) (Reg n) ℂ :=
  ∑ i : Fin n, (hcSelectorProbability n hn L i : ℂ) • hcMixedEnvironmentStep G i η

private theorem selector_complex_nonneg {n : ℕ} (hn : 0 < n) (L : ℕ) (i : Fin n) :
    (0 : ℂ) ≤ (hcSelectorProbability n hn L i : ℂ) :=
  RCLike.ofReal_nonneg.mpr (hcSelectorProbability_nonneg n hn L i)

/-- Complete positivity and normalization follow from the actual selector and
actual environment, without a stochasticity certificate for its law. -/
noncomputable def hcSelectedChannel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (L : ℕ) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η.PosSemidef) (htη : Matrix.trace η=1) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcSelectedMap G hn L η
  cp := MatrixMap.IsCompletelyPositive.finset_sum
    (fun i => (hcMixedEnvironmentStep_cp G i η hη).smul (selector_complex_nonneg hn L i))
  TP := by
    intro X
    simp only [hcSelectedMap, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.trace_sum, Matrix.trace_smul]
    simp_rw [hcMixedEnvironmentStep_tp G _ η htη X]
    simp only [smul_eq_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hcSelectorProbability_sum, Complex.ofReal_one, one_mul]

/-- This equality is derived from the fair-bit program, including its timeout.
It is not the definition of the executed selector. -/
theorem hcSelectedMap_mixture {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (L : ℕ) (η : Matrix (Fin 2) (Fin 2) ℂ) :
    hcSelectedMap G hn L η =
      ((1-hcSelectorReject n^L : ℝ) : ℂ) • hcMixedAverageMap G η +
        ((hcSelectorReject n^L : ℝ) : ℂ) • hcMixedEnvironmentStep G ⟨0,hn⟩ η := by
  have hc (i : Fin n) : (hcSelectorProbability n hn L i : ℂ) =
      ((1-hcSelectorReject n^L : ℝ) : ℂ)*(1/(n : ℂ)) +
        ((hcSelectorReject n^L : ℝ) : ℂ)*(if i=⟨0,hn⟩ then 1 else 0) := by
    by_cases hi : i=⟨0,hn⟩
    · subst i
      simp only [hcSelectorProbability_formula, ↓reduceIte, mul_one,
        Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    · have hi0 : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
      simp only [hcSelectorProbability_formula, hi0, hi, ↓reduceIte, mul_zero,
        add_zero, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
  simp only [hcSelectedMap]
  simp_rw [hc, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have he : ∀ i : Fin n,
      (if i=⟨0,hn⟩ then (1 : ℂ) else 0) • hcMixedEnvironmentStep G i η =
        if i=⟨0,hn⟩ then hcMixedEnvironmentStep G i η else 0 := by
    intro i
    by_cases hi : i=⟨0,hn⟩ <;> simp [hi]
  simp_rw [he]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcMixedAverageMap]

private theorem density_halfTrace_le_one {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : Matrix.trace A=1) (htB : Matrix.trace B=1) : Matrix.traceNorm (A-B)/2 ≤ 1 := by
  have hAN : Matrix.traceNorm A=1 := by
    have he := hA.traceNorm_eq_trace
    rw [htA] at he
    simpa using congrArg Complex.re he
  have hBN : Matrix.traceNorm B=1 := by
    have he := hB.traceNorm_eq_trace
    rw [htB] at he
    simpa using congrArg Complex.re he
  have h := Matrix.traceNorm_add_le A (-B)
  rw [← sub_eq_add_neg, Matrix.traceNorm_neg, hAN, hBN] at h
  linarith

/-- Finite uniform selection is paid at its actual trial count, for arbitrary
physical input densities and without restricting to the legal sector. -/
theorem hcSelectedMap_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (L : ℕ) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η.PosSemidef) (htη : Matrix.trace η=1)
    (X : Matrix (Reg n) (Reg n) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm (hcSelectedMap G hn L η X-hcMixedAverageMap G η X)/2 ≤
      1/(2^L : ℝ) := by
  have hq := hcSelectorReject_bounds n hn
  have hf : 0 ≤ hcSelectorReject n^L := pow_nonneg hq.1 _
  have hd := density_halfTrace_le_one
    (hcMixedEnvironmentStep G ⟨0,hn⟩ η X) (hcMixedAverageMap G η X)
    (MatrixMap.IsCompletelyPositive.IsPositive (hcMixedEnvironmentStep_cp G _ η hη) hX)
    ((hcMixedAverageChannel G η hη htη hn).pos hX)
    (by rw [hcMixedEnvironmentStep_tp G _ η htη X, htX])
    (((hcMixedAverageChannel G η hη htη hn).TP X).trans htX)
  have he : hcSelectedMap G hn L η X-hcMixedAverageMap G η X =
      ((hcSelectorReject n^L : ℝ) : ℂ) •
        (hcMixedEnvironmentStep G ⟨0,hn⟩ η X-hcMixedAverageMap G η X) := by
    rw [hcSelectedMap_mixture]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [he, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
  have hp : hcSelectorReject n^L ≤ (1/2 : ℝ)^L := pow_le_pow_left₀ hq.1 hq.2 _
  rw [_root_.one_div_pow] at hp
  nlinarith

/-- The same-source one-call error combines the actual selector with the
actual integer factory, including both kinds of total failure. -/
theorem hcSelectedFactory_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (u v h : ℕ) (hu : 0 < u) (hv : 0 < v) (hh : 3 ≤ h)
    (X : Matrix (Reg n) (Reg n) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      ((hcSelectedChannel G hn h (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h))
        (factoryEnvironment_pos ..) (factoryEnvironment_trace ..)).map X -
      (hcPhysicalChannel G ((u : ℝ)/v)
        (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn).map X)/2 ≤ 3/(2^h : ℝ) := by
  have hs := hcSelectedMap_error G hn h
    (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h))
    (factoryEnvironment_pos h _ _) (factoryEnvironment_trace h _ _) X hX htX
  have hf := hcRationalFactoryRun_fugacity_error G hn u v h hu hv hh 1 X hX htX
  simp only [hcFullRun_succ_apply, hcFullRun_zero_apply, Nat.cast_one, one_mul] at hf
  have ht := Matrix.traceNorm_add_le
    (hcSelectedMap G hn h (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)) X-
      hcMixedAverageMap G (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)) X)
    (hcMixedAverageMap G (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)) X-
      (hcPhysicalChannel G ((u : ℝ)/v)
        (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn).map X)
  rw [sub_add_sub_cancel] at ht
  change Matrix.traceNorm
    (hcMixedAverageMap G (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)) X-_) / 2 ≤ _ at hf
  change Matrix.traceNorm (hcSelectedMap G hn h
    (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)) X-_) / 2 ≤ _
  calc
    _ ≤ 1/(2^h : ℝ)+2/(2^h : ℝ) := by linarith only [hs, hf, ht]
    _ = _ := by ring

end QuantumAlgorithmResearch.CouplingWarmStart
