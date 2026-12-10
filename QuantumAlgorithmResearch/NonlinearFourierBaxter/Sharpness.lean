import QuantumAlgorithmResearch.NonlinearFourierBaxter.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open scoped BigOperators
open Finset Set

namespace L19

/-- Exact scalar step in S112, from the geometric spectral moments and the forward cosh bound. -/
theorem cosh_sq_artanh {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    Real.cosh (Real.artanh M) ^ 2 = (1 - M ^ 2)⁻¹ := by
  have hp : 0 < 1 - M ^ 2 := by nlinarith
  have hi : M ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hM1⟩
  rw [Real.cosh_artanh hi, div_pow, one_pow, Real.sq_sqrt hp.le, one_div]

/-- Reduce the sharp lower bound to the spectral moment witnesses of S112 §3.
Here `W` is the Wiener norm of `(1 + |r|²)⁻¹`, and `A` is the forward
diagonal Wiener norm. The inequalities relating those quantities to the layer
mass, and the construction of the admissible witnesses, are explicit premises. -/
theorem artanh_isLUB_of_moments {ι : Type*} (admissible : ι → Prop)
    (layer A W : ι → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hLayerNonneg : ∀ i, admissible i → 0 ≤ layer i)
    (hUpper : ∀ i, admissible i → layer i ≤ Real.artanh M)
    (hA0 : ∀ i, admissible i → 0 ≤ A i)
    (hForward : ∀ i, admissible i → A i ≤ Real.cosh (layer i))
    (hProduct : ∀ i, admissible i → W i ≤ A i ^ 2)
    (hMoments : ∀ (K : ℕ) (ε : ℝ), 0 < ε →
      ∃ i, admissible i ∧ (∑ k ∈ range (K + 1), (M ^ 2) ^ k) ≤ W i + ε) :
    IsLUB {x : ℝ | ∃ i, admissible i ∧ layer i = x} (Real.artanh M) := by
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    exact hUpper i hi
  · intro B hB
    have hle (i : ι) (hi : admissible i) : layer i ≤ B := hB ⟨i, hi, rfl⟩
    obtain ⟨i, hi, _⟩ := hMoments 0 1 (by norm_num)
    have hB0 := (hLayerNonneg i hi).trans (hle i hi)
    have hW (j : ι) (hj : admissible j) : W j ≤ Real.cosh B ^ 2 := by
      refine (hProduct j hj).trans (pow_le_pow_left₀ (hA0 j hj) ?_ 2)
      exact (hForward j hj).trans
        (Real.cosh_strictMonoOn.monotoneOn (hLayerNonneg j hj) hB0 (hle j hj))
    have hsum (K : ℕ) : (∑ k ∈ range (K + 1), (M ^ 2) ^ k) ≤ Real.cosh B ^ 2 := by
      by_contra! h
      let ε := ((∑ k ∈ range (K + 1), (M ^ 2) ^ k) - Real.cosh B ^ 2) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨j, hj, hlow⟩ := hMoments K ε hε
      have h₁ := hW j hj
      dsimp [ε] at hlow
      linarith
    have geom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ M ^ 2) (by nlinarith : M ^ 2 < 1)
    have hlim : (1 - M ^ 2)⁻¹ ≤ Real.cosh B ^ 2 := by
      apply le_of_tendsto geom.tendsto_sum_nat
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      exact hsum j
    by_contra! hlt
    have hc := Real.cosh_strictMonoOn hB0 (Real.artanh_nonneg hM0) hlt
    have hsq := pow_lt_pow_left₀ hc (Real.cosh_pos B).le (by decide : 2 ≠ 0)
    rw [cosh_sq_artanh hM0 hM1] at hsq
    linarith

/-- Sharp subcritical radii imply the divergence at every radius at least one.
Only the nested family of smaller balls is used. -/
theorem unbounded_at_one_of_subcritical_lub {ι : Type*} (admissible : ι → Prop) (radius layer : ι → ℝ)
    (hSharp : ∀ m, 0 ≤ m → m < 1 →
      IsLUB {x : ℝ | ∃ i, admissible i ∧ radius i ≤ m ∧ layer i = x} (Real.artanh m))
    {M : ℝ} (hM : 1 ≤ M) :
    ¬ BddAbove {x : ℝ | ∃ i, admissible i ∧ radius i ≤ M ∧ layer i = x} := by
  rintro ⟨B, hB⟩
  let c := max B 0 + 1
  let m := Real.tanh c
  have hm0 : 0 ≤ m := by
    change 0 ≤ Real.tanh c
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by dsimp [c]; positivity)) (Real.cosh_pos c).le
  have hm1 : m < 1 := Real.tanh_lt_one _
  have hsmall : B ∈ upperBounds {x : ℝ | ∃ i, admissible i ∧ radius i ≤ m ∧ layer i = x} := by
    rintro x ⟨i, hi, hri, hxi⟩
    exact hB ⟨i, hi, hri.trans (hm1.le.trans hM), hxi⟩
  have hc := (hSharp m hm0 hm1).2 hsmall
  change Real.artanh (Real.tanh c) ≤ B at hc
  rw [Real.artanh_tanh] at hc
  have hmax : B ≤ max B 0 := le_max_left _ _
  dsimp [c] at hc
  linarith

/-- A family satisfying the stated spectral witness interface has the threshold
`M = 1` and the exact subcritical growth. The predicate can encode a fixed
pointwise margin, provided the moment witnesses satisfy that same predicate. -/
theorem threshold_and_growth_of_moments {ι : Type*} (admissible : ι → Prop)
    (radius layer A W : ι → ℝ)
    (hLayerNonneg : ∀ i, admissible i → 0 ≤ layer i)
    (hUpper : ∀ M, 0 ≤ M → M < 1 → ∀ i, admissible i → radius i ≤ M →
      layer i ≤ Real.artanh M)
    (hA0 : ∀ i, admissible i → 0 ≤ A i)
    (hForward : ∀ i, admissible i → A i ≤ Real.cosh (layer i))
    (hProduct : ∀ i, admissible i → W i ≤ A i ^ 2)
    (hMoments : ∀ M, 0 ≤ M → M < 1 → ∀ (K : ℕ) (ε : ℝ), 0 < ε →
      ∃ i, admissible i ∧ radius i ≤ M ∧
        (∑ k ∈ range (K + 1), (M ^ 2) ^ k) ≤ W i + ε)
    (M : ℝ) (hM : 0 ≤ M) :
    (BddAbove {x : ℝ | ∃ i, admissible i ∧ radius i ≤ M ∧ layer i = x} ↔ M < 1) ∧
      (M < 1 → IsLUB {x : ℝ | ∃ i, admissible i ∧ radius i ≤ M ∧ layer i = x}
        (Real.artanh M)) := by
  have hSharp (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1) :
      IsLUB {x : ℝ | ∃ i, admissible i ∧ radius i ≤ m ∧ layer i = x} (Real.artanh m) := by
    simpa only [and_assoc] using artanh_isLUB_of_moments
      (fun i => admissible i ∧ radius i ≤ m) layer A W hm0 hm1
      (fun i hi => hLayerNonneg i hi.1) (fun i hi => hUpper m hm0 hm1 i hi.1 hi.2)
      (fun i hi => hA0 i hi.1) (fun i hi => hForward i hi.1) (fun i hi => hProduct i hi.1)
      (fun K ε hε => by
        obtain ⟨i, hi, hri, hWi⟩ := hMoments m hm0 hm1 K ε hε
        exact ⟨i, ⟨hi, hri⟩, hWi⟩)
  refine ⟨⟨?_, fun h => ⟨Real.artanh M, (hSharp M hM h).1⟩⟩, hSharp M hM⟩
  intro hB
  by_contra! hbig
  exact (unbounded_at_one_of_subcritical_lub admissible radius layer hSharp hbig) hB

end L19
