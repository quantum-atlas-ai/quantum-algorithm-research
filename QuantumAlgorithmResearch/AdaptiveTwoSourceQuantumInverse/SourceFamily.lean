module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.MatrixRotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The admissible dyadic source family
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

@[expose] public section

/-- The positive singular values allowed by the question, in their diagonal basis. -/
noncomputable def dyadicSingular {m : ℕ} (i : Fin m) : ℝ := (1 / 2 : ℝ) ^ i.val

/-- The diagonal inverse problem has the specified singular values on every mode. -/
noncomputable def dyadicForward {m : ℕ}
    (x : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => (dyadicSingular i : ℂ) * x i

/-- The power of the positive Gram operator in its diagonal basis is the power of the
squared singular values, acting coordinatewise. -/
noncomputable def dyadicSourcePower {m : ℕ} (ν : ℝ)
    (w : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => (((dyadicSingular i ^ 2 : ℝ) ^ ν : ℝ) : ℂ) * w i

/-- The norm and observation clauses of the original source ball in the diagonal basis. -/
def AdmissibleDyadic {m : ℕ} (ν δ : ℝ) (x b : EuclideanSpace ℂ (Fin m)) : Prop :=
  (∃ w : EuclideanSpace ℂ (Fin m), ‖w‖ ≤ 1 ∧ x = dyadicSourcePower ν w) ∧
    1 / 10 ≤ ‖x‖ ∧ ‖b - dyadicForward x‖ ≤ δ

/-- A real head and tail amplitude supported on two distinct coordinates. -/
noncomputable def twoMode {m : ℕ} (head tail : Fin m) (u v : ℝ) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => if i = head then (u : ℂ) else if i = tail then (v : ℂ) else 0

/-- Two distinct coordinates contribute the two squares to the Euclidean norm. -/
theorem twoMode_norm_sq {m : ℕ} {head tail : Fin m} (hne : head ≠ tail) (u v : ℝ) :
    ‖twoMode head tail u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hh (i : Fin m) : ‖twoMode head tail u v i‖ ^ 2 =
      (if i = head then u ^ 2 else 0) + (if i = tail then v ^ 2 else 0) := by
    by_cases h : i = head
    · subst i
      simp [twoMode, hne, Complex.norm_real, sq_abs]
    by_cases h' : i = tail
    · subst i
      simp [twoMode, hne.symm, Complex.norm_real, sq_abs]
    · simp [twoMode, h, h']
  simp_rw [hh]
  rw [sum_add_distrib]
  simp

/-- Subtraction preserves the two-mode support and subtracts the displayed amplitudes. -/
theorem twoMode_sub {m : ℕ} (head tail : Fin m) (u v x y : ℝ) :
    twoMode head tail u v - twoMode head tail x y = twoMode head tail (u - x) (v - y) := by
  ext i
  simp only [PiLp.sub_apply, twoMode, WithLp.ofLp_toLp]
  split_ifs <;> push_cast <;> simp

/-- The diagonal forward operator multiplies each of the two amplitudes by its own mode. -/
theorem dyadicForward_twoMode {m : ℕ} (head tail : Fin m) (u v : ℝ) :
    dyadicForward (twoMode head tail u v) =
      twoMode head tail (dyadicSingular head * u) (dyadicSingular tail * v) := by
  ext i
  by_cases hh : i = head
  · subst i
    simp [dyadicForward, twoMode, Complex.ofReal_mul]
  by_cases ht : i = tail
  · subst i
    simp [dyadicForward, twoMode, hh, Complex.ofReal_mul]
  · simp [dyadicForward, twoMode, hh, ht]

/-- Gram powers act on the same coordinates as the source vector. -/
theorem dyadicSourcePower_twoMode {m : ℕ} (ν : ℝ) (head tail : Fin m) (u v : ℝ) :
    dyadicSourcePower ν (twoMode head tail u v) =
      twoMode head tail ((dyadicSingular head ^ 2 : ℝ) ^ ν * u)
        ((dyadicSingular tail ^ 2 : ℝ) ^ ν * v) := by
  ext i
  by_cases hh : i = head
  · subst i
    simp [dyadicSourcePower, twoMode, Complex.ofReal_mul]
  by_cases ht : i = tail
  · subst i
    simp [dyadicSourcePower, twoMode, hh, Complex.ofReal_mul]
  · simp [dyadicSourcePower, twoMode, hh, ht]

/-- If the spectrum reaches the critical scale, it contains a non-head mode at a chosen
constant multiple of that scale. -/
theorem exists_dyadic_mode {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) (ha₂ : 2 * a ≤ 1)
    (hLast : (1 / 2 : ℝ) ^ (m - 1) ≤ a) :
    ∃ j : Fin m, 0 < j.val ∧ a ≤ dyadicSingular j ∧ dyadicSingular j < 2 * a := by
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < 2 * a :=
    ⟨m - 1, hLast.trans_lt (by linarith)⟩
  let n := Nat.find hex
  have hn : (1 / 2 : ℝ) ^ n < 2 * a := Nat.find_spec hex
  have hNm : n ≤ m - 1 := Nat.find_min' hex (hLast.trans_lt (by linarith))
  have hn₀ : 0 < n := by
    by_contra! hz
    have hz' : n = 0 := by omega
    rw [hz', pow_zero] at hn
    linarith
  have hpred : n - 1 + 1 = n := by omega
  have hPr : 2 * a ≤ (1 / 2 : ℝ) ^ (n - 1) :=
    le_of_not_gt (Nat.find_min hex (by omega))
  have hp : (1 / 2 : ℝ) ^ (n - 1) * (1 / 2) = (1 / 2 : ℝ) ^ n := by
    rw [← pow_succ, hpred]
  exact ⟨⟨n, by omega⟩, hn₀, show a ≤ (1 / 2 : ℝ) ^ n by linarith, hn⟩

/-- The oracle prepares the observed vector at the fixed input norm B = 1/4. -/
noncomputable def rotationObservation {m : ℕ} (head tail : Fin m) (θ : ℝ) :
    EuclideanSpace ℂ (Fin m) :=
  twoMode head tail (Real.cos θ / 4) (Real.sin θ / 4)

/-- The observation has constant norm along the entire rotation. -/
theorem rotationObservation_norm {m : ℕ} {head tail : Fin m} (hne : head ≠ tail) (θ : ℝ) :
    ‖rotationObservation head tail θ‖ = 1 / 4 := by
  have hh := twoMode_norm_sq hne (Real.cos θ / 4) (Real.sin θ / 4)
  unfold rotationObservation
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 / 4 : ℝ))).mp
  nlinarith only [hh, Real.sin_sq_add_cos_sq θ]

/-- The smooth source has only the head component, and the entire small angle interval
is consistent with deterministic noise. -/
theorem smooth_rotation_admissible {m : ℕ} {head tail : Fin m} (hne : head ≠ tail)
    (hhead : head.val = 0) (ν δ θ : ℝ) (hθ : |θ| ≤ 4 * δ) :
    AdmissibleDyadic ν δ (twoMode head tail (1 / 4) 0)
      (rotationObservation head tail θ) := by
  have hh : dyadicSingular head = 1 := by simp [dyadicSingular, hhead]
  refine ⟨⟨twoMode head tail (1 / 4) 0, ?_, ?_⟩, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [twoMode_norm_sq hne]
    norm_num
  · rw [dyadicSourcePower_twoMode, hh]
    simp
  · apply (sq_le_sq₀ (by norm_num : 0 ≤ (1 / 10 : ℝ)) (norm_nonneg _)).mp
    rw [twoMode_norm_sq hne]
    norm_num
  · have hd : 0 ≤ δ := by linarith only [hθ, abs_nonneg θ]
    apply (sq_le_sq₀ (norm_nonneg _) hd).mp
    rw [rotationObservation, dyadicForward_twoMode, hh, one_mul, mul_zero, twoMode_sub,
      twoMode_norm_sq hne, sub_zero]
    have hs : |Real.sin (θ / 2)| ≤ 2 * δ := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * δ)).mpr hs
    rw [sq_abs] at h₂
    have hc := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    nlinarith only [h₂, hc, Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]

/-- The rough source at the endpoint has a legal quarter-power source witness and zero noise. -/
theorem rough_rotation_admissible {m : ℕ} {head tail : Fin m} (hne : head ≠ tail)
    (hhead : head.val = 0) (θ δ : ℝ) (hδ : 0 ≤ δ) (hcos : 1 / 2 ≤ Real.cos θ)
    (ha : 0 ≤ Real.sin θ / (4 * dyadicSingular tail))
    (hUpper : Real.sin θ / (4 * dyadicSingular tail) ≤ Real.sqrt (dyadicSingular tail) / 2) :
    AdmissibleDyadic (1 / 4) δ
      (twoMode head tail (Real.cos θ / 4) (Real.sin θ / (4 * dyadicSingular tail)))
      (rotationObservation head tail θ) := by
  let s := dyadicSingular tail
  let u := Real.cos θ / 4
  let v := Real.sin θ / (4 * s)
  have hs : 0 < s := by unfold s dyadicSingular; positivity
  have hh : dyadicSingular head = 1 := by simp [dyadicSingular, hhead]
  have hu : 1 / 8 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 1 / 4 := by dsimp [u]; linarith [Real.cos_le_one θ]
  have hv : v / Real.sqrt s ≤ 1 / 2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hs)).2
    linarith only [hUpper]
  have hpow : (s ^ 2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  change AdmissibleDyadic (1 / 4) δ (twoMode head tail u v) _
  refine ⟨⟨twoMode head tail u (v / Real.sqrt s), ?_, ?_⟩, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [twoMode_norm_sq hne]
    have h₁ := pow_le_pow_left₀ (show 0 ≤ u by linarith) hu' 2
    have h₂ := pow_le_pow_left₀ (show 0 ≤ v / Real.sqrt s from
      div_nonneg ha (Real.sqrt_nonneg _)) hv 2
    nlinarith only [h₁, h₂]
  · rw [dyadicSourcePower_twoMode, hh]
    change twoMode head tail u v = twoMode head tail (((1 : ℝ) ^ 2) ^ (1 / 4 : ℝ) * u)
      ((s ^ 2 : ℝ) ^ (1 / 4 : ℝ) * (v / Real.sqrt s))
    rw [hpow, one_pow, Real.one_rpow, one_mul, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.2 hs)]
  · apply (sq_le_sq₀ (by norm_num : 0 ≤ (1 / 10 : ℝ)) (norm_nonneg _)).mp
    rw [twoMode_norm_sq hne]
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 8 : ℝ)) hu 2
    nlinarith only [h, sq_nonneg v]
  · rw [dyadicForward_twoMode, hh, one_mul, rotationObservation]
    change ‖twoMode head tail u (Real.sin θ / 4) - twoMode head tail u (s * v)‖ ≤ _
    have hv' : s * v = Real.sin θ / 4 := by dsimp [v]; field_simp
    rw [hv', sub_self, norm_zero]
    exact hδ

/-- The endpoint phase is a fixed multiple of the fine interval width. The dyadic tail keeps
its solution in the rough source ball while producing the prescribed coherence gap. -/
theorem rough_endpoint_gap (M ρ s : ℝ) (hM : 4 ≤ M) (hρ : 0 < ρ)
    (hSmall : ρ ≤ 1 / (4 * M)) (hs₁ : M ^ 2 * ρ ^ 2 ≤ s) (hs₂ : s ≤ 2 * M ^ 2 * ρ ^ 2) :
    let θ := (M * ρ) ^ 3
    let u := Real.cos θ / 4
    let v := Real.sin θ / (4 * s)
    1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 1 / 4 ∧ v ≤ Real.sqrt s / 2 ∧
      M * ρ / 8 ≤ 2 * u * v / (u ^ 2 + v ^ 2) := by
  let x := M * ρ
  have hM₀ : 0 < M := by linarith
  have hx : 0 < x := mul_pos hM₀ hρ
  have hx₁ : x ≤ 1 / 4 := by
    apply (mul_le_mul_iff_left₀ (show 0 < (4 : ℝ) by norm_num)).mp
    have h := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hSmall
    dsimp [x]
    linarith
  have hs : 0 < s := (by positivity : 0 < M ^ 2 * ρ ^ 2).trans_le hs₁
  have hss₁ : x ^ 2 ≤ s := by simpa only [x, mul_pow] using hs₁
  have hss₂ : s ≤ 2 * x ^ 2 := by simpa only [x, mul_pow, mul_assoc] using hs₂
  let θ := x ^ 3
  let u := Real.cos θ / 4
  let v := Real.sin θ / (4 * s)
  have hθ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ 1 := by
    have hh := pow_le_pow_left₀ hx.le hx₁ 3
    exact hh.trans (by norm_num)
  have hθsq : θ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hθ hθ₁ 2
  have hu₁ : 1 / 8 ≤ u := by
    dsimp [u]
    nlinarith only [hθsq, Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hu₂ : u ≤ 1 / 4 := by dsimp [u]; linarith [Real.cos_le_one θ]
  have hSin : θ / 2 ≤ Real.sin θ := by
    have hp : θ ^ 3 ≤ θ := by
      have hh := mul_le_mul_of_nonneg_right hθsq hθ
      nlinarith only [hh]
    linarith only [hp, hθ, Real.sin_ge_sub_cube hθ]
  have hv₁ : x / 16 ≤ v := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * s)).2
    have hh := mul_le_mul_of_nonneg_left hss₂ hx.le
    dsimp [θ] at hSin
    nlinarith only [hh, hSin]
  have hv₂ : v ≤ x / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * s)).2
    have hh := mul_le_mul_of_nonneg_left hss₁ hx.le
    have hSinUpper := Real.sin_le hθ
    dsimp [θ] at hSinUpper
    nlinarith only [hh, hSinUpper]
  have hv₀ : 0 ≤ v := (by positivity : 0 ≤ x / 16).trans hv₁
  have hvB : v ≤ 1 / 4 := by linarith
  have hSqrt : x ≤ Real.sqrt s := (Real.le_sqrt hx.le hs.le).2 hss₁
  refine ⟨hu₁, hu₂, hv₀, hvB, by linarith only [hv₂, hSqrt, hx.le], ?_⟩
  have h := endpointWitness (1 / 4) u v (by norm_num) (by norm_num; exact hu₁)
    hu₂ hv₀ hvB
  exact (show x / 8 ≤ v / (2 * (1 / 4)) by norm_num; linarith only [hv₁]).trans h

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
