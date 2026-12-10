module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RecordAccuracy
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.EndpointHybrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Hard budgets for the dyadic source promise
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

@[expose] public section

/-- Accuracy on the admissible observations of the rotation family, for both source balls.
The executed amplitudes are shared between all valid explanations of an observation. -/
def DyadicRotationAccuracy {m : ℕ} {Y E : Type} [Fintype E]
    (head tail : Fin m) (ρ Cfine Crough : ℝ)
    (state : ℝ → EuclideanSpace ℂ (Y × (E × Fin m))) : Prop :=
  (∀ θ x, AdmissibleDyadic 1 (ρ ^ 3) x (rotationObservation head tail θ) →
    AccurateRecords (state θ) (solutionTarget x) (Cfine * ρ ^ 2)) ∧
  (∀ θ x, AdmissibleDyadic (1 / 4) (ρ ^ 3) x (rotationObservation head tail θ) →
    AccurateRecords (state θ) (solutionTarget x) (Crough * ρ))

/-- The same hard family witnesses the inverse-noise lower bound and the two-endpoint
inverse-two-thirds bound for purified finite protocols with the dyadic source accuracy contract.
The hard mode can depend on the noise and spectral length, independently of the protocol. -/
theorem dyadic_purified_query_lower (Cfine Crough : ℝ)
    (hCf : 0 ≤ Cfine) (hCr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
        ∀ {Y E : Type} [Fintype Y] [Fintype E] [DecidableEq Y] [Nonempty (Y × (E × Fin m))]
          (ψ : EuclideanSpace ℂ (Y × (E × Fin m)))
          (slots : List (QuerySlot (EuclideanSpace ℂ (Y × (E × Fin m))))), ‖ψ‖ ≤ 1 →
          DyadicRotationAccuracy ⟨0, hm⟩ tail ρ Cfine Crough (fun θ => purifiedState ψ θ slots) →
          1 / (192 * (R + 1)) < (slots.length : ℝ) * ρ ^ 3 ∧
          1 / (128 * R) ≤ (slots.length : ℝ) * ρ ^ 2 := by
  classical
  let M := 8 * (2 * Crough + 1)
  let R := M ^ 3 / 4
  have hM : 4 ≤ M := by dsimp [M]; linarith
  have hM₀ : 0 < M := by linarith
  have hR : 1 ≤ R := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hM 3
    dsimp [R]
    linarith
  let D := 24 * Real.exp 1 * (R + 1)
  have hD : 1 < D := by
    have h := Real.one_le_exp (by norm_num : 0 ≤ (1 : ℝ))
    dsimp [D]
    nlinarith
  obtain ⟨r, hr, hDegree⟩ := exists_extrapolation_degree D (2 * Cfine) 2 hD
    (by positivity) (by norm_num)
  let ρ₀ := min r (min (1 / (4 * M)) (1 / (4 * (Cfine + 1))))
  have hρ₀ : 0 < ρ₀ := lt_min hr (lt_min (by positivity) (by positivity))
  refine ⟨R, hR, ρ₀, hρ₀, ?_⟩
  intro ρ hρ hSmall m hm hLast
  have hSmallM : ρ ≤ 1 / (4 * M) := hSmall.trans (min_le_right _ _) |>.trans (min_le_left _ _)
  have hSmallCf : ρ ≤ 1 / (4 * (Cfine + 1)) :=
    hSmall.trans (min_le_right _ _) |>.trans (min_le_right _ _)
  have hρ₁ : ρ ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hSmallM
    nlinarith only [hh, mul_nonneg hρ.le (show 0 ≤ M - 4 by linarith)]
  obtain ⟨n, hn, hGap⟩ := hDegree ρ hρ (hSmall.trans (min_le_left _ _))
  have hScale : M * ρ ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hSmallM
    linarith
  have hTwo : 2 * (M ^ 2 * ρ ^ 2) ≤ 1 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ M * ρ by positivity) hScale 2
    rw [mul_pow] at hh
    linarith
  have hSmallest : (1 / 2 : ℝ) ^ (m - 1) ≤ M ^ 2 * ρ ^ 2 := by
    have hms := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show 1 ≤ M by linarith) 2
    exact hLast.trans (by simpa using mul_le_mul_of_nonneg_right hms (sq_nonneg ρ))
  obtain ⟨tail, hTail, hs₁, hs₂⟩ := exists_dyadic_mode hm (by positivity) hTwo hSmallest
  refine ⟨tail, hTail, ?_⟩
  intro Y E _ _ _ _ ψ slots hψ hAccuracy
  let head : Fin m := ⟨0, hm⟩
  have hne : head ≠ tail := fun h => (Nat.ne_of_gt hTail) (congrArg Fin.val h).symm
  let h := 4 * ρ ^ 3
  let θ := h * R
  let u := Real.cos θ / 4
  let v := Real.sin θ / (4 * dyadicSingular tail)
  let φ (t : ℝ) := purifiedState ψ t slots
  let σ := Equiv.prodCongr (Equiv.refl E) (Equiv.swap head tail)
  let w := recordFunction (Equiv.refl (E × Fin m)) φ
  let f := recordFunction σ φ
  have hθ : θ = (M * ρ) ^ 3 := by dsimp [θ, h, R]; ring
  have hh : 0 < h := by positivity
  have ⟨hu₁, _hu₂, hv₀, _hvB, hv, hSignal⟩ :
      1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 1 / 4 ∧
        v ≤ Real.sqrt (dyadicSingular tail) / 2 ∧ M * ρ / 8 ≤ 2 * u * v / (u ^ 2 + v ^ 2) := by
    dsimp [u, v]
    rw [hθ]
    exact rough_endpoint_gap M ρ (dyadicSingular tail) hM hρ hSmallM hs₁
      (by linarith only [hs₂])
  have hFine (t : ℝ) (ha : -h ≤ t) (hb : t ≤ h) :
      ∃ good : Finset Y, (2 / 3 ≤ ∑ y ∈ good, w y t) ∧
        ∀ y ∈ good, |f y t| ≤ (2 * Cfine) * ρ ^ 2 * w y t := by
    have hs := smooth_rotation_admissible hne rfl 1 (ρ ^ 3) t (abs_le.mpr ⟨ha, hb⟩)
    obtain ⟨good, hg, he⟩ := accurateRecords_score (Equiv.swap head tail) φ t (Cfine * ρ ^ 2)
      (solutionTarget (twoMode head tail (1 / 4) 0)) (hAccuracy.1 _ _ hs)
    refine ⟨good, hg, fun y hy => ?_⟩
    have hu := he y hy
    rw [twoMode_solution_target hne, twoMode_swap_score hne] at hu
    simpa [f, w, σ, mul_assoc] using hu
  have hRough : ∃ good : Finset Y, (2 / 3 ≤ ∑ y ∈ good, w y θ) ∧
      ∀ y ∈ good, ρ * w y θ ≤ f y θ := by
    have hr := rough_rotation_admissible hne rfl θ (ρ ^ 3) (by positivity)
      (by dsimp [u] at hu₁; linarith) hv₀ hv
    obtain ⟨good, hg, he⟩ := accurateRecords_score (Equiv.swap head tail) φ θ (Crough * ρ)
      (solutionTarget (twoMode head tail u v)) (hAccuracy.2 _ _ hr)
    refine ⟨good, hg, fun y hy => ?_⟩
    have hA := he y hy
    rw [twoMode_solution_target hne, twoMode_swap_score hne] at hA
    change |f y θ - w y θ * (2 * u * v / (u ^ 2 + v ^ 2))| ≤ 2 * (Crough * ρ) * w y θ at hA
    have hm := (purified_mass_normalized ψ hψ slots θ).1 y
    change 0 ≤ w y θ at hm
    have hb := mul_le_mul_of_nonneg_left hSignal hm
    dsimp [M] at hb
    linarith only [(abs_le.mp hA).1, hb]
  have hMain := purified_hard_budget_from_accuracy σ R R h ((2 * Cfine) * ρ ^ 2) ρ
    hR hR le_rfl hh (by positivity) hρ.le n hn hGap ψ slots hψ hRough hFine
  constructor
  · have hw := (div_lt_iff₀ (by positivity : 0 < 48 * h * (R + 1))).mp hMain
    rw [div_lt_iff₀ (by positivity : 0 < 192 * (R + 1))]
    dsimp [h] at hw
    linarith only [hw]
  · obtain ⟨fine, hf, hef⟩ := hFine 0 (by linarith) hh.le
    obtain ⟨rough, hr, her⟩ := hRough
    have hCfρ : (2 * Cfine) * ρ ^ 2 ≤ ρ / 2 := by
      have hc := (le_div_iff₀ (by positivity : 0 < 4 * (Cfine + 1))).mp hSmallCf
      nlinarith only [mul_le_mul_of_nonneg_right hc hρ.le, sq_nonneg ρ]
    have hp := purified_endpoint_hybrid σ ψ hψ slots
      (show 0 ≤ θ by positivity) (by positivity : 0 ≤ (2 * Cfine) * ρ ^ 2)
      hCfρ hρ₁ fine rough hf hr hef her
    change ρ / 32 ≤ (slots.length : ℝ) * (θ - 0) at hp
    rw [div_le_iff₀ (by positivity : 0 < 128 * R)]
    apply (mul_le_mul_iff_right₀ hρ).mp
    dsimp [θ, h] at hp
    linarith only [hp]

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
