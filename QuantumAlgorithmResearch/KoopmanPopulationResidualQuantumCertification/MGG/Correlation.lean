module

/-

Adapted from `AKS/MGG/Spectral.lean` in girving/aks at
`c7fb62ed80a4a610f87f34db0082cadbd7c00c9f` under Apache-2.0.
The port uses the pinned Mathlib, a local namespace and the forward-correlation interface.
See the accompanying LICENSE.
-/

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MGG.YoungAssembly
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MGGFourier

set_option autoImplicit false

open Finset Real
open scoped BigOperators

noncomputable section

/-- Correlation with the two horizontal forward shears. -/
def corrHorizontal (n : ℕ) (hn : 0 < n) (g : Fin n → Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    g x y * (g ⟨(x.val + 2 * y.val) % n, Nat.mod_lt _ hn⟩ y +
      g ⟨(x.val + 2 * y.val + 1) % n, Nat.mod_lt _ hn⟩ y)

/-- Correlation with the two vertical forward shears. -/
def corrVertical (n : ℕ) (hn : 0 < n) (g : Fin n → Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    g x y * (g x ⟨(2 * x.val + y.val) % n, Nat.mod_lt _ hn⟩ +
      g x ⟨(2 * x.val + y.val + 1) % n, Nat.mod_lt _ hn⟩)

/-- The absolute spatial correlation is controlled by the Fourier-space weighted sum. -/
private theorem correlationFourier (n : ℕ) (hn : 3 ≤ n) (g : Fin n → Fin n → ℝ) :
    let G : Fin n → Fin n → ℝ := fun a b => ‖dft2d n g a b‖
    |corrHorizontal n (by omega) g + corrVertical n (by omega) g| * (↑n : ℝ) ^ 2 / 2 ≤
      ∑ α₁ : Fin n, ∑ α₂ : Fin n,
        G α₁ α₂ * (G (shearS2Fin n (by omega) (α₁, α₂)).1
                      (shearS2Fin n (by omega) (α₁, α₂)).2 *
                    |cos (↑π * ↑α₁.val / ↑n)| +
                    G (shearS1Fin n (by omega) (α₁, α₂)).1
                      (shearS1Fin n (by omega) (α₁, α₂)).2 *
                    |cos (↑π * ↑α₂.val / ↑n)|) := by
  intro G
  have hn0 : 0 < n := by omega
  set C₁ := corrHorizontal n hn0 g
  set C₂ := corrVertical n hn0 g
  have hF₁ := corr_pair1 n (by omega) g hn
  have hF₂ := corr_pair2 n (by omega) g hn
  set F₁ := ∑ α₁ : Fin n, ∑ α₂ : Fin n,
    dft2d n g α₁ α₂ * starRingEnd ℂ (dft2d n g α₁
      ⟨(α₂.val + n - (2 * α₁.val) % n) % n, Nat.mod_lt _ hn0⟩) *
    (1 + ω n ^ (-(α₁.val : ℤ)))
  set F₂ := ∑ α₁ : Fin n, ∑ α₂ : Fin n,
    dft2d n g α₁ α₂ * starRingEnd ℂ (dft2d n g
      ⟨(α₁.val + n - (2 * α₂.val) % n) % n, Nat.mod_lt _ hn0⟩ α₂) *
    (1 + ω n ^ (-(α₂.val : ℤ)))
  have h_re_cast : ((↑n : ℂ) ^ 2).re = (↑n : ℝ) ^ 2 := by norm_cast
  have h_C₁_re : (↑n : ℝ) ^ 2 * C₁ = (F₁).re := by
    have := congrArg Complex.re hF₁
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
    rw [h_re_cast] at this; exact this
  have h_C₂_re : (↑n : ℝ) ^ 2 * C₂ = (F₂).re := by
    have := congrArg Complex.re hF₂
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
    rw [h_re_cast] at this; exact this
  have h_sum : |C₁ + C₂| * (↑n : ℝ) ^ 2 = |F₁.re + F₂.re| := by
    have h_nn : (0 : ℝ) ≤ (↑n : ℝ) ^ 2 := by positivity
    rw [mul_comm, ← abs_of_nonneg h_nn, ← abs_mul, mul_add, h_C₁_re, h_C₂_re]
  rw [h_sum]
  have hre_le : |F₁.re + F₂.re| / 2 ≤ (‖F₁‖ + ‖F₂‖) / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) < 2).le
    calc |F₁.re + F₂.re| ≤ |F₁.re| + |F₂.re| := abs_add_le _ _
      _ ≤ ‖F₁‖ + ‖F₂‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
  have hF₁_tri : ‖F₁‖ ≤ ∑ α₁ : Fin n, ∑ α₂ : Fin n,
      G α₁ α₂ * G α₁ ⟨(α₂.val + n - (2 * α₁.val) % n) % n, Nat.mod_lt _ hn0⟩ *
      ‖(1 : ℂ) + ω n ^ (-(α₁.val : ℤ))‖ := by
    calc ‖F₁‖ ≤ ∑ α₁ : Fin n, ‖∑ α₂ : Fin n,
        dft2d n g α₁ α₂ * starRingEnd ℂ (dft2d n g α₁
          ⟨(α₂.val + n - (2 * α₁.val) % n) % n, _⟩) *
        (1 + ω n ^ (-(α₁.val : ℤ)))‖ := norm_sum_le _ _
      _ ≤ ∑ α₁ : Fin n, ∑ α₂ : Fin n,
        ‖dft2d n g α₁ α₂ * starRingEnd ℂ (dft2d n g α₁
          ⟨(α₂.val + n - (2 * α₁.val) % n) % n, _⟩) *
        (1 + ω n ^ (-(α₁.val : ℤ)))‖ := by
        gcongr with α₁; exact norm_sum_le _ _
      _ = _ := by
        congr 1; ext α₁; congr 1; ext α₂
        rw [norm_mul, norm_mul, Complex.norm_conj]
  have hF₂_tri : ‖F₂‖ ≤ ∑ α₁ : Fin n, ∑ α₂ : Fin n,
      G α₁ α₂ * G ⟨(α₁.val + n - (2 * α₂.val) % n) % n, Nat.mod_lt _ hn0⟩ α₂ *
      ‖(1 : ℂ) + ω n ^ (-(α₂.val : ℤ))‖ := by
    calc ‖F₂‖ ≤ ∑ α₁ : Fin n, ‖∑ α₂ : Fin n,
        dft2d n g α₁ α₂ * starRingEnd ℂ (dft2d n g
          ⟨(α₁.val + n - (2 * α₂.val) % n) % n, _⟩ α₂) *
        (1 + ω n ^ (-(α₂.val : ℤ)))‖ := norm_sum_le _ _
      _ ≤ ∑ α₁ : Fin n, ∑ α₂ : Fin n,
        ‖dft2d n g α₁ α₂ * starRingEnd ℂ (dft2d n g
          ⟨(α₁.val + n - (2 * α₂.val) % n) % n, _⟩ α₂) *
        (1 + ω n ^ (-(α₂.val : ℤ)))‖ := by
        gcongr with α₁; exact norm_sum_le _ _
      _ = _ := by
        congr 1; ext α₁; congr 1; ext α₂
        rw [norm_mul, norm_mul, Complex.norm_conj]
  simp_rw [norm_one_add_ω_inv n (by omega)] at hF₁_tri hF₂_tri
  calc |F₁.re + F₂.re| / 2
      ≤ (‖F₁‖ + ‖F₂‖) / 2 := hre_le
    _ ≤ ((∑ α₁, ∑ α₂, G α₁ α₂ * G α₁ ⟨(α₂.val + n - (2 * α₁.val) % n) % n, _⟩ *
            (2 * |cos (↑π * ↑α₁.val / ↑n)|)) +
         (∑ α₁, ∑ α₂, G α₁ α₂ * G ⟨(α₁.val + n - (2 * α₂.val) % n) % n, _⟩ α₂ *
            (2 * |cos (↑π * ↑α₂.val / ↑n)|))) / 2 := by
        gcongr
    _ = ∑ α₁, ∑ α₂, G α₁ α₂ *
          (G (shearS2Fin n hn0 (α₁, α₂)).1 (shearS2Fin n hn0 (α₁, α₂)).2 *
            |cos (↑π * ↑α₁.val / ↑n)| +
           G (shearS1Fin n hn0 (α₁, α₂)).1 (shearS1Fin n hn0 (α₁, α₂)).2 *
            |cos (↑π * ↑α₂.val / ↑n)|) := by
      rw [div_eq_iff (show (2:ℝ) ≠ 0 by norm_num)]
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_mul]; arg 2; ext; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α₁ _
      apply Finset.sum_congr rfl; intro α₂ _
      simp only [shearS2Fin, shearS1Fin]
      ring

/-- Gabber–Galil bounds the correlation of all four forward shears on mean-zero real inputs. -/
theorem correlation_bound (n : ℕ) (hn : 3 ≤ n) (g : Fin n → Fin n → ℝ)
    (hzero : ∑ x, ∑ y, g x y = 0) :
    |corrHorizontal n (by omega) g + corrVertical n (by omega) g| ≤
      (5 * √2 / 2) * ∑ x, ∑ y, (g x y) ^ 2 := by
  let G := fun a b => ‖dft2d n g a b‖
  have hz : G ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    dsimp [G]
    rw [norm_eq_zero, dft2d_zero n g (by omega)]
    exact_mod_cast hzero
  have hs := (correlationFourier n hn g).trans (young_assembly n hn G hz)
  have hG : (∑ a : Fin n, ∑ b : Fin n, G a b ^ 2) =
      ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (dft2d n g a b) :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => Complex.sq_norm _
  change _ ≤ 5 * √2 / 4 * (∑ a, ∑ b, G a b ^ 2) at hs
  rw [hG, parseval_2d n (by omega) g] at hs
  have hp : 0 < (n : ℝ) ^ 2 := by positivity
  apply le_of_mul_le_mul_right _ hp
  linarith [show 5 * √2 / 4 * ((n : ℝ) ^ 2 * ∑ a, ∑ b, g a b ^ 2) =
      (5 * √2 / 2 * ∑ a, ∑ b, g a b ^ 2) * (n : ℝ) ^ 2 / 2 by ring]

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MGGFourier
