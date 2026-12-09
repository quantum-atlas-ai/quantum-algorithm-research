import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeModel
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
import Mathlib.Analysis.Complex.AbsMax
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Minimum modulus and actual polynomial perturbations on the closed disk.
The reference zero exclusion is used only in analysis; the finite producer
never receives a root list or comparison factor. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_root_safe_polynomial_lower (Q : Polynomial ℂ) (b : ℝ) (hb : 0<b)
    (hQ : ∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0)
    (hcircle : ∀ z : ℂ, ‖z‖=1 → b≤‖Q.eval z‖)
    (z : ℂ) (hz : ‖z‖≤1) : b≤‖Q.eval z‖ := by
  have hzero : ∀ w ∈ closure (Metric.ball (0:ℂ) 1), Q.eval w≠0 := by
    intro w hw
    rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] at hw
    exact hQ w (by simpa [Metric.mem_closedBall,dist_eq_norm] using hw)
  have hrec : ‖(Q.eval z)⁻¹‖≤b⁻¹ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (0:ℂ) 1) Metric.isBounded_ball
      (Q.differentiable.diffContOnCl.inv hzero)
    · intro w hw
      rw [frontier_ball 0 (by norm_num : (1:ℝ)≠0)] at hw
      have hw1 : ‖w‖=1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hw
      change ‖(Q.eval w)⁻¹‖≤b⁻¹
      rw [norm_inv]
      exact (inv_le_inv₀ (lt_of_lt_of_le hb (hcircle w hw1)) hb).mpr (hcircle w hw1)
    · rw [closure_ball 0 (by norm_num : (1:ℝ)≠0)]
      simpa [Metric.mem_closedBall,dist_eq_norm] using hz
  rw [norm_inv] at hrec
  exact (inv_le_inv₀ (norm_pos_iff.mpr (hQ z hz)) hb).mp hrec

/-- G536: the original margin controls the same canonical factor on the entire disk. -/
theorem strict_root_safe_disk_lower (u : ℕ) (P Q : Polynomial ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1-1/(2:ℝ)^u)
    (hQ : ∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0)
    (hc : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖Q.eval z‖^2=1)
    (z : ℂ) (hz : ‖z‖≤1) : 1/(2:ℝ)^(strictRootSafeGuard u)≤‖Q.eval z‖ := by
  let g := strictRootSafeGuard u
  let b : ℝ := 1/(2:ℝ)^g
  let δ : ℝ := 1/(2:ℝ)^u
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hbb : b^2≤δ := by
    calc
      b^2 = 1/(2:ℝ)^(2*g) := by dsimp [b]; rw [div_pow,one_pow,←pow_mul]; congr 2; omega
      _ ≤ δ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by dsimp [g,strictRootSafeGuard]; omega))
  apply strict_root_safe_polynomial_lower Q b (by dsimp [b]; positivity) hQ ?_ z hz
  intro w hw
  have hp := hP w hw
  have hid := hc w hw
  have hpn := norm_nonneg (P.eval w)
  have hqn := norm_nonneg (Q.eval w)
  have hp2 : ‖P.eval w‖^2≤(1-δ)^2 := by change ‖P.eval w‖≤1-δ at hp; nlinarith
  have hgap : δ≤‖Q.eval w‖^2 := by nlinarith only [hp2,hid,hδ,hδ1]
  have hb : 0<b := by dsimp [b]; positivity
  nlinarith only [hgap,hbb,hb,hqn]

theorem strict_root_safe_scalar_perturbation (x y : ℂ) (b e : ℝ)
    (hb : 0<b) (he : 0≤e) (heq : e≤b/4) (hx : b≤‖x‖) (hd : ‖y-x‖≤e) :
    b/2≤‖y‖ ∧ ‖y/x-1‖≤e/b ∧ ‖x/y-1‖≤2*e/b ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, (1-(s:ℂ))*x+(s:ℂ)*y≠0) := by
  have hn := norm_le_norm_add_norm_sub y x
  have hy : b/2≤‖y‖ := by linarith
  have hx0 : x≠0 := norm_pos_iff.mp (lt_of_lt_of_le hb hx)
  have hy0 : y≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0<b/2) hy)
  have he1 : y/x-1=(y-x)/x := by field_simp
  have he2 : x/y-1=(x-y)/y := by field_simp
  refine ⟨hy,?_,?_,?_⟩
  · rw [he1,norm_div]
    exact (div_le_div_of_nonneg_right hd (norm_nonneg x)).trans
      (div_le_div_of_nonneg_left he hb hx)
  · rw [he2,norm_div,norm_sub_rev]
    calc
      _ ≤ e/(b/2) := (div_le_div_of_nonneg_right hd (norm_nonneg y)).trans
        (div_le_div_of_nonneg_left he (by linarith) hy)
      _ = 2*e/b := by ring
  · intro s hs hw
    have hid : (1-(s:ℂ))*x+(s:ℂ)*y-x=(s:ℂ)*(y-x) := by ring
    have hsmall : ‖(1-(s:ℂ))*x+(s:ℂ)*y-x‖≤e := by
      rw [hid,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left hd hs.1).trans (mul_le_of_le_one_left he hs.2)
    rw [hw,zero_sub,norm_neg] at hsmall
    linarith

/-- G537: circle approximation controls disk zeros, relative errors and a literal homotopy. -/
theorem strict_root_safe_perturbation (Q q : Polynomial ℂ) (b e : ℝ)
    (hb : 0<b) (he : 0≤e) (heq : e≤b/4)
    (hQ : ∀ z : ℂ, ‖z‖≤1 → b≤‖Q.eval z‖)
    (hc : ∀ z : ℂ, ‖z‖=1 → ‖q.eval z-Q.eval z‖≤e)
    (z : ℂ) (hz : ‖z‖≤1) :
    ‖q.eval z-Q.eval z‖≤e ∧ b/2≤‖q.eval z‖ ∧
    ‖q.eval z/Q.eval z-1‖≤e/b ∧ ‖Q.eval z/q.eval z-1‖≤2*e/b ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, (1-(s:ℂ))*Q.eval z+(s:ℂ)*q.eval z≠0) := by
  have hd : ‖q.eval z-Q.eval z‖≤e := by
    have hh := canonicalComplement_polynomial_disk_bound (q-Q) e
      (fun w hw => by simpa only [Polynomial.eval_sub] using hc w hw) z hz
    simpa only [Polynomial.eval_sub] using hh
  exact ⟨hd,strict_root_safe_scalar_perturbation _ _ b e hb he heq (hQ z hz) hd⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
