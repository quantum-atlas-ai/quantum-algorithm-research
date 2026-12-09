import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RationalPointSensitivityModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointBatch
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Original coefficient and margin promises derive a disk modulus of
continuity. No derivative bound or inverse condition is supplied as an oracle. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private theorem point_power_difference (z w : ℂ) (hz : ‖z‖≤1) (hw : ‖w‖≤1) (n : ℕ) :
    ‖z^n-w^n‖≤(n:ℝ)*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : z^(n+1)-w^(n+1)=z*(z^n-w^n)+(z-w)*w^n := by ring
    rw [hid]
    calc
      _ ≤ ‖z*(z^n-w^n)‖+‖(z-w)*w^n‖ := norm_add_le _ _
      _ = ‖z‖*‖z^n-w^n‖+‖z-w‖*‖w‖^n := by rw [norm_mul,norm_mul,norm_pow]
      _ ≤ 1*((n:ℝ)*‖z-w‖)+‖z-w‖*1 := by
        exact add_le_add (mul_le_mul hz ih (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) (norm_nonneg _))
      _ = ((n+1:ℕ):ℝ)*‖z-w‖ := by push_cast; ring

/-- A uniform finite-degree circle promise controls values at nearby disk points. -/
theorem rational_point_polynomial_disk_lipschitz (d : ℕ) (P : Polynomial ℂ)
    (hd : P.natDegree≤d) (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (z w : ℂ) (hz : ‖z‖≤1) (hw : ‖w‖≤1) :
    ‖P.eval z-P.eval w‖≤((d+1:ℕ):ℝ)^2*‖z-w‖ := by
  let p : Fin (d+1) → ℂ := fun i => P.coeff i.val
  have he : generalFloorInput p=P := general_floor_input_of_coefficients d P hd
  have hc (i : Fin (d+1)) : ‖p i‖≤1 :=
    general_floor_input_coefficient_bound d p (by rw [he]; exact hP) i
  have hv (x : ℂ) : P.eval x=∑ i : Fin (d+1), p i*x^i.val := by
    rw [←he,generalFloorInput,laurentCoefficientPolynomial_eval]
  rw [hv z,hv w,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (d+1), ‖p i*z^i.val-p i*w^i.val‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (d+1), (d:ℝ)*‖z-w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_sub,norm_mul]
      have hn : (i.val:ℝ)≤(d:ℝ) := by exact_mod_cast (show i.val≤d by have := i.isLt; omega)
      calc
        _ ≤ 1*((i.val:ℝ)*‖z-w‖) :=
          mul_le_mul (hc i) (point_power_difference z w hz hw i.val) (norm_nonneg _) (by norm_num)
        _ ≤ (d:ℝ)*‖z-w‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = ((d+1:ℕ):ℝ)*(d:ℝ)*‖z-w‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ ((d+1:ℕ):ℝ)^2*‖z-w‖ := by
      push_cast
      nlinarith only [norm_nonneg (z-w)]

/-- G558: the quotient's modulus is derived from its original strict margin. -/
theorem rational_point_ratio_lipschitz : ∀ (d u : ℕ) (P Q : Polynomial ℂ), P.natDegree≤d →
  strictRootSafeFactorSpec d P Q →
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1-1/(2:ℝ)^u) →
  ∀ z w : ℂ, ‖z‖≤1 → ‖w‖≤1 →
    ‖P.eval z/Q.eval z-P.eval w/Q.eval w‖≤
      4*((d+1:ℕ):ℝ)^2*(2:ℝ)^u*‖z-w‖ := by
  intro d u P Q hd hs hP z w hz hw
  let g := strictRootSafeGuard u
  let B := (2:ℝ)^g
  let K := ((d+1:ℕ):ℝ)^2
  let E := ‖z-w‖
  have hB : 1≤B := one_le_pow₀ (by norm_num)
  have hK : 0≤K := by dsimp [K]; positivity
  have hE : 0≤E := norm_nonneg _
  have hP1 : ∀ x : ℂ, ‖x‖=1 → ‖P.eval x‖≤1 :=
    fun x hx => (hP x hx).trans (sub_le_self _ (by positivity))
  have hQ1 : ∀ x : ℂ, ‖x‖=1 → ‖Q.eval x‖≤1 := by
    intro x hx
    have h := hs.2.2.2.2 x hx
    nlinarith only [h,sq_nonneg ‖P.eval x‖,norm_nonneg (Q.eval x)]
  have hPd := canonicalComplement_polynomial_disk_bound P 1 hP1 w hw
  have hdp : ‖P.eval z-P.eval w‖≤K*E := rational_point_polynomial_disk_lipschitz d P hd hP1 z w hz hw
  have hdq : ‖Q.eval w-Q.eval z‖≤K*E := by
    simpa only [norm_sub_rev] using rational_point_polynomial_disk_lipschitz d Q hs.1 hQ1 w z hw hz
  have lower := strict_root_safe_disk_lower u P Q hP hs.2.2.2.1 hs.2.2.2.2
  have iz : ‖Q.eval z‖⁻¹≤B := by
    have h := one_div_le_one_div_of_le (by positivity : 0<1/B) (lower z hz)
    simpa only [one_div,inv_inv] using h
  have iw : ‖Q.eval w‖⁻¹≤B := by
    have h := one_div_le_one_div_of_le (by positivity : 0<1/B) (lower w hw)
    simpa only [one_div,inv_inv] using h
  have izw : (‖Q.eval z‖*‖Q.eval w‖)⁻¹≤B^2 := by
    rw [mul_inv,pow_two]
    exact mul_le_mul iz iw (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  have hfirst : ‖P.eval z-P.eval w‖/‖Q.eval z‖≤K*E*B := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hdp iz (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hK hE)
  have hnum : ‖P.eval w‖*‖Q.eval w-Q.eval z‖≤K*E := by
    simpa only [one_mul] using mul_le_mul hPd hdq (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hsecond : ‖P.eval w‖*‖Q.eval w-Q.eval z‖/(‖Q.eval z‖*‖Q.eval w‖)≤K*E*B^2 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hnum izw (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (mul_nonneg hK hE)
  have hBB : B^2≤(2:ℝ)^(u+1) := by
    dsimp only [B]
    rw [←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [g,strictRootSafeGuard]
    omega
  have hscalar : B+B^2≤4*(2:ℝ)^u := by
    rw [pow_succ (2:ℝ) u] at hBB
    nlinarith only [hBB,hB]
  have hqz := hs.2.2.2.1 z hz
  have hqw := hs.2.2.2.1 w hw
  have hid : P.eval z/Q.eval z-P.eval w/Q.eval w=
      (P.eval z-P.eval w)/Q.eval z+P.eval w*(Q.eval w-Q.eval z)/(Q.eval z*Q.eval w) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ ‖(P.eval z-P.eval w)/Q.eval z‖+
        ‖P.eval w*(Q.eval w-Q.eval z)/(Q.eval z*Q.eval w)‖ := norm_add_le _ _
    _ ≤ K*E*B+K*E*B^2 := by simpa only [norm_div,norm_mul] using add_le_add hfirst hsecond
    _ = (K*E)*(B+B^2) := by ring
    _ ≤ (K*E)*(4*(2:ℝ)^u) := mul_le_mul_of_nonneg_left hscalar (mul_nonneg hK hE)
    _ = _ := by dsimp [K,E]; ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
