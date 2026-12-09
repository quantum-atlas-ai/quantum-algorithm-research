module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchy
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Symmetrization of the actual Cauchy series cancels every odd term. The
geometric ratio is therefore x²; only the real radial bias is quadratic. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Pair the same entire function at w and -w, rather than postulating that
its odd coefficients vanish. The even coefficients remain the actual ones. -/
theorem gram_cauchy_even_hasSum (P : Polynomial ℂ) (d : ℕ) (z w : ℂ) (hd : 0 < d) :
    HasSum (fun n : ℕ => w ^ (2 * n) * gramCauchyCoefficient P d z (2 * n))
      ((gramCauchyCoordinate P z w + gramCauchyCoordinate P z (-w)) / 2) := by
  let a : ℕ → ℂ := fun n =>
    (w ^ n * gramCauchyCoefficient P d z n + (-w) ^ n * gramCauchyCoefficient P d z n) / 2
  have hsum : HasSum a ((gramCauchyCoordinate P z w + gramCauchyCoordinate P z (-w)) / 2) :=
    ((gram_cauchy_hasSum P d z w hd).add (gram_cauchy_hasSum P d z (-w) hd)).div_const 2
  have heven (n : ℕ) : a (2 * n) = w ^ (2 * n) * gramCauchyCoefficient P d z (2 * n) := by
    dsimp only [a]
    simp only [pow_mul, neg_sq]
    ring
  have hodd (n : ℕ) : a (2 * n + 1) = 0 := by
    dsimp only [a]
    simp only [pow_add, pow_mul, pow_one, neg_sq]
    ring
  have hoddSum : HasSum (fun n : ℕ => a (2 * n + 1)) 0 := by
    simpa only [hodd] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  have hevenSummable : Summable (fun n : ℕ => a (2 * n)) :=
    hsum.summable.comp_injective (by intro i j h; omega)
  have htotal := hevenSummable.hasSum.even_add_odd hoddSum
  have heq := htotal.unique hsum
  simp only [add_zero] at heq
  have hevenSum := hevenSummable.hasSum
  rw [heq] at hevenSum
  simpa only [heven] using hevenSum

/-- The actual complex even-part tail has ratio x². This is not a quadratic
estimate on the original complex function before symmetrization. -/
theorem gram_cauchy_even_tail_bound (P : Polynomial ℂ) (d : ℕ) (z w : ℂ)
    (hd : 0 < d) (hp : P.natDegree ≤ d)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) (hz : ‖z‖ = 1)
    (hsmall : (d : ℝ) * ‖w‖ < 1) :
    ‖(gramCauchyCoordinate P z w + gramCauchyCoordinate P z (-w)) / 2 - gramCauchyCoordinate P z 0‖ ≤
      Real.exp 1 * ((d : ℝ) * ‖w‖) ^ 2 / (1 - ((d : ℝ) * ‖w‖) ^ 2) := by
  let x := (d : ℝ) * ‖w‖
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg d) (norm_nonneg w)
  have hx1 : x ^ 2 < 1 := by nlinarith
  have hcoeff (n : ℕ) :
      ‖w ^ (2 * n) * gramCauchyCoefficient P d z (2 * n)‖ ≤ Real.exp 1 * (x ^ 2) ^ n := by
    rw [norm_mul, norm_pow]
    have hc := gram_cauchy_coefficient_bound P d z (2 * n) hd hp hP hz
    change ‖gramCauchyCoefficient P d z (2 * n)‖ ≤ _ at hc
    calc
      _ ≤ ‖w‖ ^ (2 * n) * (Real.exp 1 * (d : ℝ) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left hc (pow_nonneg (norm_nonneg w) _)
      _ = _ := by dsimp only [x]; rw [mul_pow, pow_mul]; ring
  have htail := norm_sub_le_of_geometric_bound_of_hasSum hx1 hcoeff
    (gram_cauchy_even_hasSum P d z w hd) 1
  have hzero : gramCauchyCoefficient P d z 0 = gramCauchyCoordinate P z 0 :=
    (gram_cauchy_actual_series P d z hd).coeff_zero (fun _ => 1)
  simpa only [Finset.sum_range_one, mul_zero, pow_zero, one_mul, hzero,
    norm_sub_rev, pow_one] using htail

/-- R65/G392: the strong even geometric bound for the actual real radial bias. -/
theorem gram_cauchy_real_even_tail_certificate :
  ∀ (P : Polynomial ℂ) (d : ℕ) (z : ℂ) (t : ℝ),
    0 < d → P.natDegree ≤ d →
    (∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) → ‖z‖ = 1 → (d : ℝ) * |t| < 1 →
    |(gramCauchyCoordinate P z (t : ℂ)).re - (gramCauchyCoordinate P z 0).re| ≤
      Real.exp 1 * ((d : ℝ) * |t|) ^ 2 / (1 - ((d : ℝ) * |t|) ^ 2) := by
  intro P d z t hd hp hP hz hsmall
  have hw : (d : ℝ) * ‖(t : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsmall
  have htail := gram_cauchy_even_tail_bound P d z (t : ℂ) hd hp hP hz hw
  have hmirror := gram_cauchy_real_part_even P z hz t
  have havg : ((gramCauchyCoordinate P z (t : ℂ) + gramCauchyCoordinate P z (-(t : ℂ))) / 2).re =
      (gramCauchyCoordinate P z (t : ℂ)).re := by
    rw [Complex.div_re, Complex.add_re, hmirror]
    norm_num
    ring
  have habs := Complex.abs_re_le_norm
    ((gramCauchyCoordinate P z (t : ℂ) + gramCauchyCoordinate P z (-(t : ℂ))) / 2 - gramCauchyCoordinate P z 0)
  rw [Complex.sub_re, havg] at habs
  simpa only [Complex.norm_real, Real.norm_eq_abs] using habs.trans htail

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
