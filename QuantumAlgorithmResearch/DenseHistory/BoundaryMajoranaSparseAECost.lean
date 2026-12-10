import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAccuracy
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayAE
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAECost
set_option backward.isDefEq.respectTransparency false
/-!
Finite size bounds for the SAME actual sparse-array AE consumer. Its weight
and counter are computed from SparseData.tailInput, not from the distinct
dense ODE array. The only old AECost consumers used here are the original
full-H integral norm bound and the pure w/eps ceiling-log counter bound.

The stationary contribution is retained: weight<=abs(T)+eps/8 and actual
counter size<=36+256*abs(T)/eps need no spectral gap. The actual sparse
classical step count additionally satisfies steps<=6+4*B*abs(T), with B from
the two original coefficient scans. These are finite cardinality bounds,
not a CPU/bit-runtime or complete gate asymptotic theorem. No dense/sparse
array equality, caller numerical-success law, free scan or gate compiler
is assumed. Positive n is used for the physical boundary-source consumer;
the separate steps bound includes n=0 and all signed/zero times.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAECost

open Matrix
open BoundaryMajoranaSparseGenerator (Input n)
open scoped Classical Matrix.Norms.L2Operator

/-- Actual sparse finite-array observable, bounded against the original
integral before the independently generated norm-envelope rounding. -/
theorem arrayObservable_norm (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    ‖BoundaryMajoranaLinear.observable (BoundaryMajoranaArrayNorm.arrayCoefficients
        (BoundaryMajoranaSparseData.tailInput x T eps))‖ ≤ |(T : ℝ)|+(eps : ℝ)/16 := by
  let A := BoundaryMajoranaLinear.observable (BoundaryMajoranaArrayNorm.arrayCoefficients
    (BoundaryMajoranaSparseData.tailInput x T eps))
  let K := BoundaryMajoranaOriginalReadout.originalIntegral x T
  have herror : ‖A-K‖ ≤ (eps : ℝ)/16 :=
    BoundaryMajoranaSparseAccuracy.observable_integral_error x T eps heps hn
  calc
    ‖A‖ = ‖(A-K)+K‖ := by congr 1; abel
    _ ≤ ‖A-K‖+‖K‖ := norm_add_le _ _
    _ ≤ (eps : ℝ)/16+|(T : ℝ)| := add_le_add herror
      (BoundaryMajoranaAECost.originalIntegral_norm x T hn)
    _ = |(T : ℝ)|+(eps : ℝ)/16 := add_comm _ _

/-- This lambda is generated from the same sparse y used by ArrayAE.trial.
Both eps/16 errors are paid; there is no appeal to a dense normalization. -/
theorem weight_le_abs_time (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    (BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps : ℝ) ≤
      |(T : ℝ)|+(eps : ℝ)/8 := by
  let y := BoundaryMajoranaSparseData.tailInput x T eps
  let A := BoundaryMajoranaLinear.observable (BoundaryMajoranaArrayNorm.arrayCoefficients y)
  have hu := BoundaryMajoranaPrecision.upper_error y.v eps heps
  rw [← BoundaryMajoranaArrayNorm.actual_observable_norm y] at hu
  have ha : ‖A‖ ≤ |(T : ℝ)|+(eps : ℝ)/16 := arrayObservable_norm x T eps heps hn
  change (BoundaryMajoranaPrecision.upper y.v eps : ℝ) ≤ _
  change (BoundaryMajoranaPrecision.upper y.v eps : ℝ)-‖A‖ ≤ (eps : ℝ)/16 at hu
  linarith

theorem weight_le_abs_time_rat (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps ≤
      |T|+eps/8 := by
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_add,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using
    weight_le_abs_time x T eps heps hn

/-- Actual sparse trial counter, including the max-one guard at zero mass. -/
theorem grid_power_bound_rat (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    (2 : ℚ)^(BoundaryMajoranaArrayAE.gridBits
        (BoundaryMajoranaSparseData.tailInput x T eps) eps) ≤ 36+256*|T|/eps := by
  let y := BoundaryMajoranaSparseData.tailInput x T eps
  have hc := BoundaryMajoranaAECost.counter_power_bound_rat
    (BoundaryMajoranaArrayAE.weight y eps) eps (BoundaryMajoranaArrayAE.weight_nonneg y eps) heps
  have hw := weight_le_abs_time_rat x T eps heps hn
  have hratio := div_le_div_of_nonneg_right hw heps.le
  have hcancel : (|T|+eps/8)/eps=|T|/eps+1/8 := by
    field_simp [ne_of_gt heps]
  rw [hcancel] at hratio
  have hscaled := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℚ) ≤ 256)
  change (2 : ℚ)^(BoundaryMajoranaArrayAE.gridBits y eps) ≤ _ at hc
  calc
    _ ≤ 4+256*BoundaryMajoranaArrayAE.weight y eps/eps := hc
    _ = 4+256*(BoundaryMajoranaArrayAE.weight y eps/eps) := by ring
    _ ≤ 4+256*(|T|/eps+1/8) := add_le_add le_rfl hscaled
    _ = 36+256*|T|/eps := by ring

theorem grid_size_bound_rat (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    ((2^(BoundaryMajoranaArrayAE.gridBits
        (BoundaryMajoranaSparseData.tailInput x T eps) eps) : ℕ) : ℚ) ≤
      36+256*|T|/eps := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using grid_power_bound_rat x T eps heps hn

theorem grid_power_bound_real (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    (2 : ℝ)^(BoundaryMajoranaArrayAE.gridBits
        (BoundaryMajoranaSparseData.tailInput x T eps) eps) ≤
      36+256*|(T : ℝ)|/(eps : ℝ) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (grid_power_bound_rat x T eps heps hn)
  push_cast at hh
  exact hh

/-- Actual number of sparse time steps. This reuses only a PURE scalar
ceiling-log bound, with no accuracy or positive-spin premise. -/
theorem steps_bound_rat (x : Input) (T : ℚ) :
    (BoundaryMajoranaSparseBootstrap.steps x T : ℚ) ≤
      6+4*BoundaryMajoranaSparseGenerator.B x*|T| := by
  let a : ℚ := 2*BoundaryMajoranaSparseGenerator.B x*|T|
  let request : ℚ := max 1 a
  have ha : 0 ≤ a := mul_nonneg
    (mul_nonneg (by norm_num) (BoundaryMajoranaSparseGenerator.B_nonneg x)) (abs_nonneg T)
  have hr : 0 ≤ request := le_trans (by norm_num) (le_max_left _ _)
  have hcounter := BoundaryMajoranaAECost.counter_power_bound_rat (request/128) 1
    (div_nonneg hr (by norm_num)) (by norm_num)
  have hrequest : 128*(request/128)/(1 : ℚ)=request := by ring
  have hpow : (BoundaryMajoranaSparseBootstrap.steps x T : ℚ) ≤
      (2 : ℚ)^(BoundaryMajoranaAEStatistics.counterBits (request/128) 1) := by
    simp only [BoundaryMajoranaSparseBootstrap.steps,Nat.cast_pow,Nat.cast_ofNat]
    apply pow_le_pow_right₀ (by norm_num)
    change FilteredEvolution.Clock.dyadicBits request ≤
      max 1 (FilteredEvolution.Clock.dyadicBits (128*(request/128)/(1 : ℚ)))
    rw [hrequest]
    exact le_max_right _ _
  have hupper : (2 : ℚ)^(BoundaryMajoranaAEStatistics.counterBits (request/128) 1) ≤
      4+2*request := by
    calc
      _ ≤ 4+256*(request/128)/(1 : ℚ) := hcounter
      _ = 4+2*request := by ring
  have hmax : request ≤ 1+a :=
    max_le (le_add_of_nonneg_right ha) (le_add_of_nonneg_left (by norm_num))
  calc
    _ ≤ 4+2*request := hpow.trans hupper
    _ ≤ 4+2*(1+a) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hmax (by norm_num))
    _ = 6+4*BoundaryMajoranaSparseGenerator.B x*|T| := by dsimp only [a]; ring

theorem steps_bound_real (x : Input) (T : ℚ) :
    (BoundaryMajoranaSparseBootstrap.steps x T : ℝ) ≤
      6+4*(BoundaryMajoranaSparseGenerator.B x : ℝ)*|(T : ℝ)| := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (steps_bound_rat x T)
  push_cast at hh
  exact hh

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAECost
