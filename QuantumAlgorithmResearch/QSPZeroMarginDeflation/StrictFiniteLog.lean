import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteLogScalar
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGrid
set_option backward.isDefEq.respectTransparency false
/-! The actual finite source and generated table discharge both approximation
premises. Every zero-floor log receives this first FFT's own defect integer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_finite_log_defect_eq (d k u b : ℕ) (input : GaussianDyadicInput d) (j : Fin (2^k)) :
    (strictFiniteLogRun d k u b input).defects[j.val].value =
      strictFiniteDefect (gaussianFFTPrecision k 1 (u+b+6))
        (strictFiniteLogRun d k u b input).first.values[j.val] := by
  simp only [strictFiniteLogRun,Vector.getElem_map,(strict_finite_defect_value _ _).1]

theorem strict_finite_log_sample_eq (d k u b : ℕ) (input : GaussianDyadicInput d) (j : Fin (2^k)) :
    (strictFiniteLogRun d k u b input).values[j.val] =
      (gaussianIntegerLogLive (2*gaussianFFTPrecision k 1 (u+b+6))
        ((strictFiniteLogRun d k u b input).defects[j.val].value.toNat) b).previous.value.value := by
  simp only [strictFiniteLogRun,Vector.getElem_map]

theorem strict_finite_log_value_eq (d k u b : ℕ) (input : GaussianDyadicInput d) (j : Fin (2^k)) :
    (strictFiniteLogRun d k u b input).values[j.val] =
      (gaussianIntegerLogLive (2*gaussianFFTPrecision k 1 (u+b+6))
        ((strictFiniteDefect (gaussianFFTPrecision k 1 (u+b+6))
          (strictFiniteLogRun d k u b input).first.values[j.val]).toNat) b).previous.value.value := by
  have h := congrArg (fun v : ℤ => (gaussianIntegerLogLive
    (2*gaussianFFTPrecision k 1 (u+b+6)) v.toNat b).previous.value.value)
    (strict_finite_log_defect_eq d k u b input j)
  exact (strict_finite_log_sample_eq d k u b input j).trans h

private theorem scalar_transport (a u b : ℕ) (x y : GaussianDyadicScalar) (n : ℤ) (z : ℂ)
    (hn : n = strictFiniteDefect a x)
    (hy : y = (gaussianIntegerLogLive (2*a) n.toNat b).previous.value.value)
    (hz : ‖z‖ ≤ 1-1/(2:ℝ)^u)
    (he : ‖gaussianScalarDecode a x-z‖ ≤ 1/(2:ℝ)^(u+b+6)) :
    0<n ∧ ‖gaussianScalarDecode b y - ((Real.log (1-‖z‖^2):ℝ):ℂ)‖ ≤ 2/(2:ℝ)^b := by
  subst n
  rw [hy]
  exact ⟨(strict_finite_defect_positive a u b x z hz he).1,
    (strict_finite_live_log_error a u b x z hz he).2.2⟩

private theorem run_sample_error (d k u b : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) :
    0 < (strictFiniteLogRun d k u b input).defects[j.val].value ∧
    ‖gaussianScalarDecode b (strictFiniteLogRun d k u b input).values[j.val] -
      strictFiniteLogReference k (gaussianDyadicDecode input) j‖ ≤ 2/(2:ℝ)^b := by
  let a := gaussianFFTPrecision k 1 (u+b+6)
  let r := strictFiniteLogRun d k u b input
  have hP1 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 := by
    intro z hz
    exact (hP z hz).trans (sub_le_self _ (by positivity))
  have hfirst := general_floor_integer_sample_error d k (u+b+6) (gaussianDirectTwiddles a k)
    (gaussianShortShiftReencode input a) (gaussianDyadicDecode input) hfit hP1
    (gaussian_optimized_reencode_error d a input)
    (fun l j => (gaussian_direct_twiddles_error a k l j).1)
  let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
  have hz : ‖z‖=1 := by dsimp only [z]; rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
  have he : ‖gaussianScalarDecode a r.first.values[j.val] -
      (generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1/(2:ℝ)^(u+b+6) := hfirst j
  exact scalar_transport a u b r.first.values[j.val] r.values[j.val] r.defects[j.val].value
    ((generalFloorInput (gaussianDyadicDecode input)).eval z)
    (strict_finite_log_defect_eq d k u b input j)
    (strict_finite_log_sample_eq d k u b input j) (hP z hz) he

/-- G496: no caller-supplied table, rounding certificate or positive log oracle. -/
theorem strict_finite_log_run_certificate : ∀ (d k u b : ℕ) (input : GaussianDyadicInput d), d+1 ≤ 2^k →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let r := strictFiniteLogRun d k u b input
  r.firstPrecision = gaussianFFTPrecision k 1 (u+b+6) ∧
  (∀ j : Fin (2^k),
    r.defects[j.val].value = strictFiniteDefect r.firstPrecision r.first.values[j.val] ∧
    0 < r.defects[j.val].value ∧
    r.logs[j.val] = gaussianIntegerLogLive (2*r.firstPrecision) r.defects[j.val].value.toNat b ∧
    r.values[j.val] = r.logs[j.val].previous.value.value ∧
    ‖gaussianScalarDecode b r.values[j.val] - strictFiniteLogReference k (gaussianDyadicDecode input) j‖ ≤
      2/(2:ℝ)^b) := by
  intro d k u b input hfit hP
  refine ⟨rfl,?_⟩
  intro j
  have h := run_sample_error d k u b input hfit hP j
  refine ⟨strict_finite_log_defect_eq d k u b input j,h.1,?_,?_,h.2⟩
  · simp only [strictFiniteLogRun,Vector.getElem_map]
  · simp only [strictFiniteLogRun,Vector.getElem_map]

/-- G498: the computed strict-margin grid feeds the actual finite log array. -/
theorem strict_finite_selected_log_certificate : ∀ (d u t b : ℕ) (input : GaussianDyadicInput d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u t
  let r := strictFiniteSelectedLogRun d u t b input
  2^k ≤ 1048576*(d+1)*(4*(d+1).size+u+t+7)*2^((u+2)/2) ∧
  (∀ j : Fin (2^k), 0<r.defects[j.val].value ∧
    ‖gaussianScalarDecode b r.values[j.val] - strictFiniteLogReference k (gaussianDyadicDecode input) j‖ ≤
      2/(2:ℝ)^b ∧ ‖gaussianScalarDecode b r.values[j.val]‖ ≤ (u:ℝ)+3) := by
  intro d u t b input _hd hP
  let k := strictGramUniformGrid d u t
  have hg := strict_gram_uniform_grid_size d u t
  have hc := strict_finite_log_run_certificate d k u b input (by have := hg.2.1; change 2*d<2^k at this; omega) hP
  refine ⟨hg.2.2,?_⟩
  intro j
  have he := (hc.2 j).2.2.2.2
  have hnorm : ‖strictFiniteLogReference k (gaussianDyadicDecode input) j‖ ≤ (u:ℝ)+1 := by
    simp only [strictFiniteLogReference,Complex.norm_real,Real.norm_eq_abs]
    exact (strict_finite_log_bound u _ (hP _ (by rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]))).2.2
  have hsmall : 2/(2:ℝ)^b ≤ 2 := by
    exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^b)).mpr (by nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=b)])
  refine ⟨(hc.2 j).2.1,he,?_⟩
  have hn := norm_le_norm_add_norm_sub (strictFiniteLogReference k (gaussianDyadicDecode input) j)
    (gaussianScalarDecode b (strictFiniteLogRun d k u b input).values[j.val])
  rw [norm_sub_rev (strictFiniteLogReference k (gaussianDyadicDecode input) j)] at hn
  change ‖gaussianScalarDecode b (strictFiniteLogRun d k u b input).values[j.val]‖ ≤ (u:ℝ)+3
  linarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
