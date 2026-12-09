import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioEndpoint
set_option backward.isDefEq.respectTransparency false
/-! Actual output encoding is bounded, independently of the input encoding's
precision. These are returned data bits, not temporary-space or scan claims. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- G517: the real header precision has a linear envelope. -/
theorem strict_finite_ratio_precision (d k u v : ℕ) (input : GaussianDyadicInput d) :
    let r := strictFiniteRatioRun d k u v input
    r.output.precision ≤ 128*(k+u+v+16) ∧ r.output.coefficients.toArray.size = d+1 := by
  refine ⟨?_,(strictFiniteRatioRun d k u v input).output.coefficients.size_toArray⟩
  have hp := (gaussian_optimized_precision_envelope k u v).2.2.2
  have hk : (k+1).size ≤ k+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hu : (u+2).size ≤ u+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp only [strictFiniteRatioRun,strictFiniteRatioExpPrecision,strictFiniteHalfRun,
    strictFiniteLogRun,gaussianFFTPrecision]
  rw [show (2:ℕ).size=2 by decide,show u+1+1=u+2 by omega]
  omega

private theorem ratio_norm_bits (E u : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode E x‖ ≤ (2:ℝ)^(2*u+3)) :
    x.1.natAbs.size ≤ E+2*u+4 ∧ x.2.natAbs.size ≤ E+2*u+4 := by
  have hn := gaussian_scalar_numerator_bound E (2^(2*u+3)) x
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hx)
  have hr := Nat.size_le_size hn.1
  have hi := Nat.size_le_size hn.2
  rw [← pow_add,Nat.size_pow] at hr hi
  constructor <;> omega

private theorem actual_fourth_norm (d k u v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) :
    let r := strictFiniteRatioRun d k u v input
    ‖gaussianScalarDecode (r.samplePrecision+k) r.fourth.values[j.val]‖ ≤ (2:ℝ)^(2*u+3) := by
  let p := gaussianDyadicDecode input
  let f := strictFiniteRatioReference p k
  let M := (2:ℝ)^(2*(u+1))
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hf (l : Fin (2^k)) : ‖f l‖ ≤ M := strict_finite_ratio_reference_norm d k u p hP l
  have hc := gaussian_normalised_fft_norm k f M hf j
  dsimp only [f] at hc
  rw [strict_finite_ratio_reference_eq d k u p hfit hP] at hc
  have he := strict_finite_ratio_fourier_error d k u v input hfit hP j
  have hE : 1/(2:ℝ)^(v+k) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  let x := gaussianScalarDecode ((strictFiniteRatioRun d k u v input).samplePrecision+k)
    (strictFiniteRatioRun d k u v input).fourth.values[j.val]
  let y := (strictRatioFFTExecutionRun p k).coefficients j
  have hy : ‖y‖ ≤ M := hc
  have hxy : ‖x-y‖ ≤ 1 := he.trans hE
  have hn := norm_le_norm_add_norm_sub y x
  rw [norm_sub_rev y x] at hn
  have htotal : ‖x‖ ≤ M+1 := by linarith only [hy,hxy,hn]
  have ht : M+1 ≤ (2:ℝ)^(2*u+3) := by
    have hh : 2*u+3=2*(u+1)+1 := by omega
    rw [hh,pow_succ]
    change M+1 ≤ M*2
    linarith only [hM]
  exact htotal.trans ht

/-- G518: signed integer lengths of the actual d+1 returned slots. -/
theorem strict_finite_ratio_output_bits (d k u v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let a := (strictFiniteRatioRun d k u v input).output
    ∀ j : Fin (d+1), a.coefficients[j.val].1.natAbs.size ≤ a.precision+2*u+4 ∧
      a.coefficients[j.val].2.natAbs.size ≤ a.precision+2*u+4 := by
  dsimp only
  intro j
  have h := ratio_norm_bits ((strictFiniteRatioRun d k u v input).samplePrecision+k) u
    (strictFiniteRatioRun d k u v input).fourth.values[(Fin.ofNat (2^k) j.val).val]
    (actual_fourth_norm d k u v input hfit hP (Fin.ofNat (2^k) j.val))
  simpa only [strictFiniteRatioRun,Vector.getElem_ofFn] using h

/-- G519: this returned array has linear degree times working-precision payload. -/
theorem strict_finite_ratio_payload (d u t : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let k := strictFiniteRatioGrid d u t
    let a := strictFiniteRatioOutput d u t input
    a.precision ≤ 128*(k+u+t+18) ∧ a.coefficients.toArray.size=d+1 ∧
    gaussianArrayPayload a ≤ 512*(d+1)*(k+u+t+18) := by
  let k := strictFiniteRatioGrid d u t
  let a := strictFiniteRatioOutput d u t input
  let A := k+u+t+18
  have hg := strict_finite_ratio_grid_size d u t
  have hfit : d+1 ≤ 2^k := by have h:=hg.2.1; change 2*d<2^k at h; omega
  have hpre := (strict_finite_ratio_precision d k u (t+2) input).1
  have hb := strict_finite_ratio_output_bits d k u (t+2) input hfit hP
  have hE : a.precision ≤ 128*A := by
    change (strictFiniteRatioRun d k u (t+2) input).output.precision ≤ 128*A
    simpa only [A,show k+u+(t+2)+16=k+u+t+18 by omega] using hpre
  have hA : 18 ≤ A := by dsimp only [A]; omega
  have hu : u ≤ A := by dsimp only [A]; omega
  have hEs : a.precision.size ≤ a.precision := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsum : (∑ j : Fin (d+1), (a.coefficients[j.val].1.natAbs.size+a.coefficients[j.val].2.natAbs.size+2)) ≤
      (d+1)*(264*A) := by
    calc
      _ ≤ ∑ _j : Fin (d+1), 264*A := by
        apply Finset.sum_le_sum
        intro j _
        have hj := hb j
        change a.coefficients[j.val].1.natAbs.size ≤ a.precision+2*u+4 ∧
          a.coefficients[j.val].2.natAbs.size ≤ a.precision+2*u+4 at hj
        omega
      _ = _ := by simp
  have hm : A ≤ (d+1)*A := Nat.le_mul_of_pos_left A (by omega)
  refine ⟨hE,a.coefficients.size_toArray,?_⟩
  change a.precision.size+(∑ j : Fin (d+1), (a.coefficients[j.val].1.natAbs.size+a.coefficients[j.val].2.natAbs.size+2)) ≤ 512*(d+1)*A
  nlinarith only [hEs,hE,hsum,hm]

/-- The same finite Laurent slice inherits the bit bounds without retaining
or charging the unused part of the output as returned data. -/
theorem strict_finite_ratio_laurent_encoding (d u t : ℕ) (input : GaussianDyadicInput (2*d))
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (gaussianDyadicDecode input) z‖ ≤ 1-1/(2:ℝ)^u) :
    let k := strictFiniteRatioGrid (2*d) u t
    let a := strictFiniteRatioLaurentOutput d u t input
    a.precision ≤ 128*(k+u+t+18) ∧
    (∀ j : Fin (d+1), a.coefficients[j.val].1.natAbs.size ≤ a.precision+2*u+4 ∧
      a.coefficients[j.val].2.natAbs.size ≤ a.precision+2*u+4) ∧
    gaussianArrayPayload a ≤ 512*(d+1)*(k+u+t+18) := by
  let k := strictFiniteRatioGrid (2*d) u t
  let a := strictFiniteRatioLaurentOutput d u t input
  let A := k+u+t+18
  have hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u := by
    intro z hz
    simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hP z hz
  have hg := strict_finite_ratio_grid_size (2*d) u t
  have hfit : 2*d+1 ≤ 2^k := by have h:=hg.2.1; change 2*(2*d)<2^k at h; omega
  have hE : a.precision ≤ 128*A := (strict_finite_ratio_payload (2*d) u t input hp).1
  have hb := strict_finite_ratio_output_bits (2*d) k u (t+2) input hfit hp
  have hs (j : Fin (d+1)) : (a.coefficients.get j).1.natAbs.size ≤ a.precision+2*u+4 ∧
      (a.coefficients.get j).2.natAbs.size ≤ a.precision+2*u+4 := by
    have hj := hb ⟨j.val+d,by have := j.isLt; omega⟩
    simpa only [Vector.get,Fin.val_cast,Vector.getElem_toArray,a,strictFiniteRatioLaurentOutput,strictFiniteRatioOutput,Vector.getElem_ofFn] using hj
  have hA : 18 ≤ A := by dsimp only [A]; omega
  have hu : u ≤ A := by dsimp only [A]; omega
  have hEs : a.precision.size ≤ a.precision := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsum : (∑ j : Fin (d+1), (a.coefficients[j.val].1.natAbs.size+a.coefficients[j.val].2.natAbs.size+2)) ≤
      (d+1)*(264*A) := by
    calc
      _ ≤ ∑ _j : Fin (d+1), 264*A := by
        apply Finset.sum_le_sum
        intro j _
        have hj := hs j
        change a.coefficients[j.val].1.natAbs.size ≤ a.precision+2*u+4 ∧
          a.coefficients[j.val].2.natAbs.size ≤ a.precision+2*u+4 at hj
        omega
      _ = _ := by simp
  have hm : A ≤ (d+1)*A := Nat.le_mul_of_pos_left A (by omega)
  refine ⟨hE,hs,?_⟩
  change a.precision.size+(∑ j : Fin (d+1), (a.coefficients[j.val].1.natAbs.size+a.coefficients[j.val].2.natAbs.size+2)) ≤ 512*(d+1)*A
  nlinarith only [hEs,hE,hsum,hm]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
