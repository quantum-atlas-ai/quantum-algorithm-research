import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointPlan
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The short-shift result approximates the original numerator on the whole
disk. The same original input, not this rounded numerator, built the factor. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem compact_rational_point_source_coefficient (d u t : ℕ) (input : GaussianDyadicArray d)
    (i : Fin (d+1)) :
    (compactRationalPointPrepare d u t input).source.value.coefficients[i.val]=
      gaussianReencode (gaussianArrayInput input) (t+strictRootSafeGuard u+(d+1).size+6) i := by
  rw [compact_rational_point_source_array]
  simp only [gaussian_binary_source_array_value,gaussian_short_shift_reencode_eq,
    gaussian_shift_reencode_eq,Vector.getElem_ofFn]

theorem compact_rational_point_source_precision (d u t : ℕ) (input : GaussianDyadicArray d) :
    (compactRationalPointPrepare d u t input).source.value.precision=
      t+strictRootSafeGuard u+(d+1).size+6 := by
  rw [compact_rational_point_source_array]

theorem compact_rational_point_source_bits (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1)
    (i : Fin (d+1)) :
    GaussianScalarBits (compactRationalPointPrepare d u t input).source.value.coefficients[i.val]
      (t+strictRootSafeGuard u+(d+1).size+6+1) := by
  rw [compact_rational_point_source_coefficient]
  have h := gaussian_reencode_numerator_bound d (t+strictRootSafeGuard u+(d+1).size+6) (gaussianArrayInput input) hP i
  constructor
  · exact (Nat.size_le_size h.1).trans_eq (by simp [Nat.size_pow])
  · exact (Nat.size_le_size h.2).trans_eq (by simp [Nat.size_pow])

theorem compact_rational_point_source_error (d u t : ℕ) (input : GaussianDyadicArray d)
    (z : ℂ) (hz : ‖z‖≤1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
      (compactRationalPointPrepare d u t input).source.value))).eval z-
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤
      1/(2:ℝ)^(t+strictRootSafeGuard u+5) := by
  let a := (compactRationalPointPrepare d u t input).source.value
  let b := t+strictRootSafeGuard u+(d+1).size+6
  let p := gaussianDyadicDecode (gaussianArrayInput input)
  let q := gaussianDyadicDecode (gaussianArrayInput a)
  have he (i : Fin (d+1)) : ‖q i-p i‖≤2/(2:ℝ)^b := by
    change ‖gaussianScalarDecode a.precision a.coefficients[i.val]-p i‖≤_
    rw [compact_rational_point_source_precision,compact_rational_point_source_coefficient]
    exact gaussian_reencode_error d b (gaussianArrayInput input) i
  have hs : (∑ i : Fin (d+1), ‖q i-p i‖)≤((d+1:ℕ):ℝ)*2/(2:ℝ)^b := by
    calc
      _ ≤ ∑ _i : Fin (d+1), 2/(2:ℝ)^b := Finset.sum_le_sum (fun i _ => he i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hn : ((d+1:ℕ):ℝ)≤(2:ℝ)^((d+1).size) := by
    exact_mod_cast (Nat.lt_size_self (d+1)).le
  have heq : (2:ℝ)^((d+1).size)*2/(2:ℝ)^b=1/(2:ℝ)^(t+strictRootSafeGuard u+5) := by
    have hp : (0:ℝ)<2^((d+1).size) := by positivity
    have hq : (0:ℝ)<2^(t+strictRootSafeGuard u+5) := by positivity
    rw [show b=(t+strictRootSafeGuard u+5)+(d+1).size+1 by dsimp [b]; omega,pow_succ,pow_add]
    field_simp
  have ht := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by norm_num))
    (by positivity : 0≤(2:ℝ)^b)).trans_eq heq
  have hc : ∀ w : ℂ, ‖w‖=1 →
      ‖(generalFloorInput q-generalFloorInput p).eval w‖≤1/(2:ℝ)^(t+strictRootSafeGuard u+5) := by
    intro w hw
    rw [Polynomial.eval_sub]
    exact (general_input_circle_error d q p w hw).trans (hs.trans ht)
  simpa only [Polynomial.eval_sub] using
    canonicalComplement_polynomial_disk_bound (generalFloorInput q-generalFloorInput p) _ hc z hz

private theorem compact_prepare_join (r c1 c2 c3 B : ℕ)
    (hr : r≤(2:ℕ)^132*B) (h1 : c1≤1024*B) (h2 : c2≤262144*B) (h3 : c3≤1024*B) :
    r+c1+c2+c3≤(2:ℕ)^136*B := by
  norm_num only [Nat.reducePow] at hr ⊢
  omega

theorem compact_rational_point_prepare_charge (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let A := compactRationalPointA d u t
    let k := strictGramUniformGrid d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u+2)
    (compactRationalPointPrepare d u t input).charge≤
      (2:ℕ)^136*((gaussianArrayPayload input)^2+2^k*A^7) := by
  let A := compactRationalPointA d u t
  let k := strictGramUniformGrid d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u+2)
  let L := gaussianArrayPayload input
  let B := L^2+2^k*A^7
  let b := t+strictRootSafeGuard u+(d+1).size+6
  have hp := compact_rational_point_parameter_bounds d u t
  have hA : 16≤A := hp.1
  have hb : b≤A := hp.2.1
  have hm : (d+1).size≤A := hp.2.2.2.1
  have hA2 : A^2≤B := by
    have h27 : A^2≤A^7 := pow_le_pow_right₀ (by omega) (by decide)
    have hN : A^7≤2^k*A^7 := Nat.le_mul_of_pos_left _ (by positivity)
    dsimp [B]; omega
  have hAB : A≤B := (show A≤A^2 by nlinarith).trans hA2
  have hL : L^2≤B := by dsimp [B]; omega
  have sz (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hts := sz t
  have ht2 := sz (t+2)
  have ht3 := sz (t+3)
  have hbs := sz b
  have hcopy : 8*(b.size+(d+1).size+4)≤1024*B := by omega
  have hbase := strict_rational_ratio_resource_endpoint d u (t+2) input hd hP
  have hr : (strictRationalRatioRun d u (t+2) input).charge≤(2:ℕ)^132*B := hbase.2.2.2.1
  have hextra : (gaussianScanNatAdd t 2).charge+(gaussianScanNatAdd t 3).charge+
      16+4*((t+2).size+(t+3).size+(d+1).size)≤1024*B := by
    have htA := hp.2.2.1
    dsimp [gaussianScanNatAdd]
    norm_num only [show (2:ℕ).size=2 by decide,show (3:ℕ).size=2 by decide]
    omega
  have hplan : (compactRationalPointPrecision d u t).charge≤1024*B := hp.2.2.2.2.trans (Nat.mul_le_mul_left _ hAB)
  have hsource : (gaussianBinarySourceArray d b input).charge≤131072*B := by
    apply (gaussian_binary_source_array_certificate d b input).2.trans
    have hsq : (L+b+8)^2≤2*L^2+8*A^2 := by
      have hh : (L+b+8)^2≤(L+2*A)^2 := Nat.pow_le_pow_left (by omega) 2
      have hj : ((L:ℤ)+2*(A:ℤ))^2≤2*(L:ℤ)^2+8*(A:ℤ)^2 := by
        nlinarith only [sq_nonneg ((L:ℤ)-2*(A:ℤ))]
      have hn : (L+2*A)^2≤2*L^2+8*A^2 := by exact_mod_cast hj
      exact hh.trans hn
    change 8192*(L+b+8)^2≤131072*B
    nlinarith only [hsq,hA2,hL]
  have hboth : (gaussianBinarySourceArray d b input).charge+(compactRationalPointPrecision d u t).charge≤262144*B := by omega
  have hid : (compactRationalPointPrepare d u t input).charge=
      (strictRationalRatioRun d u (t+2) input).charge+
      ((gaussianScanNatAdd t 2).charge+(gaussianScanNatAdd t 3).charge+
        16+4*((t+2).size+(t+3).size+(d+1).size))+
      ((gaussianBinarySourceArray d b input).charge+(compactRationalPointPrecision d u t).charge)+
      8*(b.size+(d+1).size+4) := by
    simp only [compactRationalPointPrepare,compact_rational_point_precision_value,
      strictRationalPointPrepare,gaussianScanNatAdd]
    dsimp only [b]
    omega
  exact hid.trans_le (compact_prepare_join _ _ _ _ B hr hextra hboth hcopy)

/-- G554: bounded conversion is coupled to the unchanged original factor builder. -/
theorem compact_rational_point_prepare_certificate : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let p := compactRationalPointPrepare d u t input
  let b := t+strictRootSafeGuard u+(d+1).size+6
  let A := compactRationalPointA d u t
  let k := strictGramUniformGrid d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u+2)
  p.original=strictRationalPointPrepare d u t input ∧ p.source.value.precision=b ∧
  (∀ i : Fin (d+1), GaussianScalarBits p.source.value.coefficients[i.val] (b+1)) ∧
  (∀ z : ℂ, ‖z‖≤1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput p.source.value))).eval z-
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤
        1/(2:ℝ)^(t+strictRootSafeGuard u+5)) ∧
  p.charge≤(2:ℕ)^136*((gaussianArrayPayload input)^2+2^k*A^7) := by
  intro d u t input hd hP
  have hP1 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1 :=
    fun z hz => (hP z hz).trans (sub_le_self _ (by positivity))
  exact ⟨rfl,compact_rational_point_source_precision d u t input,
    compact_rational_point_source_bits d u t input hP1,
    compact_rational_point_source_error d u t input,compact_rational_point_prepare_charge d u t input hd hP⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
