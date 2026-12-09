import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointCorrectness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointResourcesDivision
set_option backward.isDefEq.respectTransparency false
/-! All new query groups are bounded by original parameters and point words.
The original exponent's numeric value never appears in this envelope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem query_fee_join (a b c B : ℕ)
    (ha : a≤(2:ℕ)^28*B) (hb : b≤(2:ℕ)^28*B) (hc : c≤(2:ℕ)^28*B) :
    a+b+c≤(2:ℕ)^36*B := by norm_num only [Nat.reducePow] at *; omega

/-- This kernel accepts only the two coefficient-array budgets, not intermediate work. -/
theorem compact_rational_point_query_generic (d u V : ℕ) (p : StrictRationalPointPrepared d u)
    (z : GaussianIntegerFraction) (_hV : 1≤V)
    (ha : p.input.precision≤V) (hb : p.builder.denominator.previous.output.precision≤V)
    (hp : p.precision≤V)
    (hca : ∀ i : Fin (d+1), GaussianScalarBits p.input.coefficients[i.val] V)
    (hcb : ∀ i : Fin (d+1), GaussianScalarBits p.builder.denominator.previous.output.coefficients[i.val] V) :
    (strictRationalPointQuery p z).charge≤
      (2:ℕ)^36*(d+2)^3*(V+gaussianPointWords z+16)^2 := by
  let W := V+gaussianPointWords z+8
  let U := (d+2)*(W+2)
  let B := (d+2)^3*(W+8)^2
  let a := gaussianPointArrayEval d p.input z
  let b := gaussianPointArrayEval d p.builder.denominator.previous.output z
  have hW : 1≤W := by dsimp [W]; omega
  have hVW : V≤W := by dsimp [W]; omega
  have hWU : W≤U := by dsimp [U]; nlinarith
  have hU : 1≤U := hW.trans hWU
  have hzD : z.denominator.size≤W := by dsimp [W,gaussianPointWords]; omega
  have hzn : GaussianScalarBits z.numerator W := by
    constructor <;> dsimp [W,gaussianPointWords] <;> omega
  have hxa := gaussian_point_array_resources d W p.input z hW hzD hzn
    (fun i => ⟨(hca i).1.trans hVW,(hca i).2.trans hVW⟩)
  have hxb := gaussian_point_array_resources d W p.builder.denominator.previous.output z hW hzD hzn
    (fun i => ⟨(hcb i).1.trans hVW,(hcb i).2.trans hVW⟩)
  have hDa : a.value.denominator.size≤U := hxa.1.trans (by dsimp [U]; nlinarith)
  have hDb : b.value.denominator.size≤U := hxb.1.trans (by dsimp [U]; nlinarith)
  have hf := gaussian_point_divide_resources p.precision U a.value b.value hU hDa hDb hxa.2.1 hxb.2.1
  have array_fee (q : GaussianDyadicArray d) (hprec : q.precision≤V)
      (h : (gaussianPointArrayEval d q z).charge≤(2:ℕ)^26*(d+2)^3*(q.precision+W+8)^2) :
      (gaussianPointArrayEval d q z).charge≤(2:ℕ)^28*B := by
    have harg : q.precision+W+8≤2*(W+8) := by omega
    have hsq := Nat.pow_le_pow_left harg 2
    have hm := Nat.mul_le_mul_left ((2:ℕ)^26*(d+2)^3) hsq
    apply h.trans
    dsimp only [B]
    norm_num only [Nat.reducePow] at hm ⊢
    nlinarith only [hm]
  have hfa : a.charge≤(2:ℕ)^28*B := array_fee p.input ha hxa.2.2
  have hfb : b.charge≤(2:ℕ)^28*B := array_fee p.builder.denominator.previous.output hb hxb.2.2
  have hfc : (gaussianPointDivide p.precision a.value b.value).charge≤(2:ℕ)^28*B := by
    apply hf.2.2.trans
    have harg : p.precision+U+8≤2*(d+2)*(W+8) := by dsimp [U]; nlinarith
    have hsq := Nat.pow_le_pow_left harg 2
    have hdeg : (d+2)^2≤(d+2)^3 := pow_le_pow_right₀ (by omega) (by decide)
    have hm := Nat.mul_le_mul_right ((W+8)^2) hdeg
    dsimp only [B]
    norm_num only [Nat.reducePow]
    nlinarith only [hsq,hm]
  have hid : (strictRationalPointQuery p z).charge=a.charge+b.charge+
      (gaussianPointDivide p.precision a.value b.value).charge := rfl
  exact hid.trans_le (by
    simpa only [B,W,Nat.add_assoc,Nat.mul_assoc] using query_fee_join _ _ _ B hfa hfb hfc)

/-- Original validity derives both real query arrays' budgets internally. -/
theorem compact_rational_point_operand_bounds (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := compactRationalPointPrepare d u t input
    let A := compactRationalPointA d u t
    p.source.value.precision≤64*A ∧ p.original.builder.denominator.previous.output.precision≤64*A ∧
    p.original.precision≤64*A ∧
    (∀ i : Fin (d+1), GaussianScalarBits p.source.value.coefficients[i.val] (64*A)) ∧
    (∀ i : Fin (d+1), GaussianScalarBits p.original.builder.denominator.previous.output.coefficients[i.val] (64*A)) := by
  let p := compactRationalPointPrepare d u t input
  let A := compactRationalPointA d u t
  let T := t+2+strictRootSafeGuard u+strictRootSafeGuard u
  let out := p.original.builder.denominator.previous.output
  have hh := compact_rational_point_parameter_bounds d u t
  have hA : 16≤A := hh.1
  have hs : p.source.value.precision≤A := by
    rw [compact_rational_point_source_precision]
    exact hh.2.1
  have hp : p.original.precision≤A := hh.2.2.1
  have hout : out=(strictFiniteRetainedRun d u T input).output :=
    (strict_rational_ratio_resource_endpoint d u (t+2) input hd hP).1
  have hprec : (strictFiniteRetainedRun d u T input).output.precision=
      (strictFiniteRetainedPlan d u T).value.exponent := rfl
  have hc := strict_finite_retained_plan_certificate d u T
  have hbound : (strictFiniteRetainedPlan d u T).value.exponent≤32*A := hc.2.2.2.2.2.2.2.2.1
  have ho : out.precision≤32*A := by rw [hout,hprec]; exact hbound
  have hP1 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1 :=
    fun z hz => (hP z hz).trans (sub_le_self _ (by positivity))
  obtain ⟨_Q,_hd,_hre,_him,_hnz,_hcircle,hall⟩ := strict_finite_retained_common_factor d u input hd hP
  refine ⟨hs.trans (by omega),ho.trans (by omega),hp.trans (by omega),?_,?_⟩
  · intro i
    have hi := compact_rational_point_source_bits d u t input hP1 i
    exact ⟨hi.1.trans (by omega),hi.2.trans (by omega)⟩
  · intro i
    change GaussianScalarBits out.coefficients[i.val] (64*A)
    have h : GaussianScalarBits out.coefficients[i.val] (out.precision+2) := by
      rw [hout]
      exact (hall T).2.2 i
    exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩

/-- G556: all actual query fees depend only on original parameters and point words. -/
theorem compact_rational_point_query_resources : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∀ z : GaussianIntegerFraction,
    (compactRationalPointQuery (compactRationalPointPrepare d u t input) z).charge≤
      (2:ℕ)^60*(d+2)^3*(compactRationalPointA d u t+gaussianPointWords z+16)^2 := by
  intro d u t input hd hP z
  let p := compactRationalPointPrepare d u t input
  let A := compactRationalPointA d u t
  let core : StrictRationalPointPrepared d u := {p.original with input := p.source.value}
  have h := compact_rational_point_operand_bounds d u t input hd hP
  have hA : 16≤A := (compact_rational_point_parameter_bounds d u t).1
  have hf := compact_rational_point_query_generic d u (64*A) core z (by omega)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  apply hf.trans
  have harg : 64*A+gaussianPointWords z+16≤64*(A+gaussianPointWords z+16) := by omega
  have hsq := Nat.pow_le_pow_left harg 2
  have hm := Nat.mul_le_mul_left ((2:ℕ)^36*(d+2)^3) hsq
  norm_num only [Nat.reducePow] at hm ⊢
  nlinarith only [hm,Nat.zero_le ((d+2)^3*(A+gaussianPointWords z+16)^2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
