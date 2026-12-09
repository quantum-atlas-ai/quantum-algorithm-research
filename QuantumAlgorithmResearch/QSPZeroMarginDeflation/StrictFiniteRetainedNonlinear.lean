import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedFFT
set_option backward.isDefEq.respectTransparency false
/-! Discrete bounds for this zero-floor program's own live logarithms.
The input upper cap comes from the actual binary subtraction, not from a
positive-floor producer or an assumed intermediate work certificate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- The clamped natural input to the actual logarithm cannot exceed its DC. -/
theorem strict_retained_defect_log_size (a : ℕ) (x : GaussianDyadicScalar) :
    (strictFiniteDefect a x).toNat.size ≤ 2*a+1 := by
  have hi : strictFiniteDefect a x ≤ (2:ℤ)^(2*a) := by
    dsimp only [strictFiniteDefect]
    nlinarith [mul_self_nonneg x.1,mul_self_nonneg x.2]
  have hn : (strictFiniteDefect a x).toNat ≤ (2:ℕ)^(2*a) := by
    have h := Int.toNat_le_toNat hi
    have hpow : ((2:ℤ)^(2*a)).toNat = (2:ℕ)^(2*a) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.toNat_natCast ((2:ℕ)^(2*a))
    exact h.trans_eq hpow
  exact (Nat.size_le_size hn).trans_eq (by simp [Nat.size_pow])

/-- A complete scalar log work bound, with only a raw input-size premise. -/
theorem strict_retained_log_work (A a b v : ℕ) (hA : 16≤A)
    (ha : a≤32*A) (hb : b≤32*A) (hv : v.size≤2*a+1) :
    gaussianLogTerms (2*a) v (b+2) ≤ 256*A ∧
      GaussianLogWorkBounded (2*a) v b ((2:ℕ)^20*A^2) := by
  let M := 2*a+1
  let n := b+4+(M+2*a+1).size
  have hM : M≤65*A := by dsimp [M]; omega
  have he : 2*a≤64*A := by omega
  have hsz : (M+2*a+1).size ≤ 130*A := by
    have h : (M+2*a+1).size ≤ M+2*a+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hn : n+2≤256*A := by dsimp [n]; omega
  have hns : (n+2).size≤256*A :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have h1 : M+(n+2).size+3≤322*A := by omega
  have h2 : (n+2).size+4≤257*A := by omega
  have h3 : b+(M+2*a+1).size+M+4≤228*A := by omega
  have hm1 := Nat.mul_le_mul hn h1
  have hm2 := Nat.mul_le_mul hn h2
  have hw : gaussianIntegerLogBits (2*a) v b ≤ (2:ℕ)^20*A^2 := by
    apply (gaussian_integer_log_budget_le (2*a) v b M hv).trans
    change (n+2)*(M+(n+2).size+3)+(n+2)*((n+2).size+4)+b+(M+2*a+1).size+M+4 ≤ _
    have hself : A≤A^2 := by nlinarith
    norm_num only [Nat.reducePow]
    nlinarith only [hm1,hm2,h3,hself]
  have ht := gaussian_log_cutoff_le (2*a) v b M hv
  have hwork := gaussian_integer_log_work_bits (2*a) v b
  refine ⟨by change gaussianLogTerms (2*a) v (b+2)≤n at ht; omega,?_⟩
  exact ⟨fun i hi z hz => (hwork.1 i hi z hz).trans hw,
    fun i hi z hz => (hwork.2.1 i hi z hz).trans hw,
    fun z hz => (hwork.2.2 z hz).trans hw⟩

/-- The retained scalar records and the charged array are the same invocations. -/
theorem strict_retained_log_array_previous (e b m : ℕ) (us : Vector ℕ m) :
    (strictFiniteRetainedLogArray e b us).2.previous = gaussianScanLogArray e b us := by
  have h : (strictFiniteRetainedLogArray e b us).2 = gaussianLogArrayLive e b us := rfl
  rw [h,gaussian_log_array_live_previous]

/-- Full live-log vector fee at the actual zero-floor exponent, with derived work. -/
theorem strict_retained_log_array_fee (A a b k : ℕ) (us : Vector ℕ (2^k))
    (hA : 16≤A) (ha : a≤32*A) (hb : b≤32*A) (hk : k≤A)
    (hv : ∀ j : Fin (2^k), us[j.val].size≤2*a+1) :
    (strictFiniteRetainedLogArray (2*a) b us).2.previous.charge ≤
      (2:ℕ)^72*2^k*A^5 := by
  let W := (2:ℕ)^20*A^2
  have hself : A≤A^2 := by nlinarith
  have hW : 64*A≤W := by dsimp [W]; nlinarith
  have he : (2*a).size≤W :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hb' : b.size≤W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hn : ((2:ℕ)^k).size=k+1 := by simp [Nat.size_pow]
  have hm : ((2:ℕ)^k).size≤W := by rw [hn]; omega
  have hw (j : Fin (2^k)) := strict_retained_log_work A a b us[j.val] hA ha hb (hv j)
  rw [strict_retained_log_array_previous]
  apply (gaussian_scan_log_array_charge (2*a) b (2^k) (256*A) W us he hb' hm hw).trans
  have hN : 2^k+1≤2*(2:ℕ)^k := by
    have hp : 0<(2:ℕ)^k := by positivity
    omega
  have hT : 256*A+1≤512*A := by omega
  have hW' : W+16≤(2:ℕ)^21*A^2 := by dsimp [W]; nlinarith
  calc
    _ ≤ 262144*(2*(2:ℕ)^k)*(512*A)*(((2:ℕ)^21*A^2)^2) := by gcongr
    _ ≤ (2:ℕ)^72*2^k*A^5 := by norm_num; ring_nf; omega


/-- A proof-side view of exactly the integer inputs supplied by the new run. -/
def strictRetainedLogInputs (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :
    Vector ℕ (2^p.k) :=
  let source := gaussianBinarySourceArray d p.first input
  let table := gaussianTableExpStorage p.first p.k
  let padding := gaussianBoundaryPad d (2^p.k) source.values
  let first := gaussianFFTPrimitiveLivePositive ((2:ℕ)^p.first) p.k table.previous.previous.previous padding.values
  let defectRuns := first.previous.previous.binary.run.values.map
    (gaussianDefectCoreLive 1 ((2:ℤ)^(p.first+p.first)))
  let defects := defectRuns.map (fun x => x.previous)
  let copies := defects.map (fun x => gaussianScanIntToNat x.value)
  copies.map (fun x => x.value)

theorem strict_retained_log_inputs_size (d : ℕ) (p : GaussianParameterValues)
    (input : GaussianDyadicArray d) :
    ∀ j : Fin (2^p.k), (strictRetainedLogInputs d p input)[j.val].size≤2*p.first+1 := by
  intro j
  dsimp only [strictRetainedLogInputs]
  simp only [Vector.getElem_map,gaussianScanIntToNat,gaussian_defect_live_previous]
  rw [show p.first+p.first=2*p.first by omega,(strict_finite_defect_value p.first _).1]
  exact strict_retained_defect_log_size _ _

/-- One of G508's six actual groups, derived without any input work premise. -/
theorem strict_retained_actual_log_fee (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).ledger.logCharge ≤
      (2:ℕ)^72*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^5 := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have h := strict_finite_retained_plan_certificate d u t
  have ha : p.first≤32*A := h.2.2.2.2.1
  have hb : p.log≤32*A := h.2.2.2.2.2.1
  have hk : p.k≤A := by
    have he := congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
    change p.k=strictGramUniformGrid d u (t+2) at he
    dsimp [A,strictFiniteRetainedA]
    omega
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  change (strictFiniteRetainedLogArray (p.first+p.first) p.log
    (strictRetainedLogInputs d p input)).2.previous.charge ≤ _
  rw [show p.first+p.first=2*p.first by omega]
  have hf := strict_retained_log_array_fee A p.first p.log p.k
    (strictRetainedLogInputs d p input) hA ha hb hk (strict_retained_log_inputs_size d p input)
  apply hf.trans
  have he : p.k=strictGramUniformGrid d u (t+2) :=
    congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  rw [he]


private theorem retained_reference_half_real (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let k := strictGramUniformGrid d u (t+2)
    let v := t+(d+1).size+4
    let P := gaussianOptimizedPrecisions k u v
    let r := strictFiniteFourierRun d k u v (gaussianArrayInput input)
    ∀ j : Fin (2^k), |(gaussianScalarDecode P.half r.half.third.values[j.val]).re|≤((u+2:ℕ):ℝ) := by
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let P := gaussianOptimizedPrecisions k u v
  let w := P.last+2*(u+1)+3
  have hg := strict_gram_uniform_grid_size d u (t+2)
  have hfit : d+1≤2^k := by
    have hf := hg.2.1
    change 2*d<2^k at hf
    omega
  dsimp only
  intro j
  have he := strict_finite_half_error d k u w (gaussianArrayInput input) hfit hP j
  have hsmall : 1/(2:ℝ)^w≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hreal := gaussian_real_abs_transfer _ _ ((u:ℝ)+1) 1
    (strict_finite_half_real_bound d k u (gaussianDyadicDecode (gaussianArrayInput input)) hP j) (he.trans hsmall)
  exact hreal.trans (by push_cast; linarith)

private def retainedHalfBudget (d k u A : ℕ) (r : StrictFiniteFourierRun d k) : Prop :=
  ∀ j : Fin (2^k), |(gaussianScalarDecode r.precisions.half r.half.third.values[j.val]).re|≤((u+2:ℕ):ℝ) ∧
    GaussianScalarBits r.half.third.values[j.val] (128*A)

private theorem retained_half_budget_transport (d k l u A : ℕ)
    (r : StrictFiniteFourierRun d k) (s : StrictFiniteFourierRun d l) (hk : k=l)
    (h : HEq r s) (hs : retainedHalfBudget d l u A s) : retainedHalfBudget d k u A r := by
  subst l
  have he := eq_of_heq h
  simpa only [he] using hs

/-- Actual same-run half data supplies both real and imaginary work premises. -/
theorem strict_retained_actual_half_budget (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := strictFiniteRetainedRun d u t input
    ∀ j : Fin (2^(strictFiniteRetainedPlan d u t).value.k),
      |(gaussianScalarDecode r.previous.precisions.half r.previous.half.third.values[j.val]).re|≤((u+2:ℕ):ℝ) ∧
      GaussianScalarBits r.previous.half.third.values[j.val] (128*strictFiniteRetainedA d u t) := by
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let s := strictFiniteFourierRun d k u v (gaussianArrayInput input)
  have hs : retainedHalfBudget d k u (strictFiniteRetainedA d u t) s := by
    intro j
    exact ⟨retained_reference_half_real d u t input hP j,
      strict_retained_reference_half_bits d u t input hd hP j⟩
  have hk : (strictFiniteRetainedPlan d u t).value.k=k :=
    congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  exact retained_half_budget_transport d _ k u _ _ s hk
    (strict_finite_retained_core_erasure d u t input) hs

def strictRetainedSplitFees (a B b : ℕ) (x : GaussianDyadicScalar) : ℕ :=
  let control := (gaussianExpLiveSplitCore a x B b).previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  exp.previous.charge+exp.extraCharge+pi.piCharge+reduction.reductionCharge+
    assembly.assemblyCharge+control.setupCharge

theorem strict_retained_split_scalar_fee (A a B b : ℕ) (x : GaussianDyadicScalar)
    (hA : 16≤A) (ha : a≤32*A) (hb : b≤32*A) (hB : B≤A)
    (hx : GaussianScalarBits x (128*A)) (hreal : |(gaussianScalarDecode a x).re|≤(B:ℝ)) :
    strictRetainedSplitFees a B b x ≤ (2:ℕ)^115*A^7 := by
  let p := gaussianSplitPrecision B b
  let T := gaussianSplitExpLoopSteps B b
  let W := (2:ℕ)^40*A^3
  have hS : gaussianSplitSize a B b x≤256*A := by
    dsimp only [gaussianSplitSize]
    have hi := hx.2
    omega
  have hp : p≤64*A := by dsimp [p,gaussianSplitPrecision]; omega
  have hT : T≤512*A := by
    have hh := gaussian_split_exp_loop_steps_bound B b
    change T≤2*b+16*B+128 at hh
    omega
  have hw : GaussianSplitAllWorkBounded a x B b W := by
    apply gaussian_split_all_work_mono a B b _ W x (gaussian_split_all_work_bits a B b x hreal)
    calc
      _ ≤ 65536*(256*A)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 3)
      _ = _ := by dsimp [W]; ring
  have h13 : A≤A^3 := by simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1≤A) (show (1:ℕ)≤3 by decide)
  have h37 : A^3≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have h57 : A^5≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have h67 : A^6≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hU : W+16≤(2:ℕ)^41*A^3 := by dsimp [W]; nlinarith only [hA,h13]
  have hC : W+T+p+x.2.natAbs.size+64≤(2:ℕ)^41*A^3 := by
    have hi := hx.2
    dsimp only [W]
    norm_num only [Nat.reducePow]
    nlinarith only [hA,h13,hT,hp,hi]
  have hP : p+x.2.natAbs.size+10≤256*A := by have hi := hx.2; omega
  have hR : a+p+x.2.natAbs.size+80≤256*A := by have hi := hx.2; omega
  have expBound := (gaussian_extended_split_certificate a B b x).2 W hw
  have asmBound := (gaussian_assembly_split_certificate a B b x).2 W hw
  have piBound := (gaussian_pi_split_certificate a B b x).2.2
  have redBound := (gaussian_reduction_split_certificate a B b x).2
  have ctlBound := (gaussian_controlled_split_certificate a B b x).2 W hw
  have he : (gaussianExtendedSplitCore a x B b).previous.charge+
      (gaussianExtendedSplitCore a x B b).extraCharge ≤ (2:ℕ)^113*A^7 := by
    apply expBound.trans
    calc
      _ ≤ 4194304*(512*A)*(((2:ℕ)^41*A^3)^2) := by gcongr
      _ = _ := by norm_num; ring
  have haa : (gaussianAssemblySplitCore a x B b).assemblyCharge≤(2:ℕ)^106*A^7 := by
    apply asmBound.trans
    calc
      _ ≤ 16777216*(((2:ℕ)^41*A^3)^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 2)
      _ = (2:ℕ)^106*A^6 := by norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h67
  have hpi : (gaussianPiSplitCore a x B b).piCharge≤(2:ℕ)^70*A^7 := by
    apply piBound.trans
    calc
      _ ≤ (2:ℕ)^30*(256*A)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 5)
      _ = (2:ℕ)^70*A^5 := by norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h57
  have hred : (gaussianReductionSplitCore a x B b).reductionCharge≤(2:ℕ)^80*A^7 := by
    apply redBound.trans
    calc
      _ ≤ (2:ℕ)^40*(256*A)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 5)
      _ = (2:ℕ)^80*A^5 := by norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h57
  have hctl : (gaussianControlledSplitCore a x B b).setupCharge≤(2:ℕ)^59*A^7 := by
    apply ctlBound.trans
    calc
      _ ≤ 262144*((2:ℕ)^41*A^3) := Nat.mul_le_mul_left _ hC
      _ = (2:ℕ)^59*A^3 := by norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h37
  dsimp only [strictRetainedSplitFees]
  rw [gaussian_exp_live_split_previous,gaussian_controlled_split_previous,
    gaussian_assembly_split_previous,gaussian_reduction_split_previous,gaussian_pi_split_previous]
  norm_num only [Nat.reducePow] at he haa hpi hred hctl ⊢
  omega

def strictRetainedSplitArrayFees (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) : ℕ :=
  let control := (gaussianExpLiveSplitArray a B b xs).previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  exp.previous.charge+exp.extraCharge+pi.piCharge+reduction.reductionCharge+
    assembly.assemblyCharge+control.setupCharge

private theorem retained_live_split_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianExpLiveSplitCore a x B b).previous.previous.previous.previous.previous.previous.value.value =
      gaussianSplitExp a x B b := by
  rw [gaussian_exp_live_split_previous,gaussian_controlled_split_previous,
    gaussian_assembly_split_previous,gaussian_reduction_split_previous,
    gaussian_pi_split_previous,gaussian_extended_split_previous,
    gaussian_loop_scan_split_core_value,gaussian_optimized_split_core_value]

private def retainedSplitCopy (a B b j : ℕ) (x : GaussianDyadicScalar) : ℕ :=
  let y := gaussianSplitExp a x B b
  8*(j.size+a.size+B.size+b.size+x.1.natAbs.size+x.2.natAbs.size+
    y.1.natAbs.size+y.2.natAbs.size+8)

private theorem retained_split_array_sum (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m) :
    strictRetainedSplitArrayFees a B b xs = a.size+B.size+b.size+m.size+8+
      ∑ j : Fin m, (strictRetainedSplitFees a B b xs[j.val]+retainedSplitCopy a B b j.val xs[j.val]) := by
  dsimp only [strictRetainedSplitArrayFees,gaussianExpLiveSplitArray]
  simp only [Vector.getElem_map,retained_live_split_value,Finset.sum_add_distrib,
    strictRetainedSplitFees,retainedSplitCopy]
  omega

theorem strict_retained_split_array_fee (A a B b k : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hA : 16≤A) (ha : a≤32*A) (hb : b≤32*A) (hB : B≤A) (hk : k≤A)
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] (128*A))
    (hreal : ∀ j : Fin (2^k), |(gaussianScalarDecode a xs[j.val]).re|≤(B:ℝ)) :
    strictRetainedSplitArrayFees a B b xs ≤ (2:ℕ)^117*2^k*A^7 := by
  have hA7 : A≤A^7 := by simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1≤A) (show (1:ℕ)≤7 by decide)
  have hpoint (j : Fin (2^k)) :
      strictRetainedSplitFees a B b xs[j.val]+retainedSplitCopy a B b j.val xs[j.val] ≤ (2:ℕ)^116*A^7 := by
    have hs := strict_retained_split_scalar_fee A a B b xs[j.val] hA ha hb hB (hx j) (hreal j)
    have hout := gaussian_split_exp_output_bits a B b xs[j.val] (hreal j)
    have hj : j.val.size≤k := Nat.size_le.mpr j.isLt
    have has : a.size≤a := Nat.size_le.mpr Nat.lt_two_pow_self
    have hbs : b.size≤b := Nat.size_le.mpr Nat.lt_two_pow_self
    have hBs : B.size≤B := Nat.size_le.mpr Nat.lt_two_pow_self
    have hc : retainedSplitCopy a B b j.val xs[j.val]≤4096*A := by
      have h1 := (hx j).1
      have h2 := (hx j).2
      have h3 := hout.1
      have h4 := hout.2
      dsimp only [retainedSplitCopy]
      omega
    norm_num only [Nat.reducePow] at hs ⊢
    omega
  have hsum : (∑ j : Fin (2^k), (strictRetainedSplitFees a B b xs[j.val]+retainedSplitCopy a B b j.val xs[j.val])) ≤
      (2:ℕ)^116*2^k*A^7 := by
    calc
      _ ≤ ∑ _j : Fin (2^k), (2:ℕ)^116*A^7 := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring
  have hN : 1≤(2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsz : ((2:ℕ)^k).size=k+1 := by simp [Nat.size_pow]
  have has : a.size≤a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbs : b.size≤b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hBs : B.size≤B := Nat.size_le.mpr Nat.lt_two_pow_self
  have hhead : a.size+B.size+b.size+((2:ℕ)^k).size+8≤67*A := by rw [hsz]; omega
  have hNA : A≤2^k*A^7 := hA7.trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [retained_split_array_sum]
  norm_num only [Nat.reducePow] at hsum ⊢
  nlinarith only [hsum,hhead,hNA]


/-- The actual new program's split-exp and full phase-algebra groups together. -/
theorem strict_retained_actual_split_algebra_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := strictFiniteRetainedRun d u t input
    r.ledger.splitExpCharge+r.ledger.algebraCharge ≤
      (2:ℕ)^118*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^7 := by
  let r := strictFiniteRetainedRun d u t input
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  let xs := r.previous.half.third.values
  have h := strict_finite_retained_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hk : p.k=strictGramUniformGrid d u (t+2) :=
    congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  have hs : p.s=u := congrArg GaussianParameterValues.s (strict_finite_retained_plan_value d u t)
  have hkA : p.k≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hB : p.s+2≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hh := strict_retained_actual_half_budget d u t input hd hP
  have hhalfPrecision : r.previous.precisions.half = p.half := rfl
  have hreal (j : Fin (2^p.k)) : |(gaussianScalarDecode p.half xs[j.val]).re|≤((p.s+2:ℕ):ℝ) := by
    rw [←hhalfPrecision,hs]
    simpa only [xs,r] using (hh j).1
  have hwords (j : Fin (2^p.k)) : GaussianScalarBits xs[j.val] (128*A) := (hh j).2
  have hf := strict_retained_split_array_fee A p.half (p.s+2) p.last p.k xs
    hA h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hB hkA hwords hreal
  have hp1 := (strict_retained_generated_table_fees A p.first p.k hA h.2.2.2.2.1 hkA).2
  have hp2 := (strict_retained_generated_table_fees A p.log p.k hA h.2.2.2.2.2.1 hkA).2
  have hp3 := (strict_retained_generated_table_fees A p.half p.k hA h.2.2.2.2.2.2.1 hkA).2
  have hp4 := (strict_retained_generated_table_fees A p.last p.k hA h.2.2.2.2.2.2.2.1 hkA).2
  have heq : r.ledger.splitExpCharge+r.ledger.algebraCharge = strictRetainedSplitArrayFees p.half (p.s+2) p.last xs+
      ((gaussianTableExpStorage p.first p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.log p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.half p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.last p.k).previous.previous.piCharge) := by
    dsimp only [r,p,xs,strictFiniteRetainedRun,strictRetainedSplitArrayFees,gaussianScanNatAdd]
    omega
  have hpi : (gaussianTableExpStorage p.first p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.log p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.half p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.last p.k).previous.previous.piCharge ≤ (2:ℕ)^62*A^5 := by
    norm_num only [Nat.reducePow] at hp1 hp2 hp3 hp4 ⊢
    omega
  have hN : 1≤(2:ℕ)^p.k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h57 : A^5≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hNA : A^5≤2^p.k*A^7 := h57.trans (Nat.le_mul_of_pos_left _ (by omega))
  dsimp only
  rw [heq]
  have ht : strictRetainedSplitArrayFees p.half (p.s+2) p.last xs+
      ((gaussianTableExpStorage p.first p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.log p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.half p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.last p.k).previous.previous.piCharge) ≤ (2:ℕ)^118*2^p.k*A^7 := by
    norm_num only [Nat.reducePow] at hf hpi ⊢
    nlinarith only [hf,hpi,hNA]
  exact ht.trans_eq (by rw [hk])

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
