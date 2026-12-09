import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedNonlinear
set_option backward.isDefEq.respectTransparency false
/-! Exact proof-side views of the numerical children of the frozen producer.
These definitions do not run as a second data/fee supplier in production. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def strictRetainedPadding (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianBoundaryPad d (2^p.k) (gaussianBinarySourceArray d p.first input).values

def strictRetainedFirst (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianFFTPrimitiveLivePositive ((2:ℕ)^p.first) p.k
    (gaussianTableExpStorage p.first p.k).previous.previous.previous (strictRetainedPadding d p input).values

def strictRetainedLogs (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  strictFiniteRetainedLogArray (p.first+p.first) p.log (strictRetainedLogInputs d p input)

def strictRetainedSecond (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianFFTPrimitiveLive ((2:ℕ)^p.log) p.k
    (gaussianTableExpStorage p.log p.k).previous.previous.previous (strictRetainedLogs d p input).2.previous.values

def strictRetainedBins (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianBinaryHalfBins p.k (strictRetainedSecond d p input).previous.previous.binary.run.values

def strictRetainedThird (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianFFTPrimitiveLivePositive ((2:ℕ)^p.half) p.k
    (gaussianTableExpStorage p.half p.k).previous.previous.previous (strictRetainedBins d p input).values

def strictRetainedSamples (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianExpLiveSplitArray p.half (p.s+2) p.last (strictRetainedThird d p input).previous.previous.binary.run.values

def strictRetainedFourth (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianFFTPrimitiveLive ((2:ℕ)^p.last) p.k
    (gaussianTableExpStorage p.last p.k).previous.previous.previous
    (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values

/-- First input words derive from the original polynomial, including padded zeros. -/
theorem strict_retained_padding_bits (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1) :
    ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (p.first+1) := by
  intro j
  simp only [strictRetainedPadding,gaussian_boundary_pad_values,gaussian_binary_source_array_value,Vector.getElem_ofFn]
  split_ifs with h
  · change GaussianScalarBits (gaussianShortShiftReencode (gaussianArrayInput input) p.first ⟨j.val,h⟩) (p.first+1)
    rw [gaussian_short_shift_reencode_eq,gaussian_shift_reencode_eq]
    have hb := gaussian_reencode_numerator_bound d p.first (gaussianArrayInput input) hP ⟨j.val,h⟩
    have hs : ((2:ℕ)^p.first).size=p.first+1 := by simp [Nat.size_pow]
    exact ⟨(Nat.size_le_size hb.1).trans_eq hs,(Nat.size_le_size hb.2).trans_eq hs⟩
  · exact ⟨by simp,by simp⟩

private def retainedLogWords (d k u : ℕ) (r : StrictFiniteFourierRun d k) : Prop :=
  ∀ j : Fin (2^k), GaussianScalarBits r.half.logRun.values[j.val] (r.precisions.log+u+3)

private theorem retained_log_words_transport (d k l u : ℕ)
    (r : StrictFiniteFourierRun d k) (s : StrictFiniteFourierRun d l) (hk : k=l)
    (h : HEq r s) (hs : retainedLogWords d l u s) : retainedLogWords d k u r := by
  subst l
  have he := eq_of_heq h
  simpa only [he] using hs

/-- The second transform consumes these exact live-log records. -/
theorem strict_retained_actual_log_words (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (p.log+u+3) := by
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let P := gaussianOptimizedPrecisions k u v
  let s := strictFiniteFourierRun d k u v (gaussianArrayInput input)
  have hc := strict_finite_selected_log_certificate d u (t+2) P.log (gaussianArrayInput input) hd hP
  have hs : retainedLogWords d k u s := by
    intro j
    let x := (strictFiniteLogRun d k u P.log (gaussianArrayInput input)).values[j.val]
    have hn : ‖gaussianScalarDecode P.log x‖≤((u+3:ℕ):ℝ) := by
      simpa only [x,k,strictFiniteSelectedLogRun,Nat.cast_add,Nat.cast_ofNat] using (hc.2 j).2.2
    have hr := gaussian_scalar_numerator_bound P.log (u+3) x hn
    have hpow : (2:ℕ)^P.log*(u+3)<2^(P.log+u+3) := by
      calc
        _ < 2^P.log*2^(u+3) := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
        _ = _ := by simp only [← pow_add,Nat.add_assoc]
    exact ⟨Nat.size_le.mpr (hr.1.trans_lt hpow),Nat.size_le.mpr (hr.2.trans_lt hpow)⟩
  have hk : (strictFiniteRetainedPlan d u t).value.k=k :=
    congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  exact retained_log_words_transport d _ k u _ s hk (strict_finite_retained_core_erasure d u t input) hs

private theorem retained_zero_defect_charge (a W : ℕ) (x : GaussianDyadicScalar)
    (hw : ∀ z ∈ gaussianDefectWork a 0 x, z.natAbs.size≤W) :
    (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) x).charge≤1024*(W+2)^2 := by
  have hx1 := hw x.1 (by simp [gaussianDefectWork])
  have hx2 := hw x.2 (by simp [gaussianDefectWork])
  have hsq1 := hw (x.1*x.1) (by simp [gaussianDefectWork])
  have hsq2 := hw (x.2*x.2) (by simp [gaussianDefectWork])
  have hsum := hw (x.1*x.1+x.2*x.2) (by simp [gaussianDefectWork])
  have hdc := hw ((2:ℤ)^(2*a)) (by simp [gaussianDefectWork])
  have hone : (1:ℤ).natAbs.size≤W := by
    have h := hw ((2:ℤ)^0) (by simp [gaussianDefectWork])
    simpa only [pow_zero] using h
  have hout : (((2:ℤ)^(2*a))-(x.1*x.1+x.2*x.2)).natAbs.size≤W+1 := by
    apply Nat.size_le.mpr
    have h1 := Nat.size_le.mp hdc
    have h2 := Nat.size_le.mp hsum
    have h3 := Int.natAbs_sub_le ((2:ℤ)^(2*a)) (x.1*x.1+x.2*x.2)
    rw [pow_succ]
    omega
  have mulfee (u v : ℤ) (hu : u.natAbs.size≤W) (hv : v.natAbs.size≤W) :
      (gaussianSignedMul u v).charge≤256*(W+1)^2 := by
    apply (gaussian_signed_mul_certificate u v).2.2.trans
    have hh := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : u.natAbs.size+v.natAbs.size+2≤2*(W+1)) 2)
    nlinarith only [hh]
  have hf1 := mulfee x.1 x.1 hx1 hx1
  have hf2 := mulfee x.2 x.2 hx2 hx2
  have hf3 := mulfee 1 (x.1*x.1+x.2*x.2) hone hsum
  dsimp only [gaussianBinaryDefectCore]
  simp only [(gaussian_signed_mul_certificate _ _).1,one_mul]
  have hm1 := max_le hsq1 hsq2
  have hm2 := max_le hdc hsum
  nlinarith only [hf1,hf2,hf3,hout,hm1,hm2]

theorem strict_retained_zero_defect_fee (a H : ℕ) (x : GaussianDyadicScalar)
    (hx : GaussianScalarBits x H) :
    (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) x).charge≤1024*(2*a+4*H+5)^2 := by
  have hpow : (2:ℕ)^H≤2^(a+2*H) := pow_le_pow_right₀ (by decide) (by omega)
  have hr : GaussianScalarBound x (2^(a+2*H)) :=
    ⟨(Nat.size_le.mp hx.1).le.trans hpow,(Nat.size_le.mp hx.2).le.trans hpow⟩
  have hw := gaussian_defect_integer_bits a H 0 x hr
  simpa only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] using retained_zero_defect_charge a (2*a+4*H+3) x hw

theorem strict_retained_live_samples_bits (a B b k : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hr : ∀ j : Fin (2^k), |(gaussianScalarDecode a xs[j.val]).re|≤(B:ℝ)) :
    ∀ j : Fin (2^k), GaussianScalarBits
      (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous.values[j.val] (b+2*B+3) := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous,
    gaussian_pi_split_array_previous,gaussian_extended_split_array_previous,gaussian_loop_scan_split_array_values]
  simp only [Vector.getElem_map,gaussian_optimized_split_core_value]
  intro j
  exact gaussian_split_exp_output_bits a B b xs[j.val] (hr j)

/-- All four actual inputs, including the live exponentials, derive their words. -/
theorem strict_retained_actual_fft_inputs (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    let A := strictFiniteRetainedA d u t
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedBins d p input).values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits
      (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values[j.val] (128*A)) := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have h := strict_finite_retained_plan_certificate d u t
  have ha : p.first≤32*A := h.2.2.2.2.1
  have hq : p.log≤32*A := h.2.2.2.2.2.1
  have hc : p.half≤32*A := h.2.2.2.2.2.2.1
  have hb : p.last≤32*A := h.2.2.2.2.2.2.2.1
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hk : p.k≤A := by
    have he := congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
    change p.k=strictGramUniformGrid d u (t+2) at he
    dsimp [A,strictFiniteRetainedA]
    omega
  have hu : u≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hs : p.s=u := congrArg GaussianParameterValues.s (strict_finite_retained_plan_value d u t)
  have hP1 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1 := by
    intro z hz
    exact (hP z hz).trans (sub_le_self _ (by positivity))
  have h1 := strict_retained_padding_bits d p input hP1
  have h2 := strict_retained_actual_log_words d u t input hd hP
  have hsnd := (strict_retained_fft_output_bits p.log p.k (p.log+u+3)
    (strictRetainedLogs d p input).2.previous.values h2).2
  have hbins := strict_retained_half_bins_bits p.k (p.log+2*p.k+(p.log+u+3)+3)
    (strictRetainedSecond d p input).previous.previous.binary.run.values hsnd
  have h3 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedBins d p input).values[j.val]
      (p.log+2*p.k+(p.log+u+3)+3+1) := by
    simpa only [strictRetainedBins,gaussian_binary_half_value] using hbins
  have hr := strict_retained_actual_half_budget d u t input hd hP
  have hhalfPrecision : (strictFiniteRetainedRun d u t input).previous.precisions.half = p.half := rfl
  have hthird : (strictFiniteRetainedRun d u t input).previous.half.third.values =
      (strictRetainedThird d p input).previous.previous.binary.run.values := rfl
  have hreal (j : Fin (2^p.k)) : |(gaussianScalarDecode p.half
      (strictRetainedThird d p input).previous.previous.binary.run.values[j.val]).re|≤((p.s+2:ℕ):ℝ) := by
    simpa only [hhalfPrecision,hthird,hs] using (hr j).1
  have h4 := strict_retained_live_samples_bits p.half (p.s+2) p.last p.k
    (strictRetainedThird d p input).previous.previous.binary.run.values hreal
  have hbound1 : p.first+1≤128*A := by omega
  have hbound2 : p.log+u+3≤128*A := by omega
  have hbound3 : p.log+2*p.k+(p.log+u+3)+3+1≤128*A := by omega
  have hbound4 : p.last+2*(p.s+2)+3≤128*A := by omega
  refine ⟨fun j => ⟨(h1 j).1.trans hbound1,(h1 j).2.trans hbound1⟩,
    fun j => ⟨(h2 j).1.trans hbound2,(h2 j).2.trans hbound2⟩,
    fun j => ⟨(h3 j).1.trans hbound3,(h3 j).2.trans hbound3⟩,
    fun j => ⟨(h4 j).1.trans hbound4,(h4 j).2.trans hbound4⟩⟩


/-- Whole recursive work and both local fees are charged in each same-run FFT. -/
theorem strict_retained_actual_fft_fee (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    let f := strictRetainedFirst d p input
    let s := strictRetainedSecond d p input
    let q := strictRetainedThird d p input
    let l := strictRetainedFourth d p input
    f.previous.previous.binary.charge+s.previous.previous.binary.charge+q.previous.previous.binary.charge+l.previous.previous.binary.charge+
    (f.previous.previous.controlCharge+s.previous.previous.controlCharge+q.previous.previous.controlCharge+l.previous.previous.controlCharge) ≤
      (2:ℕ)^34*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^3 := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have h := strict_finite_retained_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hk : p.k=strictGramUniformGrid d u (t+2) := congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  have hkA : p.k≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hi := strict_retained_actual_fft_inputs d u t input hd hP
  have h1 := (strict_retained_live_fft_coarse_fee A p.first p.k (128*A) (strictRetainedPadding d p input).values
    hA h.2.2.2.2.1 hkA (by rfl) hi.1).1
  have h2 := (strict_retained_live_fft_coarse_fee A p.log p.k (128*A) (strictRetainedLogs d p input).2.previous.values
    hA h.2.2.2.2.2.1 hkA (by rfl) hi.2.1).2
  have h3 := (strict_retained_live_fft_coarse_fee A p.half p.k (128*A) (strictRetainedBins d p input).values
    hA h.2.2.2.2.2.2.1 hkA (by rfl) hi.2.2.1).1
  have h4 := (strict_retained_live_fft_coarse_fee A p.last p.k (128*A)
    (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values
    hA h.2.2.2.2.2.2.2.1 hkA (by rfl) hi.2.2.2).2
  change (strictRetainedFirst d p input).previous.previous.binary.charge+
    (strictRetainedSecond d p input).previous.previous.binary.charge+
    (strictRetainedThird d p input).previous.previous.binary.charge+
    (strictRetainedFourth d p input).previous.previous.binary.charge+
    ((strictRetainedFirst d p input).previous.previous.controlCharge+
     (strictRetainedSecond d p input).previous.previous.controlCharge+
     (strictRetainedThird d p input).previous.previous.controlCharge+
     (strictRetainedFourth d p input).previous.previous.controlCharge) ≤ _
  have ht : (strictRetainedFirst d p input).previous.previous.binary.charge+
    (strictRetainedSecond d p input).previous.previous.binary.charge+
    (strictRetainedThird d p input).previous.previous.binary.charge+
    (strictRetainedFourth d p input).previous.previous.binary.charge+
    ((strictRetainedFirst d p input).previous.previous.controlCharge+
     (strictRetainedSecond d p input).previous.previous.controlCharge+
     (strictRetainedThird d p input).previous.previous.controlCharge+
     (strictRetainedFourth d p input).previous.previous.controlCharge) ≤ (2:ℕ)^34*2^p.k*A^3 := by
    change (strictRetainedFirst d p input).previous.previous.binary.charge+(strictRetainedFirst d p input).previous.previous.controlCharge≤_ at h1
    change (strictRetainedSecond d p input).previous.previous.binary.charge+(strictRetainedSecond d p input).previous.previous.controlCharge≤_ at h2
    change (strictRetainedThird d p input).previous.previous.binary.charge+(strictRetainedThird d p input).previous.previous.controlCharge≤_ at h3
    change (strictRetainedFourth d p input).previous.previous.binary.charge+(strictRetainedFourth d p input).previous.previous.controlCharge≤_ at h4
    norm_num only [Nat.reducePow] at h1 h2 h3 h4 ⊢
    nlinarith only [h1,h2,h3,h4]
  exact ht.trans_eq (by rw [hk])

/-- The same input budgets control all later point and extraction operands. -/
theorem strict_retained_actual_fft_outputs (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    let A := strictFiniteRetainedA d u t
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedFirst d p input).previous.previous.binary.run.values[j.val] (164*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedSecond d p input).previous.previous.binary.run.values[j.val] (164*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedFourth d p input).previous.previous.binary.run.values[j.val] (164*A)) := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have hi := strict_retained_actual_fft_inputs d u t input hd hP
  have h := strict_finite_retained_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hk : p.k≤A := by
    have he := congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
    change p.k=strictGramUniformGrid d u (t+2) at he
    dsimp [A,strictFiniteRetainedA]
    omega
  have h1 := (strict_retained_fft_output_bits p.first p.k (128*A) (strictRetainedPadding d p input).values hi.1).1
  have h2 := (strict_retained_fft_output_bits p.log p.k (128*A) (strictRetainedLogs d p input).2.previous.values hi.2.1).2
  have h4 := (strict_retained_fft_output_bits p.last p.k (128*A)
    (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values hi.2.2.2).2
  have hb1 : p.first+2*p.k+128*A+3≤164*A := by have hp : p.first≤32*A := h.2.2.2.2.1; omega
  have hb2 : p.log+2*p.k+128*A+3≤164*A := by have hp : p.log≤32*A := h.2.2.2.2.2.1; omega
  have hb4 : p.last+2*p.k+128*A+3≤164*A := by have hp : p.last≤32*A := h.2.2.2.2.2.2.2.1; omega
  exact ⟨fun j => ⟨(h1 j).1.trans hb1,(h1 j).2.trans hb1⟩,
    fun j => ⟨(h2 j).1.trans hb2,(h2 j).2.trans hb2⟩,
    fun j => ⟨(h4 j).1.trans hb4,(h4 j).2.trans hb4⟩⟩

private theorem retained_toNat_size (z : ℤ) : z.toNat.size≤z.natAbs.size := by
  cases z <;> simp

private theorem retained_defect_value_charge (a : ℕ) (x : GaussianDyadicScalar) :
    (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) x).value.natAbs.size≤
      (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) x).charge := by
  dsimp only [gaussianBinaryDefectCore]
  omega

/-- Price the new defect and the actual integer-to-natural/control cell together. -/
theorem strict_retained_defect_and_copy_fee (A a j : ℕ) (x : GaussianDyadicScalar)
    (hA : 16≤A) (ha : a≤32*A) (hj : j.size≤A) (hx : GaussianScalarBits x (164*A)) :
    let r := gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) x
    let c := gaussianScanIntToNat r.value
    r.charge+c.charge+8*(j.size+r.value.natAbs.size+c.value.size+8) ≤ (2:ℕ)^36*A^2 := by
  let r := gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) x
  have hd := strict_retained_zero_defect_fee a (164*A) x hx
  have hW : 2*a+4*(164*A)+5≤721*A := by omega
  have hfee : r.charge≤(2:ℕ)^30*A^2 := by
    apply hd.trans
    calc
      _ ≤ 1024*(721*A)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)
      _ ≤ _ := by norm_num; ring_nf; omega
  have hout : r.value.natAbs.size≤r.charge := retained_defect_value_charge a x
  have hn : r.value.toNat.size≤r.value.natAbs.size := retained_toNat_size r.value
  have hself : A≤A^2 := by nlinarith
  dsimp only [gaussianScanIntToNat]
  change r.charge+(r.value.natAbs.size+1)+8*(j.size+r.value.natAbs.size+r.value.toNat.size+8) ≤ _
  norm_num only [Nat.reducePow] at hfee ⊢
  nlinarith only [hfee,hout,hn,hj,hself,hA]


def strictRetainedDefects (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  ((strictRetainedFirst d p input).previous.previous.binary.run.values.map
    (gaussianDefectCoreLive 1 ((2:ℤ)^(p.first+p.first)))).map (fun x => x.previous)

def strictRetainedCopies (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  (strictRetainedDefects d p input).map (fun x => gaussianScanIntToNat x.value)

def strictRetainedCopyCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  let ds := strictRetainedDefects d p input
  let cs := strictRetainedCopies d p input
  let us := cs.map (fun x => x.value)
  ((2:ℕ)^p.k).size+8+∑ j : Fin (2^p.k),
    (cs[j.val].charge+8*(j.val.size+ds[j.val].value.natAbs.size+us[j.val].size+8))

private theorem retained_generic_point_copy_fee (A a k : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hA : 16≤A) (ha : a≤32*A) (hkA : k≤A)
    (hw : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] (164*A)) :
    let ds := xs.map (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)))
    let cs := ds.map (fun x => gaussianScanIntToNat x.value)
    let us := cs.map (fun x => x.value)
    (∑ j : Fin (2^k), ds[j.val].charge)+(((2:ℕ)^k).size+8+
      ∑ j : Fin (2^k), (cs[j.val].charge+8*(j.val.size+ds[j.val].value.natAbs.size+us[j.val].size+8))) ≤
      (2:ℕ)^37*2^k*A^2 := by
  let ds := xs.map (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)))
  let cs := ds.map (fun x => gaussianScanIntToNat x.value)
  let us := cs.map (fun x => x.value)
  have hpoint (j : Fin (2^k)) : ds[j.val].charge+
      (cs[j.val].charge+8*(j.val.size+ds[j.val].value.natAbs.size+us[j.val].size+8))≤(2:ℕ)^36*A^2 := by
    have hi : j.val.size≤A := (Nat.size_le.mpr j.isLt).trans hkA
    have hp := strict_retained_defect_and_copy_fee A a j.val
      xs[j.val] hA ha hi (hw j)
    have hdj : ds[j.val]=gaussianBinaryDefectCore 1 ((2:ℤ)^(2*a)) xs[j.val] := by
      dsimp only [ds]
      rw [Vector.getElem_map]
    have hcj : cs[j.val]=gaussianScanIntToNat ds[j.val].value := by
      dsimp only [cs]
      rw [Vector.getElem_map]
    have huj : us[j.val]=cs[j.val].value := by
      dsimp only [us]
      rw [Vector.getElem_map]
    rw [huj,hcj,hdj,← Nat.add_assoc]
    exact hp
  have hsum : (∑ j : Fin (2^k), (ds[j.val].charge+
      (cs[j.val].charge+8*(j.val.size+ds[j.val].value.natAbs.size+us[j.val].size+8))))≤(2:ℕ)^36*2^k*A^2 := by
    calc
      _ ≤ ∑ _j : Fin (2^k), (2:ℕ)^36*A^2 := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring
  have hsz : ((2:ℕ)^k).size=k+1 := by simp [Nat.size_pow]
  have hN : 1≤(2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA2 : A≤2^k*A^2 := (by nlinarith : A≤A^2).trans (Nat.le_mul_of_pos_left _ (by omega))
  change (∑ j : Fin (2^k), ds[j.val].charge)+(((2:ℕ)^k).size+8+
    ∑ j : Fin (2^k), (cs[j.val].charge+8*(j.val.size+ds[j.val].value.natAbs.size+us[j.val].size+8)))≤_
  have htotal : (∑ j : Fin (2^k), ds[j.val].charge)+(((2:ℕ)^k).size+8+
    ∑ j : Fin (2^k), (cs[j.val].charge+8*(j.val.size+ds[j.val].value.natAbs.size+us[j.val].size+8)))≤(2:ℕ)^37*2^k*A^2 := by
    simp only [Finset.sum_add_distrib] at hsum ⊢
    norm_num only [Nat.reducePow] at hsum ⊢
    nlinarith only [hsum,hA2,hkA,hsz,hA]
  exact htotal

theorem strict_retained_actual_point_copy_fee (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    (∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input ≤
      (2:ℕ)^37*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^2 := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have ha : p.first≤32*A := (strict_finite_retained_plan_certificate d u t).2.2.2.2.1
  have hk : p.k=strictGramUniformGrid d u (t+2) := congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  have hkA : p.k≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hw := (strict_retained_actual_fft_outputs d u t input hd hP).1
  let xs := (strictRetainedFirst d p input).previous.previous.binary.run.values
  have hds : strictRetainedDefects d p input = xs.map (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*p.first))) := by
    simp only [strictRetainedDefects,Vector.map_map,Function.comp_def,gaussian_defect_live_previous,
      show p.first+p.first=2*p.first by omega]
    rfl
  have hg := retained_generic_point_copy_fee A p.first p.k xs hA ha hkA hw
  dsimp only [strictRetainedCopyCharge,strictRetainedCopies]
  rw [hds]
  exact hg.trans_eq (by rw [hk])


def strictRetainedSetupCharge (p : GaussianParameterValues) : ℕ :=
  let e := gaussianScanNatAdd p.first p.first
  let B := gaussianScanNatAdd p.s 2
  (p.k+1)+(p.first+1)+(p.log+1)+(p.half+1)+(p.last+1)+
    (e.value+1)+e.charge+B.charge+32

def strictRetainedMoveCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  p.first+p.log+p.half+p.last+4+∑ j : Fin (2^p.k),
    (gaussianFFTMoveCharge p.k (strictRetainedPadding d p input).values[j.val]+
     gaussianFFTMoveCharge p.k (strictRetainedLogs d p input).2.previous.values[j.val]+
     gaussianFFTMoveCharge p.k (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values[j.val])

def strictRetainedExtract (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianBinaryExtract d p.k p.exponent (strictRetainedFourth d p input).previous.previous.binary.run.values

def strictRetainedOtherCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  (gaussianBinarySourceArray d p.first input).charge+strictRetainedSetupCharge p+
    (strictRetainedBins d p input).charge+(strictRetainedPadding d p input).charge+
    strictRetainedMoveCharge d p input+(strictRetainedExtract d p input).charge+
    (gaussianBoundarySeal (strictRetainedExtract d p input).output).charge

/-- Price only these actual children; the caller of the final theorem supplies no word premise. -/
private theorem retained_generic_other_fee (A d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d)
    (hA : 16≤A) (ha : p.first≤32*A) (hq : p.log≤32*A) (hc : p.half≤32*A)
    (hb : p.last≤32*A) (he : p.exponent≤32*A) (hs : p.s≤A) (hk : p.k≤A)
    (hfit : d+1≤2^p.k)
    (hi1 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (128*A))
    (hi2 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (128*A))
    (hi4 : ∀ j : Fin (2^p.k), GaussianScalarBits
      (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values[j.val] (128*A))
    (ho2 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedSecond d p input).previous.previous.binary.run.values[j.val] (164*A))
    (ho4 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedFourth d p input).previous.previous.binary.run.values[j.val] (164*A)) :
    strictRetainedOtherCharge d p input ≤ (2:ℕ)^40*((gaussianArrayPayload input)^2+2^p.k*A^2) := by
  let L := gaussianArrayPayload input
  let N := (2:ℕ)^p.k
  let B := L^2+N*A^2
  have hN : 1≤N := Nat.one_le_iff_ne_zero.mpr (by dsimp [N]; positivity)
  have hNsz : N.size=p.k+1 := by dsimp [N]; simp [Nat.size_pow]
  have hD : (d+1).size≤p.k+1 := (Nat.size_le_size hfit).trans_eq hNsz
  have hAsq : A≤A^2 := by nlinarith
  have hNA : N*A≤N*A^2 := Nat.mul_le_mul_left N hAsq
  have hA2 : A^2≤N*A^2 := Nat.le_mul_of_pos_left _ (by omega)
  have hAB : A≤B := by dsimp [B]; omega
  have hNAB : N*A≤B := by dsimp [B]; omega
  have hasa : p.first.size≤p.first := Nat.size_le.mpr Nat.lt_two_pow_self
  have hasq : p.log.size≤p.log := Nat.size_le.mpr Nat.lt_two_pow_self
  have hasc : p.half.size≤p.half := Nat.size_le.mpr Nat.lt_two_pow_self
  have hasb : p.last.size≤p.last := Nat.size_le.mpr Nat.lt_two_pow_self
  have hase : p.exponent.size≤p.exponent := Nat.size_le.mpr Nat.lt_two_pow_self
  have hass : p.s.size≤p.s := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsource : (gaussianBinarySourceArray d p.first input).charge≤(2:ℕ)^26*B := by
    apply (gaussian_binary_source_array_certificate d p.first input).2.trans
    have hsq1 : (L+p.first+8)^2≤(L+33*A)^2 := Nat.pow_le_pow_left (by omega) 2
    have hsq2 : (L+33*A)^2≤2*L^2+2178*A^2 := by
      have hz : ((L:ℤ)+33*(A:ℤ))^2≤2*(L:ℤ)^2+2178*(A:ℤ)^2 := by
        nlinarith only [sq_nonneg ((L:ℤ)-33*(A:ℤ))]
      exact_mod_cast hz
    change 8192*(L+p.first+8)^2≤(2:ℕ)^26*B
    dsimp only [B]
    norm_num only [Nat.reducePow]
    nlinarith only [hsq1,hsq2,hA2]
  have hsetup : strictRetainedSetupCharge p≤(2:ℕ)^20*B := by
    have hh : strictRetainedSetupCharge p≤1024*A := by
      dsimp only [strictRetainedSetupCharge,gaussianScanNatAdd]
      norm_num only [show (2:ℕ).size=2 by decide]
      omega
    norm_num only [Nat.reducePow]
    omega
  have hbins : (strictRetainedBins d p input).charge≤(2:ℕ)^20*B := by
    have hf := (gaussian_binary_half_certificate p.k
      (strictRetainedSecond d p input).previous.previous.binary.run.values).2 (164*A) ho2
    change (strictRetainedBins d p input).charge≤32*N*(164*A+p.k+2) at hf
    have hh : 164*A+p.k+2≤166*A := by omega
    have hm := Nat.mul_le_mul_left (32*N) hh
    norm_num only [Nat.reducePow]
    nlinarith only [hf,hm,hNAB]
  have hpad : (strictRetainedPadding d p input).charge≤(2:ℕ)^20*B := by
    have hf := (gaussian_boundary_pad_certificate d N (gaussianBinarySourceArray d p.first input).values).2
    change (strictRetainedPadding d p input).charge≤128*(N+1)*((d+1).size+N.size+8) at hf
    have ht : (d+1).size+N.size+8≤3*A := by omega
    have hn : N+1≤2*N := by omega
    have hm : 128*(N+1)*((d+1).size+N.size+8)≤128*(2*N)*(3*A) := by gcongr
    norm_num only [Nat.reducePow]
    nlinarith only [hf,hm,hNAB]
  have hmove : strictRetainedMoveCharge d p input≤(2:ℕ)^20*B := by
    have hpoint (j : Fin (2^p.k)) :
        gaussianFFTMoveCharge p.k (strictRetainedPadding d p input).values[j.val]+
        gaussianFFTMoveCharge p.k (strictRetainedLogs d p input).2.previous.values[j.val]+
        gaussianFFTMoveCharge p.k (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values[j.val]≤8192*A := by
      have h11 := (hi1 j).1
      have h12 := (hi1 j).2
      have h21 := (hi2 j).1
      have h22 := (hi2 j).2
      have h41 := (hi4 j).1
      have h42 := (hi4 j).2
      dsimp only [gaussianFFTMoveCharge]
      omega
    have hsum : (∑ j : Fin (2^p.k),
        (gaussianFFTMoveCharge p.k (strictRetainedPadding d p input).values[j.val]+
         gaussianFFTMoveCharge p.k (strictRetainedLogs d p input).2.previous.values[j.val]+
         gaussianFFTMoveCharge p.k (strictRetainedSamples d p input).previous.previous.previous.previous.previous.previous.values[j.val]))≤8192*N*A := by
      calc
        _ ≤ ∑ _j : Fin (2^p.k), 8192*A := Finset.sum_le_sum (fun j _ => hpoint j)
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; dsimp [N]; ring
    dsimp only [strictRetainedMoveCharge]
    norm_num only [Nat.reducePow]
    nlinarith only [hsum,ha,hq,hc,hb,hAB,hNAB,hA]
  have hextract : (strictRetainedExtract d p input).charge≤(2:ℕ)^20*B := by
    have hf := (gaussian_binary_extract_certificate d p.k p.exponent
      (strictRetainedFourth d p input).previous.previous.binary.run.values hfit).2 (164*A) ho4
    change (strictRetainedExtract d p input).charge≤64*(d+1)*(164*A+p.k+p.exponent.size+(d+1).size+4) at hf
    have ht : 164*A+p.k+p.exponent.size+(d+1).size+4≤200*A := by omega
    have hm : 64*(d+1)*(164*A+p.k+p.exponent.size+(d+1).size+4)≤64*N*(200*A) := by gcongr
    norm_num only [Nat.reducePow]
    nlinarith only [hf,hm,hNAB]
  have hseal : (gaussianBoundarySeal (strictRetainedExtract d p input).output).charge≤(2:ℕ)^20*B := by
    have hf := (gaussian_boundary_seal_certificate d (strictRetainedExtract d p input).output).2
    have hprec : (strictRetainedExtract d p input).output.precision=p.exponent := rfl
    rw [hprec] at hf
    norm_num only [Nat.reducePow]
    nlinarith only [hf,hase,he,hD,hk,hAB,hA]
  dsimp only [strictRetainedOtherCharge]
  change _≤(2:ℕ)^40*B
  norm_num only [Nat.reducePow] at hsource hsetup hbins hpad hmove hextract hseal ⊢
  omega


theorem strict_retained_actual_other_fee (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    strictRetainedOtherCharge d (strictFiniteRetainedPlan d u t).value input ≤
      (2:ℕ)^40*((gaussianArrayPayload input)^2+2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^2) := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have h := strict_finite_retained_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hk : p.k=strictGramUniformGrid d u (t+2) := congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  have hkA : p.k≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hps : p.s=u := congrArg GaussianParameterValues.s (strict_finite_retained_plan_value d u t)
  have hs : p.s≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hfit : d+1≤2^p.k := by
    have hf : 2*d<2^p.k := h.2.2.2.1
    omega
  have hi := strict_retained_actual_fft_inputs d u t input hd hP
  have ho := strict_retained_actual_fft_outputs d u t input hd hP
  have hf := retained_generic_other_fee A d p input hA h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hs hkA hfit
    hi.1 hi.2.1 hi.2.2.2 ho.2.1 ho.2.2
  exact hf.trans_eq (by rw [hk])

def strictRetainedFFTCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  let f := strictRetainedFirst d p input
  let s := strictRetainedSecond d p input
  let q := strictRetainedThird d p input
  let l := strictRetainedFourth d p input
  f.previous.previous.binary.charge+s.previous.previous.binary.charge+q.previous.previous.binary.charge+l.previous.previous.binary.charge+
    (f.previous.previous.controlCharge+s.previous.previous.controlCharge+q.previous.previous.controlCharge+l.previous.previous.controlCharge)

/-- An identity of this producer's own fees, before applying any upper bound. -/
theorem strict_retained_selected_point_decomposition (d u t : ℕ) (input : GaussianDyadicArray d) :
    let p := (strictFiniteRetainedPlan d u t).value
    let r := strictFiniteRetainedRun d u t input
    r.ledger.selectedCharge+r.ledger.pointControlCharge = (strictFiniteRetainedPlan d u t).charge+
      strictRetainedOtherCharge d p input+strictRetainedFFTCharge d p input+
      ((∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input) := by
  let p := (strictFiniteRetainedPlan d u t).value
  let source := (gaussianBinarySourceArray d p.first input).charge
  let setup := strictRetainedSetupCharge p
  let f := strictRetainedFirst d p input
  let s := strictRetainedSecond d p input
  let q := strictRetainedThird d p input
  let l := strictRetainedFourth d p input
  let nums := f.previous.previous.binary.charge+s.previous.previous.binary.charge+
    q.previous.previous.binary.charge+l.previous.previous.binary.charge
  let ctrls := f.previous.previous.controlCharge+s.previous.previous.controlCharge+
    q.previous.previous.controlCharge+l.previous.previous.controlCharge
  let pts := ∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge
  let bins := (strictRetainedBins d p input).charge
  let pad := (strictRetainedPadding d p input).charge
  let copies := strictRetainedCopyCharge d p input
  let moves := strictRetainedMoveCharge d p input
  let ext := (strictRetainedExtract d p input).charge
  let sealedFee := (gaussianBoundarySeal (strictRetainedExtract d p input).output).charge
  change ((strictFiniteRetainedPlan d u t).charge+source+setup+nums+ext+sealedFee)+
    ((pts+bins)+ctrls+(pad+copies+moves)) =
    (strictFiniteRetainedPlan d u t).charge+(source+setup+bins+pad+moves+ext+sealedFee)+
    (nums+ctrls)+(pts+copies)
  omega

/-- The last two frozen groups use only the original input promise. -/
theorem strict_retained_selected_point_fee (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := strictFiniteRetainedRun d u t input
    r.ledger.selectedCharge+r.ledger.pointControlCharge≤
      (2:ℕ)^64*((gaussianArrayPayload input)^2+2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^5) := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  let N := (2:ℕ)^(strictGramUniformGrid d u (t+2))
  let L := gaussianArrayPayload input
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hN : 1≤N := Nat.one_le_iff_ne_zero.mpr (by dsimp [N]; positivity)
  have ho : strictRetainedOtherCharge d p input≤(2:ℕ)^40*(L^2+N*A^2) := strict_retained_actual_other_fee d u t input hd hP
  have hf : strictRetainedFFTCharge d p input≤(2:ℕ)^34*N*A^3 := strict_retained_actual_fft_fee d u t input hd hP
  have hp : (∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input≤
      (2:ℕ)^37*N*A^2 := strict_retained_actual_point_copy_fee d u t input hd hP
  have hplan : (strictFiniteRetainedPlan d u t).charge≤65536*A^2 :=
    (strict_finite_retained_plan_certificate d u t).2.2.2.2.2.2.2.2.2
  have h25 : A^2≤A^5 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have h35 : A^3≤A^5 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hN25 : N*A^2≤N*A^5 := Nat.mul_le_mul_left N h25
  have hN35 : N*A^3≤N*A^5 := Nat.mul_le_mul_left N h35
  have hA2N : A^2≤N*A^2 := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only
  rw [strict_retained_selected_point_decomposition]
  change (strictFiniteRetainedPlan d u t).charge+strictRetainedOtherCharge d p input+
    strictRetainedFFTCharge d p input+
    ((∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input)≤(2:ℕ)^64*(L^2+N*A^5)
  norm_num only [Nat.reducePow] at ho hf hp ⊢
  nlinarith only [ho,hf,hp,hplan,hN25,hN35,hA2N]

/-- G508: all six groups of this same execution, from only the original promise. -/
theorem strict_finite_retained_component_bounds : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let r := strictFiniteRetainedRun d u t input
  ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],
    c ≤ (2:ℕ)^120*(L^2+2^k*A^7) := by
  intro d u t input hd hP
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let r := strictFiniteRetainedRun d u t input
  let N := (2:ℕ)^k
  let B := L^2+N*A^7
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have h57 : A^5≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hN57 : N*A^5≤N*A^7 := Nat.mul_le_mul_left N h57
  have hB5 : L^2+N*A^5≤B := by dsimp [B]; omega
  have hN5 : N*A^5≤B := by dsimp [B]; omega
  have hN7 : N*A^7≤B := by dsimp [B]; omega
  have lift5 (c : ℕ) (hc : c≤(2:ℕ)^120) : c*N*A^5≤(2:ℕ)^120*B := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul hc hN5
  have hsp : r.ledger.selectedCharge+r.ledger.pointControlCharge≤(2:ℕ)^64*(L^2+N*A^5) :=
    strict_retained_selected_point_fee d u t input hd hP
  have hsp' : r.ledger.selectedCharge+r.ledger.pointControlCharge≤(2:ℕ)^120*B :=
    hsp.trans (Nat.mul_le_mul (by decide : (2:ℕ)^64≤2^120) hB5)
  have hl : r.ledger.logCharge≤(2:ℕ)^72*N*A^5 := strict_retained_actual_log_fee d u t input
  have ht : r.ledger.tableCharge≤(2:ℕ)^84*N*A^5 := strict_retained_actual_table_fee d u t input
  have he : r.ledger.splitExpCharge+r.ledger.algebraCharge≤(2:ℕ)^118*N*A^7 :=
    strict_retained_actual_split_algebra_fee d u t input hd hP
  have he' : r.ledger.splitExpCharge+r.ledger.algebraCharge≤(2:ℕ)^120*B := by
    apply he.trans
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul (by decide : (2:ℕ)^118≤2^120) hN7
  have h1 : r.ledger.selectedCharge≤(2:ℕ)^120*B := by omega
  have h2 : r.ledger.pointControlCharge≤(2:ℕ)^120*B := by omega
  have h3 : r.ledger.logCharge≤(2:ℕ)^120*B := hl.trans (lift5 _ (by decide))
  have h4 : r.ledger.splitExpCharge≤(2:ℕ)^120*B := by omega
  have h5 : r.ledger.algebraCharge≤(2:ℕ)^120*B := by omega
  have h6 : r.ledger.tableCharge≤(2:ℕ)^120*B := ht.trans (lift5 _ (by decide))
  change ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],c≤(2:ℕ)^120*B
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
