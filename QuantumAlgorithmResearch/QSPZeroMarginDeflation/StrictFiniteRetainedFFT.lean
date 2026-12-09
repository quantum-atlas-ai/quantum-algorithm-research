import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedCorrectness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimePipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
theorem strict_retained_live_table (b k : ℕ) :
    (gaussianTableExpStorage b k).previous.previous.previous = gaussianFFTDirectStorage b k := by
  rw [table_exp_storage_previous,gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

-- Derives the whole recursive work predicate from actual bounded input words;
-- no recursive-work certificate or charge is supplied by a caller.
theorem strict_retained_live_positive_fft_fee (b k L : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hL : 1≤L) (hx : ∀ j : Fin (2^k), GaussianScalarBound xs[j.val] L) :
    let r := gaussianFFTPrimitiveLivePositive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    r.previous.previous.binary.charge+r.previous.previous.controlCharge ≤
      16384*(k+1)*2^k*(b+3*k+L.size+4)^2 := by
  dsimp only
  rw [gaussian_fft_primitive_positive_previous,gaussian_fft_lifetime_positive_previous,strict_retained_live_table]
  let W := b+2*k+L.size+2
  have hc (j : Fin (2^k)) : GaussianScalarBound (gaussianScalarConj xs[j.val]) L := by
    simpa only [GaussianScalarBound,gaussianScalarConj,Int.natAbs_neg] using hx j
  have ht (l : Fin k) (j : Fin (2^l.val)) : GaussianScalarBound (gaussianDirectTwiddles b k l j) (2^b) :=
    (gaussian_direct_twiddles_error b k l j).2
  have hw := gaussian_shared_fft_integer_bits b k L (gaussianDirectTwiddles b k)
    (fun j => gaussianScalarConj xs[j.val]) hL hc ht
  have h := (gaussian_fft_control_certificate ((2:ℕ)^b) k W (gaussianFFTDirectStorage b k) xs
    (gaussian_fft_direct_storage_correct b k).1).2
  have hh := h (by simpa only [W,Nat.cast_pow,Nat.cast_ofNat,
    (gaussian_fft_direct_storage_correct b k).2] using hw)
  have he : W+k+2=b+3*k+L.size+4 := by dsimp [W]; omega
  simpa only [he] using hh
theorem strict_retained_live_negative_fft_fee (b k L : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hL : 1≤L) (hx : ∀ j : Fin (2^k), GaussianScalarBound xs[j.val] L) :
    let r := gaussianFFTPrimitiveLive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    r.previous.previous.binary.charge+r.previous.previous.controlCharge ≤
      16384*(k+1)*2^k*(b+3*k+L.size+4)^2 := by
  dsimp only
  rw [gaussian_fft_primitive_previous,gaussian_fft_lifetime_previous,strict_retained_live_table]
  let W := b+2*k+L.size+2
  have ht (l : Fin k) (j : Fin (2^l.val)) : GaussianScalarBound (gaussianDirectTwiddles b k l j) (2^b) :=
    (gaussian_direct_twiddles_error b k l j).2
  have hw := gaussian_shared_fft_integer_bits b k L (gaussianDirectTwiddles b k)
    (fun j => xs[j.val]) hL hx ht
  have h := (gaussian_fft_control_certificate ((2:ℕ)^b) k W (gaussianFFTDirectStorage b k) xs
    (gaussian_fft_direct_storage_correct b k).1).1
  have hh := h (by simpa only [W,Nat.cast_pow,Nat.cast_ofNat,
    (gaussian_fft_direct_storage_correct b k).2] using hw)
  have he : W+k+2=b+3*k+L.size+4 := by dsimp [W]; omega
  simpa only [he] using hh

-- Magnitude is allowed in a mathematical bound; its binary size, rather than
-- that magnitude, enters the visited-FFT-word and scan-charge estimate.
theorem strict_retained_live_fft_fee_of_norm (b k C : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hC : 1≤C) (hx : ∀ j : Fin (2^k), ‖gaussianScalarDecode b xs[j.val]‖ ≤ (C:ℝ)) :
    let pos := gaussianFFTPrimitiveLivePositive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    let neg := gaussianFFTPrimitiveLive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    pos.previous.previous.binary.charge+pos.previous.previous.controlCharge ≤
      16384*(k+1)*2^k*(2*b+3*k+C.size+4)^2 ∧
    neg.previous.previous.binary.charge+neg.previous.previous.controlCharge ≤
      16384*(k+1)*2^k*(2*b+3*k+C.size+4)^2 := by
  let L := 2^b*C
  have hL : 1≤L := Nat.one_le_iff_ne_zero.mpr (by dsimp [L]; positivity)
  have hi (j : Fin (2^k)) : GaussianScalarBound xs[j.val] L := gaussian_scalar_numerator_bound b C _ (hx j)
  have hs : L.size ≤ b+C.size := by
    apply Nat.size_le.mpr
    calc
      _ < 2^b*2^C.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self C) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  have hw : b+3*k+L.size+4 ≤ 2*b+3*k+C.size+4 := by omega
  have hsq : (b+3*k+L.size+4)^2 ≤ (2*b+3*k+C.size+4)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hw hw
  have hb := Nat.mul_le_mul_left (16384*(k+1)*2^k) hsq
  constructor
  · exact (strict_retained_live_positive_fft_fee b k L xs hL hi).trans hb
  · exact (strict_retained_live_negative_fft_fee b k L xs hL hi).trans hb

private theorem retained_input_bound (k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    ∀ j : Fin (2^k), GaussianScalarBound xs[j.val] (2^H) := by
  intro j
  exact ⟨(Nat.size_le.mp (hx j).1).le,(Nat.size_le.mp (hx j).2).le⟩

/-- Derive both complete recursive audits from actual input words. -/
theorem strict_retained_fft_work_of_bits (b k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    GaussianFFTIntegerBounded ((2:ℤ)^b) k (gaussianDirectTwiddles b k)
      (fun j => xs[j.val]) (2^(b+2*k+H+3)-1) ∧
    GaussianFFTIntegerBounded ((2:ℤ)^b) k (gaussianDirectTwiddles b k)
      (fun j => gaussianScalarConj xs[j.val]) (2^(b+2*k+H+3)-1) := by
  have hi := retained_input_bound k H xs hx
  have hc (j : Fin (2^k)) : GaussianScalarBound (gaussianScalarConj xs[j.val]) (2^H) := by
    simpa only [GaussianScalarBound,gaussianScalarConj,Int.natAbs_neg] using hi j
  have ht (l : Fin k) (j : Fin (2^l.val)) : GaussianScalarBound (gaussianDirectTwiddles b k l j) (2^b) :=
    (gaussian_direct_twiddles_error b k l j).2
  have hs : ((2:ℕ)^H).size=H+1 := by simp [Nat.size_pow]
  have he : b+2*k+((2:ℕ)^H).size+2=b+2*k+H+3 := by rw [hs]; omega
  have hL : 1≤(2:ℕ)^H := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · simpa only [he] using gaussian_shared_fft_integer_bits b k (2^H) _ _ hL hi ht
  · simpa only [he] using gaussian_shared_fft_integer_bits b k (2^H) _ _ hL hc ht

/-- The visited-word audit also bounds both actual live FFT returned vectors. -/
theorem strict_retained_fft_output_bits (b k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    let pos := gaussianFFTPrimitiveLivePositive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    let neg := gaussianFFTPrimitiveLive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    (∀ j : Fin (2^k), GaussianScalarBits pos.previous.previous.binary.run.values[j.val] (b+2*k+H+3)) ∧
    (∀ j : Fin (2^k), GaussianScalarBits neg.previous.previous.binary.run.values[j.val] (b+2*k+H+3)) := by
  have hw := strict_retained_fft_work_of_bits b k H xs hx
  have hn := gaussian_fft_audit_output_bits ((2:ℤ)^b) k (b+2*k+H+3) (gaussianDirectTwiddles b k)
    (fun j => xs[j.val]) hw.1
  have hp := gaussian_fft_audit_output_bits ((2:ℤ)^b) k (b+2*k+H+3) (gaussianDirectTwiddles b k)
    (fun j => gaussianScalarConj xs[j.val]) hw.2
  dsimp only
  rw [gaussian_fft_primitive_positive_previous,gaussian_fft_lifetime_positive_previous,
    gaussian_fft_control_positive_value,gaussian_binary_positive_value,
    gaussian_fft_primitive_previous,gaussian_fft_lifetime_previous,gaussian_fft_control_value,
    gaussian_binary_fft_value,strict_retained_live_table,(gaussian_fft_direct_storage_correct b k).2]
  refine ⟨?_,hn⟩
  intro j
  simpa only [gaussianSharedPositiveFFT,Vector.getElem_map,GaussianScalarBits,
    gaussianScalarConj,Int.natAbs_neg,Nat.cast_pow,Nat.cast_ofNat] using hp j

/-- Each actual generated table pays its entries and its own shared Machin pi. -/
theorem strict_retained_generated_table_fees (A b k : ℕ) (hA : 16≤A)
    (hb : b≤32*A) (hk : k≤A) :
    (gaussianTableExpStorage b k).previous.tableCharge ≤ (2:ℕ)^82*2^k*A^5 ∧
    (gaussianTableExpStorage b k).previous.previous.piCharge ≤ (2:ℕ)^60*A^5 := by
  have hS : b+k+88≤64*A := by omega
  have hp : b+12≤64*A := by omega
  constructor
  · apply (table_exp_storage_certificate b k).2.1.trans
    calc
      _ ≤ (2:ℕ)^52*2^k*(64*A)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 5)
      _ = _ := by norm_num; ring
  · rw [table_exp_storage_previous,gaussian_scan_fft_storage_previous]
    apply (gaussian_pi_fft_storage_certificate b k).2.2.trans
    calc
      _ ≤ (2:ℕ)^30*(64*A)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 5)
      _ = _ := by norm_num; ring

/-- The table group of this frozen zero-floor execution, not of an older run. -/
theorem strict_retained_actual_table_fee (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).ledger.tableCharge ≤
      (2:ℕ)^84*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^5 := by
  let p := (strictFiniteRetainedPlan d u t).value
  let A := strictFiniteRetainedA d u t
  have h := strict_finite_retained_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have he : p.k=strictGramUniformGrid d u (t+2) :=
    congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  have hk : p.k≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have h1 := (strict_retained_generated_table_fees A p.first p.k hA h.2.2.2.2.1 hk).1
  have h2 := (strict_retained_generated_table_fees A p.log p.k hA h.2.2.2.2.2.1 hk).1
  have h3 := (strict_retained_generated_table_fees A p.half p.k hA h.2.2.2.2.2.2.1 hk).1
  have h4 := (strict_retained_generated_table_fees A p.last p.k hA h.2.2.2.2.2.2.2.1 hk).1
  change (gaussianTableExpStorage p.first p.k).previous.tableCharge+
    (gaussianTableExpStorage p.log p.k).previous.tableCharge+
    (gaussianTableExpStorage p.half p.k).previous.tableCharge+
    (gaussianTableExpStorage p.last p.k).previous.tableCharge ≤ _
  calc
    _ ≤ 4*((2:ℕ)^82*2^p.k*A^5) := by omega
    _ = (2:ℕ)^84*2^p.k*A^5 := by norm_num; ring
    _ = _ := by rw [he]


/-- The same word audit applies to the exact dyadic numerical fields. -/
theorem strict_retained_dyadic_fft_bits (b k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    (∀ j : Fin (2^k), GaussianScalarBits
      (gaussianDyadicPositiveFFT b k (gaussianDirectTwiddles b k) (fun i => xs[i.val])).values[j.val] (b+2*k+H+3)) ∧
    (∀ j : Fin (2^k), GaussianScalarBits
      (gaussianDyadicFFT b k (gaussianDirectTwiddles b k) (fun i => xs[i.val])).values[j.val] (b+2*k+H+3)) := by
  have hw := strict_retained_fft_work_of_bits b k H xs hx
  constructor
  · intro j
    rw [← gaussian_shared_positive_fft_eq]
    have hp := gaussian_fft_audit_output_bits ((2:ℤ)^b) k (b+2*k+H+3) (gaussianDirectTwiddles b k)
      (fun i => gaussianScalarConj xs[i.val]) hw.2 j
    simpa only [gaussianSharedPositiveFFT,Vector.getElem_map,GaussianScalarBits,
      gaussianScalarConj,Int.natAbs_neg] using hp
  · intro j
    rw [← gaussian_shared_fft_eq]
    exact gaussian_fft_audit_output_bits _ _ _ _ _ hw.1 j

/-- Full Nyquist and DC increase the original stored word bound by at most one. -/
theorem strict_retained_half_bins_bits (k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    ∀ j : Fin (2^k), GaussianScalarBits (gaussianHalfBins k xs)[j.val] (H+1) := by
  intro j
  have h := hx j
  have h1 := Nat.size_le.mp h.1
  have h2 := Nat.size_le.mp h.2
  have hsum (x : ℤ) (hs : x.natAbs<2^H) : (x+x).natAbs.size≤H+1 := by
    apply Nat.size_le.mpr
    have hh := Int.natAbs_add_le x x
    rw [pow_succ]
    omega
  simp only [gaussianHalfBins,Vector.getElem_ofFn]
  split_ifs
  · exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
  · exact ⟨hsum _ h1,hsum _ h2⟩
  · exact ⟨by simp,by simp⟩

/-- The real zero-floor log array yields linear words in its computed third FFT. -/
theorem strict_retained_reference_half_bits (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let k := strictGramUniformGrid d u (t+2)
    let v := t+(d+1).size+4
    let r := strictFiniteFourierRun d k u v (gaussianArrayInput input)
    ∀ j : Fin (2^k), GaussianScalarBits r.half.third.values[j.val] (128*strictFiniteRetainedA d u t) := by
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let A := strictFiniteRetainedA d u t
  let P := gaussianOptimizedPrecisions k u v
  let logs := (strictFiniteLogRun d k u P.log (gaussianArrayInput input)).values
  let second := gaussianDyadicFFT P.log k (gaussianDirectTwiddles P.log k) (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  have hc := strict_finite_selected_log_certificate d u (t+2) P.log (gaussianArrayInput input) hd hP
  have hlog (j : Fin (2^k)) : GaussianScalarBits logs[j.val] (P.log+u+3) := by
    have hn : ‖gaussianScalarDecode P.log logs[j.val]‖≤((u+3:ℕ):ℝ) := by
      simpa only [logs,k,strictFiniteSelectedLogRun,Nat.cast_add,Nat.cast_ofNat] using (hc.2 j).2.2
    have hr := gaussian_scalar_numerator_bound P.log (u+3) logs[j.val] hn
    have hpow : (2:ℕ)^P.log*(u+3)<2^(P.log+u+3) := by
      calc
        _ < 2^P.log*2^(u+3) := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (by positivity)
        _ = _ := by simp only [← pow_add,Nat.add_assoc]
    exact ⟨Nat.size_le.mpr (hr.1.trans_lt hpow),Nat.size_le.mpr (hr.2.trans_lt hpow)⟩
  have hs := (strict_retained_dyadic_fft_bits P.log k (P.log+u+3) logs hlog).2
  have hb := strict_retained_half_bins_bits k (P.log+2*k+(P.log+u+3)+3) second.values hs
  have ht := (strict_retained_dyadic_fft_bits P.half k
    (P.log+2*k+(P.log+u+3)+3+1) bins hb).1
  have he := gaussian_optimized_precision_envelope k u v
  change P.first≤32*A ∧ P.log≤32*A ∧ P.half≤32*A ∧ P.last≤32*A at he
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hk : k≤A := by dsimp [k,A,strictFiniteRetainedA]; omega
  have hu : u≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hbound : P.half+2*k+(P.log+2*k+(P.log+u+3)+3+1)+3≤128*A := by omega
  change ∀ j : Fin (2^k), GaussianScalarBits
    (gaussianDyadicPositiveFFT P.half k (gaussianDirectTwiddles P.half k) (fun i => bins[i.val])).values[j.val] (128*A)
  intro j
  exact ⟨(ht j).1.trans hbound,(ht j).2.trans hbound⟩


/-- Both own FFT numeric/control fees from input bits, with no work premise. -/
theorem strict_retained_live_fft_fee_of_bits (b k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    let pos := gaussianFFTPrimitiveLivePositive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    let neg := gaussianFFTPrimitiveLive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    pos.previous.previous.binary.charge+pos.previous.previous.controlCharge≤16384*(k+1)*2^k*(b+3*k+H+5)^2 ∧
    neg.previous.previous.binary.charge+neg.previous.previous.controlCharge≤16384*(k+1)*2^k*(b+3*k+H+5)^2 := by
  have hi := retained_input_bound k H xs hx
  have hL : 1≤(2:ℕ)^H := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs : ((2:ℕ)^H).size=H+1 := by simp [Nat.size_pow]
  have he : b+3*k+((2:ℕ)^H).size+4=b+3*k+H+5 := by rw [hs]; omega
  exact ⟨by simpa only [he] using strict_retained_live_positive_fft_fee b k (2^H) xs hL hi,
    by simpa only [he] using strict_retained_live_negative_fft_fee b k (2^H) xs hL hi⟩

/-- A shared coarse fee envelope for each of the four actual transform calls. -/
theorem strict_retained_live_fft_coarse_fee (A b k H : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hA : 16≤A) (hb : b≤32*A) (hk : k≤A) (hH : H≤128*A)
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] H) :
    let pos := gaussianFFTPrimitiveLivePositive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    let neg := gaussianFFTPrimitiveLive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs
    pos.previous.previous.binary.charge+pos.previous.previous.controlCharge≤(2:ℕ)^32*2^k*A^3 ∧
    neg.previous.previous.binary.charge+neg.previous.previous.controlCharge≤(2:ℕ)^32*2^k*A^3 := by
  have hf := strict_retained_live_fft_fee_of_bits b k H xs hx
  have hW : b+3*k+H+5≤164*A := by omega
  have hk1 : k+1≤2*A := by omega
  have hc : 16384*(k+1)*2^k*(b+3*k+H+5)^2≤(2:ℕ)^32*2^k*A^3 := by
    calc
      _ ≤ 16384*(2*A)*2^k*(164*A)^2 := by gcongr
      _ ≤ _ := by norm_num; ring_nf; omega
  exact ⟨hf.1.trans hc,hf.2.trans hc⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
