import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableFirstLog
set_option backward.isDefEq.respectTransparency false
/-! # Actual noisy-first defect words and the retained finite-log charge

Only the log child scope (conversion/read/header plus actual log-array scans)
is bounded. Defect arithmetic, source/recursive FFT work, split exponentials,
other ledger entries and whole-program space are not included in logCharge.
Work lists audit exposed integer data, not allocated traces or primitive internals.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem log_work_nat_size_self (n : ℕ) : n.size≤n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem noisy_log_budget (a s b k u : ℕ) (hu : u.size≤2*a+s+7) :
    let A := a+s+b+k+16
    gaussianLogTerms (2*a+s) u (b+2)≤8*A ∧
      GaussianLogWorkBounded (2*a+s) u b (1024*A^2) := by
  let A := a+s+b+k+16
  let e := 2*a+s
  let n := gaussianLogTerms e u (b+2)
  have hA : 16≤A := by dsimp [A];omega
  have he : e≤2*A := by dsimp [e,A];omega
  have hb : b≤A := by dsimp [A];omega
  have huA : u.size≤2*A := by dsimp [A];omega
  have hh : (u.size+e+1).size≤4*A+1 :=
    (log_work_nat_size_self _).trans (by omega)
  have hn : n≤6*A := by dsimp [n,gaussianLogTerms];omega
  have hn2 : n+2≤8*A := by omega
  have hns : (n+2).size≤8*A := (log_work_nat_size_self _).trans hn2
  have hleft : u.size+(n+2).size+3≤11*A := by omega
  have hright : (n+2).size+4≤9*A := by omega
  have htail : b+(u.size+e+1).size+u.size+4≤8*A := by omega
  have hmulL := Nat.mul_le_mul hn2 hleft
  have hmulR := Nat.mul_le_mul hn2 hright
  have hW : gaussianIntegerLogBits e u b≤1024*A^2 := by
    change (n+2)*(u.size+(n+2).size+3)+(n+2)*((n+2).size+4)+b+
      (u.size+e+1).size+u.size+4≤_
    nlinarith [sq_nonneg (A-1:ℤ)]
  have hw := gaussian_integer_log_work_bits e u b
  exact ⟨hn.trans (by omega),
    ⟨fun i hi z hz => (hw.1 i hi z hz).trans hW,
      fun i hi z hz => (hw.2.1 i hi z hz).trans hW,
      fun z hz => (hw.2.2 z hz).trans hW⟩⟩

private theorem noisy_log_headers (a s b k : ℕ) :
    let A := a+s+b+k+16
    (2*a+s).size≤1024*A^2 ∧ b.size≤1024*A^2 ∧ (2^k:ℕ).size≤1024*A^2 := by
  let A := a+s+b+k+16
  have hA : 16≤A := by dsimp [A];omega
  have he : 2*a+s≤2*A := by dsimp [A];omega
  have hb : b≤2*A := by dsimp [A];omega
  have hk : k+1≤2*A := by dsimp [A];omega
  have hW : 2*A≤1024*A^2 := by nlinarith
  refine ⟨(log_work_nat_size_self _).trans (he.trans hW),
    (log_work_nat_size_self _).trans (hb.trans hW),?_⟩
  rw [Nat.size_pow]
  exact hk.trans hW

private theorem noisy_log_point (a s b k : ℕ) (x : GaussianDyadicScalar) (y : ℂ)
    (hy : ‖y‖≤1) (hxy : ‖gaussianScalarDecode a x-y‖≤1/(2:ℝ)^(s+b+6)) :
    let A := a+s+b+k+16
    let V := 2*a+s+7
    let D := gaussianIntegerDefect a s x
    ‖gaussianScalarDecode a x‖≤2 ∧
    (∀ z ∈ gaussianDefectWork a s x, z.natAbs.size≤V) ∧ D.toNat.size≤V ∧
    gaussianLogTerms (2*a+s) D.toNat (b+2)≤8*A ∧
    GaussianLogWorkBounded (2*a+s) D.toNat b (1024*A^2) := by
  let V := 2*a+s+7
  let D := gaussianIntegerDefect a s x
  have he : ‖gaussianScalarDecode a x-y‖≤1 := hxy.trans (by
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : (1:ℝ)≤2^(s+b+6)))
  have hx : ‖gaussianScalarDecode a x‖≤(2:ℝ) := by
    have hh := norm_add_le (gaussianScalarDecode a x-y) y
    rw [sub_add_cancel] at hh
    linarith
  have hnum := gaussian_scalar_numerator_bound a 2 x hx
  have hscalar : GaussianScalarBound x (2^(a+2*1)) := by
    have hp : (2:ℕ)^a*2≤2^(a+2*1) := by rw [pow_add];norm_num
    exact ⟨hnum.1.trans hp,hnum.2.trans hp⟩
  have hw : ∀ z ∈ gaussianDefectWork a s x, z.natAbs.size≤V := by
    simpa only [V,show 4*1+3=7 by decide,Nat.add_assoc] using gaussian_defect_integer_bits a 1 s x hscalar
  have hd : D.natAbs.size≤V := hw _ (by simp [D,gaussianDefectWork])
  have hu : D.toNat.size≤V := by
    have hnat : D.toNat≤D.natAbs := by
      have hh := Int.toNat_add_toNat_neg_eq_natAbs D
      omega
    exact (Nat.size_le_size hnat).trans hd
  have hb := noisy_log_budget a s b k D.toNat hu
  exact ⟨hx,hw,hu,hb.1,hb.2⟩

/-- Stop at this actual log record before its stages projection. -/
def tableExpPreparedLogView (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) : GaussianLogControlStages d p.k :=
  let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous
  r.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous

private theorem log_work_stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous=gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

/-- Whole actual log-fee identity. It holds even for a nonpositive defect.
Only later numeric applicability uses true-P accuracy/positivity. -/
theorem table_exp_prepared_log_charge (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
    let us := ds.map Int.toNat
    let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
    (tableExpPreparedLogView d p source).logCharge=
      (2^p.k:ℕ).size+8+(∑ j : Fin (2^p.k),
        ((gaussianScanIntToNat ds[j.val]).charge+
          8*(j.val.size+ds[j.val].natAbs.size+us[j.val].size+8)))+logs.previous.charge := by
  dsimp only
  rw [gaussian_log_array_live_previous,table_exp_prepared_first_value]
  dsimp only [tableExpPreparedLogView]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [log_work_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_lifetime_positive_previous,
    gaussian_fft_control_positive_value,(gaussian_fft_direct_storage_correct _ _).2,
    gaussian_binary_positive_value,Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,
    gaussianBinaryDefectSetup,gaussian_binary_defect_core_value,gaussianScanIntToNat,
    Vector.getElem_ofFn,Vector.getElem_map,Vector.map_map,Function.comp_def,generalFloorIntegerSamples]

/-- The retained ledger reads this exact body-local log scope. No second
producer or unrelated accurate log array is used to transfer charges. -/
theorem table_exp_retained_log_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
    let us := ds.map Int.toNat
    let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
    w.ledger.logCharge=(2^p.k:ℕ).size+8+(∑ j : Fin (2^p.k),
      ((gaussianScanIntToNat ds[j.val]).charge+
        8*(j.val.size+ds[j.val].natAbs.size+us[j.val].size+8)))+logs.previous.charge := by
  dsimp only
  have hv : (tableExpRetainedRun d t input).ledger.logCharge=
      (tableExpPreparedLogView d (gramCauchyDegreePlan d t).value
        (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).logCharge := rfl
  rw [hv,table_exp_retained_stages_value]
  exact table_exp_prepared_log_charge d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values

private theorem noisy_log_input_charge (a s b k : ℕ) (ds : Vector ℤ (2^k))
    (hd : ∀ j : Fin (2^k), ds[j.val].natAbs.size≤2*a+s+7) :
    let A := a+s+b+k+16
    (2^k:ℕ).size+8+(∑ j : Fin (2^k), ((gaussianScanIntToNat ds[j.val]).charge+
      8*(j.val.size+ds[j.val].natAbs.size+(ds[j.val].toNat).size+8)))≤64*(2^k+1)*A := by
  let A := a+s+b+k+16
  have hA : 16≤A := by dsimp [A];omega
  have hk : k+9≤A := by dsimp [A];omega
  have hV : 2*a+s+7≤2*A := by dsimp [A];omega
  have hc (j : Fin (2^k)) : (gaussianScanIntToNat ds[j.val]).charge+
      8*(j.val.size+ds[j.val].natAbs.size+(ds[j.val].toNat).size+8)≤64*A := by
    have hj : j.val.size≤k := Nat.size_le.mpr j.isLt
    have hu : (ds[j.val].toNat).size≤ds[j.val].natAbs.size := by
      apply Nat.size_le_size
      have h := Int.toNat_add_toNat_neg_eq_natAbs ds[j.val]
      omega
    have hh := hd j
    change ds[j.val].natAbs.size+1+8*(j.val.size+ds[j.val].natAbs.size+(ds[j.val].toNat).size+8)≤_
    omega
  have hsum : (∑ j : Fin (2^k), ((gaussianScanIntToNat ds[j.val]).charge+
      8*(j.val.size+ds[j.val].natAbs.size+(ds[j.val].toNat).size+8)))≤(2^k)*(64*A) := by
    calc
      _ ≤ ∑ _j : Fin (2^k), 64*A := Finset.sum_le_sum (fun j _ => hc j)
      _ = _ := by simp
  have hhead : (2^k:ℕ).size+8≤A := by rw [Nat.size_pow];omega
  have htotal : (2^k:ℕ).size+8+(∑ j : Fin (2^k), ((gaussianScanIntToNat ds[j.val]).charge+
      8*(j.val.size+ds[j.val].natAbs.size+(ds[j.val].toNat).size+8)))≤64*(2^k+1)*A := by
    nlinarith
  exact htotal

/-- Parameter-only word and charge bounds for this run's finite-log scope.
The raw defect audit includes pre-subtraction products; the charge conclusion
includes toNat/read/header and log-array scans, NOT defect arithmetic or FFTs. -/
theorem table_exp_noisy_log_work (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
    let us := ds.map Int.toNat
    let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
    let A := p.first+p.s+p.log+p.k+16
    let V := 2*p.first+p.s+7
    (∀ j : Fin (2^p.k), ‖gaussianScalarDecode p.first stages.first.binary.run.values[j.val]‖≤2 ∧
      (∀ z ∈ gaussianDefectWork p.first p.s stages.first.binary.run.values[j.val], z.natAbs.size≤V) ∧
      0<ds[j.val] ∧ (us[j.val]:ℤ)=ds[j.val] ∧ us[j.val].size≤V ∧
      gaussianLogTerms (2*p.first+p.s) us[j.val] (p.log+2)≤8*A ∧
      GaussianLogWorkBounded (2*p.first+p.s) us[j.val] p.log (1024*A^2)) ∧
    logs.previous=gaussianScanLogArray (2*p.first+p.s) p.log us ∧
    logs.previous.charge≤262144*(2^p.k+1)*(8*A+1)*(1024*A^2+16)^2 ∧
    w.ledger.logCharge≤64*(2^p.k+1)*A+262144*(2^p.k+1)*(8*A+1)*(1024*A^2+16)^2 := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let w := tableExpRetainedRun d t input
  let stages := tableExpRetainedStages d t input
  let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
  let us := ds.map Int.toNat
  let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
  let A := p.first+p.s+p.log+p.k+16
  let V := 2*p.first+p.s+7
  obtain ⟨_hplan,_hprec,_hfirst,_hsecond,_hcoverage,hfirstLog⟩ :=
    table_exp_noisy_first_log d t input P δ hδ hdegree hP hnoise hbudget
  have hpoint (j : Fin (2^p.k)) : ‖gaussianScalarDecode p.first stages.first.binary.run.values[j.val]‖≤2 ∧
      (∀ z ∈ gaussianDefectWork p.first p.s stages.first.binary.run.values[j.val], z.natAbs.size≤V) ∧
      0<ds[j.val] ∧ (us[j.val]:ℤ)=ds[j.val] ∧ us[j.val].size≤V ∧
      gaussianLogTerms (2*p.first+p.s) us[j.val] (p.log+2)≤8*A ∧
      GaussianLogWorkBounded (2*p.first+p.s) us[j.val] p.log (1024*A^2) := by
    let x := stages.first.binary.run.values[j.val]
    let z := (Complex.exp ((2*Real.pi/(2^p.k:ℕ):ℝ)*Complex.I))^j.val
    have hz : ‖z‖=1 := by dsimp [z];rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
    have h := hfirstLog j
    have hp := noisy_log_point p.first p.s p.log p.k x (P.eval z) (hP z hz) h.1
    have hu : us[j.val]=(gaussianIntegerDefect p.first p.s x).toNat := by
      simp only [us,ds,Vector.getElem_map,x]
    refine ⟨hp.1,hp.2.1,?_,?_,?_,?_,?_⟩
    · simpa only [ds,Vector.getElem_map] using h.2.1
    · simpa only [us,ds,Vector.getElem_map] using h.2.2.1
    · rw [hu];exact hp.2.2.1
    · rw [hu];exact hp.2.2.2.1
    · rw [hu];exact hp.2.2.2.2
  obtain ⟨hheadE,hheadB,hheadN⟩ := noisy_log_headers p.first p.s p.log p.k
  have harray : logs.previous.charge≤262144*(2^p.k+1)*(8*A+1)*(1024*A^2+16)^2 := by
    rw [show logs.previous=gaussianScanLogArray (2*p.first+p.s) p.log us from gaussian_log_array_live_previous _ _ _ _]
    apply gaussian_scan_log_array_charge _ _ _ _ _ _ hheadE hheadB hheadN
    intro j
    exact ⟨(hpoint j).2.2.2.2.2.1,(hpoint j).2.2.2.2.2.2⟩
  refine ⟨hpoint,gaussian_log_array_live_previous _ _ _ _,harray,?_⟩
  have hd : ∀ j : Fin (2^p.k), ds[j.val].natAbs.size≤2*p.first+p.s+7 := by
    intro j
    exact (hpoint j).2.1 _ (by simp [ds,gaussianDefectWork])
  have hinput : (2^p.k:ℕ).size+8+(∑ j : Fin (2^p.k),
      ((gaussianScanIntToNat ds[j.val]).charge+
        8*(j.val.size+ds[j.val].natAbs.size+us[j.val].size+8)))≤64*(2^p.k+1)*A := by
    simpa only [us,Vector.getElem_map] using noisy_log_input_charge p.first p.s p.log p.k ds hd
  have hfee : w.ledger.logCharge=(2^p.k:ℕ).size+8+(∑ j : Fin (2^p.k),
      ((gaussianScanIntToNat ds[j.val]).charge+
        8*(j.val.size+ds[j.val].natAbs.size+us[j.val].size+8)))+logs.previous.charge :=
    table_exp_retained_log_charge d t input
  exact hfee.trans_le (Nat.add_le_add hinput harray)

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
