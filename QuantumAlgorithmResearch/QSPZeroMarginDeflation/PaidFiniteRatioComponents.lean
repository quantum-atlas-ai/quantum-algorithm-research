import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioNonlinear
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioFFT
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioProducts
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def paidRatioSetupCharge (p : GaussianParameterValues) : ℕ :=
  let c := gaussianScanNatAdd p.first p.last
  let e := gaussianScanNatAdd p.first p.first
  let B := gaussianScanNatAdd p.s 2
  (p.k+1)+(p.first+1)+(p.log+1)+(p.half+1)+(p.last+1)+(c.value+1)+
    (e.value+1)+e.charge+B.charge+c.charge+32

def paidRatioMoveCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  p.first+p.log+p.half+(p.first+p.last)+4+∑ j : Fin (2^p.k),
    (gaussianFFTMoveCharge p.k (strictRetainedPadding d p input).values[j.val]+
     gaussianFFTMoveCharge p.k (strictRetainedLogs d p input).2.previous.values[j.val]+
     gaussianFFTMoveCharge p.k (paidRatioProductValues d p input)[j.val])

def paidRatioExtract (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianBinaryExtract d p.k p.exponent (paidRatioFourth d p input).previous.previous.binary.run.values

def paidRatioOtherCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  (gaussianBinarySourceArray d p.first input).charge+paidRatioSetupCharge p+
    (strictRetainedBins d p input).charge+(strictRetainedPadding d p input).charge+
    paidRatioMoveCharge d p input+(paidRatioExtract d p input).charge+
    (gaussianBoundarySeal (paidRatioExtract d p input).output).charge

private theorem ratio_generic_point_copy_fee (A a k : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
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


private theorem ratio_generic_other_fee (A d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d)
    (hA : 16≤A) (ha : p.first≤32*A) (hq : p.log≤32*A) (hc : p.half≤32*A)
    (hb : p.last≤32*A) (hcs : p.first+p.last≤32*A) (he : p.exponent≤32*A) (hs : p.s≤A) (hk : p.k≤A)
    (hfit : d+1≤2^p.k)
    (hi1 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (128*A))
    (hi2 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (128*A))
    (hi4 : ∀ j : Fin (2^p.k), GaussianScalarBits
      (paidRatioProductValues d p input)[j.val] (128*A))
    (ho2 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedSecond d p input).previous.previous.binary.run.values[j.val] (164*A))
    (ho4 : ∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioFourth d p input).previous.previous.binary.run.values[j.val] (164*A)) :
    paidRatioOtherCharge d p input ≤ (2:ℕ)^40*((gaussianArrayPayload input)^2+2^p.k*A^2) := by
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
  have hsetup : paidRatioSetupCharge p≤(2:ℕ)^20*B := by
    have hh : paidRatioSetupCharge p≤1024*A := by
      dsimp only [paidRatioSetupCharge,gaussianScanNatAdd]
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
  have hmove : paidRatioMoveCharge d p input≤(2:ℕ)^20*B := by
    have hpoint (j : Fin (2^p.k)) :
        gaussianFFTMoveCharge p.k (strictRetainedPadding d p input).values[j.val]+
        gaussianFFTMoveCharge p.k (strictRetainedLogs d p input).2.previous.values[j.val]+
        gaussianFFTMoveCharge p.k (paidRatioProductValues d p input)[j.val]≤8192*A := by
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
         gaussianFFTMoveCharge p.k (paidRatioProductValues d p input)[j.val]))≤8192*N*A := by
      calc
        _ ≤ ∑ _j : Fin (2^p.k), 8192*A := Finset.sum_le_sum (fun j _ => hpoint j)
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; dsimp [N]; ring
    dsimp only [paidRatioMoveCharge]
    norm_num only [Nat.reducePow]
    nlinarith only [hsum,ha,hq,hc,hb,hAB,hNAB,hA]
  have hextract : (paidRatioExtract d p input).charge≤(2:ℕ)^20*B := by
    have hf := (gaussian_binary_extract_certificate d p.k p.exponent
      (paidRatioFourth d p input).previous.previous.binary.run.values hfit).2 (164*A) ho4
    change (paidRatioExtract d p input).charge≤64*(d+1)*(164*A+p.k+p.exponent.size+(d+1).size+4) at hf
    have ht : 164*A+p.k+p.exponent.size+(d+1).size+4≤200*A := by omega
    have hm : 64*(d+1)*(164*A+p.k+p.exponent.size+(d+1).size+4)≤64*N*(200*A) := by gcongr
    norm_num only [Nat.reducePow]
    nlinarith only [hf,hm,hNAB]
  have hseal : (gaussianBoundarySeal (paidRatioExtract d p input).output).charge≤(2:ℕ)^20*B := by
    have hf := (gaussian_boundary_seal_certificate d (paidRatioExtract d p input).output).2
    have hprec : (paidRatioExtract d p input).output.precision=p.exponent := rfl
    rw [hprec] at hf
    norm_num only [Nat.reducePow]
    nlinarith only [hf,hase,he,hD,hk,hAB,hA]
  dsimp only [paidRatioOtherCharge]
  change _≤(2:ℕ)^40*B
  norm_num only [Nat.reducePow] at hsource hsetup hbins hpad hmove hextract hseal ⊢
  omega




theorem paid_finite_ratio_actual_other_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    paidRatioOtherCharge d (paidFiniteRatioPlan d u t).value input≤
      (2:ℕ)^44*((gaussianArrayPayload input)^2+2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^2) := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  let M := 4*A
  have h := paid_finite_ratio_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hm : 16≤M := by dsimp [M]; omega
  have hk : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have hkA : p.k≤A := h.2.2.2.2.1
  have hs : p.s≤A := h.2.2.2.2.2.1
  have ha : p.first≤32*A := h.2.2.2.2.2.2.2.1
  have hq : p.log≤32*A := h.2.2.2.2.2.2.2.2.1
  have hc : p.half≤32*A := h.2.2.2.2.2.2.2.2.2.1
  have hb : p.last≤32*A := h.2.2.2.2.2.2.2.2.2.2.1
  have hcs : p.first+p.last≤32*A := h.2.2.2.2.2.2.2.2.2.2.2.1
  have he : p.exponent≤32*A := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit : d+1≤2^p.k := by
    have hf : 2*d<2^(strictFiniteRatioGrid d u t) := h.2.2.2.1
    rw [← hk] at hf
    omega
  have hi := paid_finite_ratio_actual_stage_budgets d u t input hP
  have hi1 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (128*M) := by
    intro j
    exact ⟨(hi.1 j).1.trans (by dsimp [M]; omega),(hi.1 j).2.trans (by dsimp [M]; omega)⟩
  have hi2 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (128*M) := by
    intro j
    exact ⟨(hi.2.2.1 j).1.trans (by dsimp [M]; omega),(hi.2.2.1 j).2.trans (by dsimp [M]; omega)⟩
  have hi4 : ∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioProductValues d p input)[j.val] (128*M) := by
    intro j
    exact ⟨(hi.2.2.2.2.2.2 j).1.trans (by dsimp [M]; omega),(hi.2.2.2.2.2.2 j).2.trans (by dsimp [M]; omega)⟩
  have h2 := (strict_retained_fft_output_bits p.log p.k (128*A) (strictRetainedLogs d p input).2.previous.values hi.2.2.1).2
  have h4 := (strict_retained_fft_output_bits (p.first+p.last) p.k (293*A) (paidRatioProductValues d p input) hi.2.2.2.2.2.2).2
  have ho2 : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedSecond d p input).previous.previous.binary.run.values[j.val] (164*M) := by
    intro j
    exact ⟨(h2 j).1.trans (by dsimp [M]; omega),(h2 j).2.trans (by dsimp [M]; omega)⟩
  have ho4 : ∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioFourth d p input).previous.previous.binary.run.values[j.val] (164*M) := by
    intro j
    exact ⟨(h4 j).1.trans (by dsimp [M]; omega),(h4 j).2.trans (by dsimp [M]; omega)⟩
  have hf := ratio_generic_other_fee M d p input hm (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) (by dsimp [M]; omega) (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) (by dsimp [M]; omega) hfit hi1 hi2 hi4 ho2 ho4
  apply hf.trans
  rw [hk]
  dsimp only [M]
  norm_num only [Nat.reducePow]
  nlinarith

theorem paid_finite_ratio_actual_point_copy_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (paidFiniteRatioPlan d u t).value
    (∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input≤
      (2:ℕ)^37*2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^2 := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  have h := paid_finite_ratio_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have ha : p.first≤32*A := h.2.2.2.2.2.2.2.1
  have hkA : p.k≤A := h.2.2.2.2.1
  have hk : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have hw := (paid_finite_ratio_actual_stage_budgets d u t input hP).2.1
  let xs := (strictRetainedFirst d p input).previous.previous.binary.run.values
  have hds : strictRetainedDefects d p input=xs.map (gaussianBinaryDefectCore 1 ((2:ℤ)^(2*p.first))) := by
    simp only [strictRetainedDefects,Vector.map_map,Function.comp_def,gaussian_defect_live_previous,
      show p.first+p.first=2*p.first by omega]
    rfl
  have hg := ratio_generic_point_copy_fee A p.first p.k xs hA ha hkA hw
  dsimp only [strictRetainedCopyCharge,strictRetainedCopies]
  rw [hds]
  exact hg.trans_eq (by rw [hk])

theorem paid_finite_ratio_actual_negative_product_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (paidFiniteRatioPlan d u t).value
    paidRatioNegativeCharge p.k (strictRetainedThird d p input).previous.previous.binary.run.values+
      paidRatioProductCharge p.k (strictRetainedFirst d p input).previous.previous.binary.run.values
        (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values≤
      (2:ℕ)^34*2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^2 := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hkA : p.k≤A := (paid_finite_ratio_plan_certificate d u t).2.2.2.2.1
  have hk : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have hi := paid_finite_ratio_actual_stage_budgets d u t input hP
  have hh := paid_finite_ratio_actual_prefix_budget d u t input hP
  change ∀ j : Fin (2^p.k), _ ∧ GaussianScalarBits (strictRetainedThird d p input).previous.previous.binary.run.values[j.val] (128*A) ∧ _ at hh
  have hn := paid_ratio_negative_array_fee A p.k (strictRetainedThird d p input).previous.previous.binary.run.values hA hkA (fun j => (hh j).2.1)
  have hp := paid_ratio_product_array_fee A p.k (strictRetainedFirst d p input).previous.previous.binary.run.values
    (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values hA hkA hi.2.1 hi.2.2.2.2.2.1
  have ht : paidRatioNegativeCharge p.k (strictRetainedThird d p input).previous.previous.binary.run.values+
      paidRatioProductCharge p.k (strictRetainedFirst d p input).previous.previous.binary.run.values
        (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values≤(2:ℕ)^34*2^p.k*A^2 := by
    norm_num only [Nat.reducePow] at hn hp ⊢
    nlinarith only [hn,hp]
  exact ht.trans_eq (by rw [hk])

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
