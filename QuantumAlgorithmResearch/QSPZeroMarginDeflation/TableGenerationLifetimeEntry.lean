import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeAngle
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeFinish
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeBounds
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem table_generation_entry_previous (pi : GaussianLogFraction) (b level j : ℕ) :
    (tableGenerationEntry pi b level j).previous = gaussianTableExpEntry pi b level j := by
  simp only [tableGenerationEntry,gaussianTableExpEntry,gaussianScanNatAdd,
    table_generation_angle_previous,table_generation_finish_previous]

/-- G471: same exp and same final pair, with both covered by the entry. -/
theorem table_generation_entry_records : ∀ (pi : GaussianLogFraction) (b level j : ℕ),
  let r := tableGenerationEntry pi b level j
  r.previous = gaussianTableExpEntry pi b level j ∧ r.previous.expScalarPeak ≤ r.peak ∧
  tableGenerationPairWords r.previous.previous.value ≤ r.peak := by
  intro pi b level j
  refine ⟨table_generation_entry_previous pi b level j,?_,?_⟩
  all_goals dsimp only [tableGenerationEntry]; omega

private theorem entry_numeric_envelope (i a aw e ew f out : ℕ)
    (ha : aw ≤ a) (he : ew ≤ e) (hf : out ≤ f) :
    i + max a (aw + max e (ew + max f out)) ≤ i + a + e + f := by omega

theorem table_generation_entry_upper (pi : GaussianLogFraction) (b level j : ℕ) :
    let p := b+4
    let y := gaussianIntegerPhaseAngle pi p level j
    let e := gaussianTableFullExp p (0,y) 8 p
    let f := tableGenerationFinish b e.previous.value.value
    (tableGenerationEntry pi b level j).peak ≤
      b.size+level.size+j.size+pi.numerator.natAbs.size+pi.denominator.size+p.size+8+
        (tableGenerationAngle pi p level j).peak+e.peak+f.peak := by
  dsimp only
  have ha := (table_generation_angle_resident pi (b+4) level j).2
  rw [table_generation_angle_previous,gaussian_scan_phase_angle_value] at ha
  have he := (gaussian_exp_lifetime_resident (b+4) 8 (b+4)
    (0,gaussianIntegerPhaseAngle pi (b+4) level j)).2
  have hf := (table_generation_finish_resident b
    (gaussianTableFullExp (b+4) (0,gaussianIntegerPhaseAngle pi (b+4) level j) 8 (b+4)).previous.value.value).2
  dsimp only [tableGenerationEntry,gaussianScanNatAdd]
  simp only [table_generation_angle_previous,gaussian_scan_phase_angle_value]
  exact entry_numeric_envelope _ _ _ _ _ _ _ ha he hf

private theorem entry_exp_bits (p W : ℕ) (y : ℤ)
    (hw : GaussianExpWorkBounded p (0,y) 8 p W) :
    GaussianScalarBits (gaussianTableFullExp p (0,y) 8 p).previous.value.value W := by
  have hh := hw.2.2
  simp only [gaussianIntegerExpWork,List.forall_mem_cons] at hh
  rw [table_full_exp_previous,gaussian_scan_integer_exp_value]
  exact ⟨hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1⟩

private theorem entry_angle_widths (pi : GaussianLogFraction) (p level j W : ℕ)
    (ha : ∀ z ∈ gaussianPhaseAngleWork pi p level j, z.natAbs.size ≤ W) :
    pi.numerator.natAbs.size ≤ W ∧ pi.denominator.size ≤ W ∧ j.size ≤ W ∧ p+1 ≤ W ∧ level+2 ≤ W := by
  simp only [gaussianPhaseAngleWork,List.forall_mem_cons] at ha
  obtain ⟨hpn,hpd,hj,_,hp,hl,_,_,_,_,_⟩ := ha
  refine ⟨hpn,?_,?_,?_,?_⟩
  · simpa only [Int.natAbs_natCast] using hpd
  · simpa only [Int.natAbs_natCast] using hj
  · simpa only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl,Nat.size_pow] using hp
  · simpa only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl,Nat.size_pow] using hl

private theorem entry_angle_bounded (pi : GaussianLogFraction) (p level j W : ℕ)
    (hpn : pi.numerator.natAbs.size ≤ W) (hpd : pi.denominator.size ≤ W)
    (hj : j.size ≤ W) (hp : p+1 ≤ W) (hl : level+2 ≤ W) :
    (tableGenerationAngle pi p level j).peak ≤ (2:ℕ)^26*(W+32)^2 := by
  apply (table_generation_angle_bound pi p level j).trans
  have harg : p+level+j.size+pi.numerator.natAbs.size+pi.denominator.size+16 ≤ 8*(W+32) := by omega
  calc
    _ ≤ (2:ℕ)^20*(8*(W+32))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 2)
    _ = _ := by ring

private theorem entry_finish_bounded (b W : ℕ) (x : GaussianDyadicScalar)
    (hb : b ≤ W) (hx : GaussianScalarBits x W) :
    (tableGenerationFinish b x).peak ≤ (2:ℕ)^24*(W+32)^2 := by
  apply (table_generation_finish_bound b x).trans
  have harg : x.1.natAbs.size+x.2.natAbs.size+b+16 ≤ 4*(W+32) := by obtain ⟨h1,h2⟩ := hx; omega
  calc
    _ ≤ (2:ℕ)^20*(4*(W+32))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 2)
    _ = _ := by ring

private theorem entry_exp_bounded (b W : ℕ) (y : ℤ)
    (hw : GaussianExpWorkBounded (b+4) (0,y) 8 (b+4) W) :
    (gaussianTableFullExp (b+4) (0,y) 8 (b+4)).peak ≤
      128*(b+85)*(W+32)+(2:ℕ)^20*(W+32)^2 := by
  have h := (gaussian_exp_lifetime_work_certificate (b+4) 8 (b+4) W (0,y) hw).2
  have hn : gaussianExpTerms 8 (b+4+2)+gaussianExpScale 8+2 = b+85 := by
    simp only [gaussianExpTerms,show gaussianExpScale 8=5 by decide]; omega
  rw [hn] at h; exact h

private theorem entry_sum_bound (I a e f b W : ℕ)
    (hi : I ≤ 8*(W+32)) (ha : a ≤ (2:ℕ)^26*(W+32)^2)
    (he : e ≤ 128*(b+85)*(W+32)+(2:ℕ)^20*(W+32)^2)
    (hf : f ≤ (2:ℕ)^24*(W+32)^2) :
    I+a+e+f ≤ 128*(b+85)*(W+32)+(2:ℕ)^28*(W+32)^2 := by
  have hl : W+32 ≤ (W+32)^2 := by nlinarith
  norm_num at ha he hf ⊢
  omega

private theorem entry_generic_bound (pi : GaussianLogFraction) (b level j W : ℕ)
    (hpn : pi.numerator.natAbs.size ≤ W) (hpd : pi.denominator.size ≤ W)
    (hj : j.size ≤ W) (hp : b+4+1 ≤ W) (hl : level+2 ≤ W)
    (work : GaussianExpWorkBounded (b+4) (0,gaussianIntegerPhaseAngle pi (b+4) level j) 8 (b+4) W) :
    (tableGenerationEntry pi b level j).peak ≤ 128*(b+85)*(W+32)+(2:ℕ)^28*(W+32)^2 := by
  have hbW : b ≤ W := ((Nat.le_add_right b 4).trans (Nat.le_add_right (b+4) 1)).trans hp
  have hI : b.size+level.size+j.size+pi.numerator.natAbs.size+pi.denominator.size+(b+4).size+8 ≤ 8*(W+32) := by
    clear work
    have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
    have hls : level.size ≤ level := Nat.size_le.mpr Nat.lt_two_pow_self
    have hps : (b+4).size ≤ b+4 := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  let y := gaussianIntegerPhaseAngle pi (b+4) level j
  have ha := entry_angle_bounded pi (b+4) level j W hpn hpd hj hp hl
  have he := entry_exp_bounded b W y work
  have hf := entry_finish_bounded b W (gaussianTableFullExp (b+4) (0,y) 8 (b+4)).previous.value.value
    hbW (entry_exp_bits (b+4) W y work)
  have hsum := entry_sum_bound
    (b.size+level.size+j.size+pi.numerator.natAbs.size+pi.denominator.size+(b+4).size+8)
    (tableGenerationAngle pi (b+4) level j).peak
    (gaussianTableFullExp (b+4) (0,y) 8 (b+4)).peak
    (tableGenerationFinish b (gaussianTableFullExp (b+4) (0,y) 8 (b+4)).previous.value.value).peak
    b W hI ha he hf
  have hr := table_generation_entry_upper pi b level j
  dsimp only [y] at hsum
  exact hr.trans hsum

private theorem table_entry_work_bound (b level j W : ℕ)
    (hw : GaussianDirectPhaseWorkBounded b level j W) :
    (tableGenerationEntry (gaussianIntegerPi (b+4)) b level j).peak ≤
      128*(b+85)*(W+32)+(2:ℕ)^28*(W+32)^2 := by
  obtain ⟨_,_,_,ha,ht,hs,hf,_,_⟩ := hw
  have h := entry_angle_widths (gaussianIntegerPi (b+4)) (b+4) level j W ha
  exact entry_generic_bound _ b level j W h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ⟨ht,hs,hf⟩

/-- G472: actual legal entries need no intermediate word-width assumptions. -/
theorem table_generation_entry_certificate : ∀ (b level : ℕ) (j : Fin (2^level)),
  let r := tableGenerationEntry (gaussianIntegerPi (b+4)) b level j.val
  r.previous = gaussianTableExpEntry (gaussianIntegerPi (b+4)) b level j.val ∧
  GaussianScalarBits r.previous.previous.value (b+1) ∧
  r.previous.previous.charge ≤ (2:ℕ)^46*(b+level+88)^5 ∧
  r.peak ≤ (2:ℕ)^56*(b+level+88)^4 := by
  intro b level j
  have he := table_generation_entry_previous (gaussianIntegerPi (b+4)) b level j.val
  have ho := table_exp_entry_certificate b level j
  refine ⟨he,?_,?_,?_⟩
  · rw [he]; exact ho.2.1
  · rw [he]; exact ho.2.2.1
  · let S := b+level+88
    have hS : 88 ≤ S := by dsimp only [S]; omega
    have h := table_entry_work_bound b level j.val (gaussianDirectPhaseBits b level) (gaussian_direct_phase_work_bits b level j)
    have hW : gaussianDirectPhaseBits b level+32 ≤ 1024*S^2 := by
      have hs := Nat.pow_le_pow_left (show b+level+80 ≤ S by dsimp only [S]; omega) 2
      dsimp only [gaussianDirectPhaseBits]; nlinarith only [hs,hS]
    have hQ : b+85 ≤ S := by dsimp only [S]; omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hQ) hW
    have hs := Nat.mul_le_mul_left ((2:ℕ)^28) (Nat.pow_le_pow_left hW 2)
    have h34 : S^3 ≤ S^4 := pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide)
    apply h.trans; change _ ≤ (2:ℕ)^56*S^4
    nlinarith only [hm,hs,h34,Nat.zero_le (S^4)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
