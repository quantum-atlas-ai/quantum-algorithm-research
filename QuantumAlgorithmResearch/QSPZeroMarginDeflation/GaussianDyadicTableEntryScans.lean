import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableAngleScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyScans
set_option backward.isDefEq.respectTransparency false
/-! Complete table-entry scans, with pi supplied once by the table. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem entry_exp_value (p : ℕ) (y : ℤ) :
    (gaussianScanIntegerExp p (0, y) 8 p).value.value = gaussianIntegerDyadicExp p (0, y) 8 p := by
  rw [gaussian_scan_integer_exp_value]
  rfl

theorem gaussian_scan_direct_twiddle_value (pi : GaussianLogFraction) (b level j : ℕ) :
    (gaussianScanDirectTwiddle pi b level j).value = gaussianDirectTwiddle pi b level j := by
  simp only [gaussianScanDirectTwiddle, gaussianScanNatAdd, gaussian_scan_phase_angle_value,
    entry_exp_value, gaussian_scan_phase_finish_value, gaussianDirectTwiddle]

/-- G294: exact total semantics and output bits, for any supplied fraction. -/
theorem gaussian_scan_direct_twiddle_records (pi : GaussianLogFraction) (b level j : ℕ) :
    let r := gaussianScanDirectTwiddle pi b level j
    r.value = gaussianDirectTwiddle pi b level j ∧ GaussianScalarBits r.value (b + 1) := by
  refine ⟨gaussian_scan_direct_twiddle_value pi b level j, ?_⟩
  exact (gaussian_scan_phase_finish_certificate _ b _).2.1

private theorem entry_exp_work_output (p yW : ℕ) (y : ℤ)
    (hw : GaussianExpWorkBounded p (0, y) 8 p yW) :
    GaussianScalarBits (gaussianIntegerDyadicExp p (0, y) 8 p) yW := by
  have h := hw.2.2
  simp only [gaussianIntegerExpWork, List.forall_mem_cons] at h
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private def entry_scan_fee (b level j : ℕ) : ℕ :=
  let p := b + 4
  let pi := gaussianIntegerPi p
  let y := gaussianIntegerPhaseAngle pi p level j
  let e := gaussianIntegerDyadicExp p (0, y) 8 p
  let f := gaussianScanPhaseFinish p b e
  (gaussianScanNatAdd b 4).charge + (gaussianScanPhaseAngle pi p level j).charge +
    (gaussianScanIntegerExp p (0, y) 8 p).charge + f.charge +
    8 * (b.size + level.size + j.size + f.value.1.natAbs.size + f.value.2.natAbs.size + 8)

private theorem entry_scan_fee_eq (b level j : ℕ) :
    (gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j).charge = entry_scan_fee b level j := by
  simp only [gaussianScanDirectTwiddle, entry_scan_fee, gaussianScanNatAdd,
    gaussian_scan_phase_angle_value, entry_exp_value]

/-- G295: the existing complete numerical work table supplies all widths. -/
theorem gaussian_scan_direct_twiddle_charge (b level j W : ℕ)
    (hw : GaussianDirectPhaseWorkBounded b level j W) :
    (gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j).charge ≤
      33554432 * (b + level + 88) * (W + 16) ^ 2 := by
  let p := b + 4
  let pi := gaussianIntegerPi p
  let y := gaussianIntegerPhaseAngle pi p level j
  let e := gaussianIntegerDyadicExp p (0, y) 8 p
  let U := W + 16
  let Q := b + level + 88
  obtain ⟨_h5, _h239, _hpi, ha, ht, hs, hf, _hshift1, _hshift2⟩ := hw
  have hwork : GaussianExpWorkBounded p (0, y) 8 p W := ⟨ht, hs, hf⟩
  have heout := entry_exp_work_output p W y hwork
  change GaussianScalarBits e W at heout
  simp only [gaussianPhaseAngleWork, List.forall_mem_cons] at ha
  obtain ⟨hpn, hpd', hj', _h2, hpw, hlw, _htwice, _hnum, _hden, _hscaled, _hy⟩ := ha
  change pi.numerator.natAbs.size ≤ W at hpn
  have hpd : pi.denominator.size ≤ W := by simpa only [Int.natAbs_natCast] using hpd'
  have hj : j.size ≤ W := by simpa only [Int.natAbs_natCast] using hj'
  have hp : p + 1 ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow] using hpw
  have hl : level + 2 ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow] using hlw
  have hps : p.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hbs : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp only [p] at hp; omega)
  have hls : level.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hb : b + 1 ≤ W := by dsimp only [p] at hp; omega
  have hangle : (gaussianScanPhaseAngle pi p level j).charge ≤ (2 : ℕ) ^ 22 * U ^ 2 := by
    calc
      _ ≤ 65536 * (p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16) ^ 2 :=
        (gaussian_scan_phase_angle_certificate pi p level j).2.2
      _ ≤ 65536 * (8 * U) ^ 2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by dsimp only [U]; omega) 2)
      _ = _ := by ring
  have hexp := gaussian_scan_integer_exp_charge p 8 p W (0, y) hwork
  have hn : gaussianExpTerms 8 (p + 2) + gaussianExpScale 8 + 2 = b + 85 := by
    simp only [gaussianExpTerms, show gaussianExpScale 8 = 5 by decide]
    dsimp only [p]; norm_num
  dsimp only at hexp
  rw [hn] at hexp
  have hexpQ : (gaussianScanIntegerExp p (0, y) 8 p).charge ≤ 4194304 * Q * U ^ 2 := by
    apply hexp.trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [Q]; omega))
  let f := gaussianScanPhaseFinish p b e
  have hfinish := gaussian_scan_phase_finish_certificate p b e
  have hfinishFee : f.charge ≤ (2 : ℕ) ^ 21 * U ^ 2 := by
    calc
      _ ≤ 131072 * (e.1.natAbs.size + e.2.natAbs.size + b + p.size + 16) ^ 2 := hfinish.2.2
      _ ≤ 131072 * (4 * U) ^ 2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by dsimp only [U]; obtain ⟨h1, h2⟩ := heout; omega) 2)
      _ = _ := by ring
  have hlinear : (gaussianScanNatAdd b 4).charge +
      8 * (b.size + level.size + j.size + f.value.1.natAbs.size + f.value.2.natAbs.size + 8) ≤ 256 * U := by
    have h1 := hfinish.2.1.1
    have h2 := hfinish.2.1.2
    change f.value.1.natAbs.size ≤ b + 1 at h1
    change f.value.2.natAbs.size ≤ b + 1 at h2
    dsimp only [gaussianScanNatAdd]
    rw [show (4 : ℕ).size = 3 by decide]
    dsimp only [U]
    omega
  have hunit : U ^ 2 ≤ Q * U ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [Q]; omega)
  have hlin : U ≤ U ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by dsimp only [U]; omega : 1 ≤ U) (by decide : 1 ≤ 2)
  rw [entry_scan_fee_eq]
  change (gaussianScanNatAdd b 4).charge + (gaussianScanPhaseAngle pi p level j).charge +
    (gaussianScanIntegerExp p (0, y) 8 p).charge + f.charge +
    8 * (b.size + level.size + j.size + f.value.1.natAbs.size + f.value.2.natAbs.size + 8) ≤ 33554432 * Q * U ^ 2
  norm_num at hangle hfinishFee ⊢
  nlinarith only [hexpQ, hangle, hfinishFee, hlinear, hunit, hlin, Nat.zero_le (Q * U ^ 2)]

/-- G296: legal indices need no caller-supplied intermediate work bounds. -/
theorem gaussian_scan_direct_twiddle_certificate (b level : ℕ) (j : Fin (2 ^ level)) :
    let r := gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val
    r.value = gaussianDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val ∧
    GaussianScalarBits r.value (b + 1) ∧ r.charge ≤ (2 : ℕ) ^ 46 * (b + level + 88) ^ 5 := by
  have h := gaussian_scan_direct_twiddle_records (gaussianIntegerPi (b + 4)) b level j.val
  refine ⟨h.1, h.2, ?_⟩
  let S := b + level + 88
  have hS : 88 ≤ S := by dsimp only [S]; omega
  have hw := gaussian_direct_phase_work_bits b level j
  have hf := gaussian_scan_direct_twiddle_charge b level j.val (gaussianDirectPhaseBits b level) hw
  have hW : gaussianDirectPhaseBits b level + 16 ≤ 1024 * S ^ 2 := by
    have hs : (b + level + 80) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
    dsimp only [gaussianDirectPhaseBits]
    nlinarith only [hs, hS]
  calc
    _ ≤ 33554432 * S * (gaussianDirectPhaseBits b level + 16) ^ 2 := hf
    _ ≤ 33554432 * S * (1024 * S ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)
    _ = (2 : ℕ) ^ 45 * S ^ 5 := by ring
    _ ≤ (2 : ℕ) ^ 46 * S ^ 5 := Nat.mul_le_mul_right _ (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
