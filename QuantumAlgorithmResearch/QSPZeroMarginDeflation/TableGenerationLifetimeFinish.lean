import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem table_generation_drop_previous (b : ℕ) (n : ℤ) :
    (tableGenerationDropFour b n).previous = gaussianBinarySourceScalar (b+4) b n := by
  simp only [tableGenerationDropFour, gaussianBinarySourceScalar,
    show ¬ b+4 ≤ b by omega, if_false, Nat.add_sub_cancel_left,
    gaussian_signed_division_live_previous]
  split_ifs <;> rfl

theorem table_generation_drop_bits (b : ℕ) (n : ℤ) :
    (tableGenerationDropFour b n).previous.value.natAbs.size ≤ n.natAbs.size + 1 := by
  dsimp only [tableGenerationDropFour]
  split_ifs with h hn
  · simp
  · simp
  · rw [gaussian_signed_division_live_previous, (gaussian_charged_signed_certificate n 16).1,
      (gaussian_signed_division_correct n 16).1]
    exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs n 16)).trans (Nat.le_succ _)

theorem table_generation_drop_bound (b : ℕ) (n : ℤ) :
    (tableGenerationDropFour b n).peak ≤ 4096 * (n.natAbs.size + b + 16)^2 := by
  have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have he : (b+4).size ≤ b+4 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hr := (gaussian_signed_division_live_certificate n 16).2
  have hv : (gaussianSignedDivisionLive n 16).previous.value.quotient.natAbs.size ≤ n.natAbs.size := by
    rw [gaussian_signed_division_live_previous, (gaussian_charged_signed_certificate n 16).1,
      (gaussian_signed_division_correct n 16).1]
    exact Nat.size_le_size (Int.natAbs_ediv_le_natAbs n 16)
  rw [show (16 : ℕ).size = 5 by decide] at hr
  norm_num at hr
  have hh : n.natAbs.size + 9 ≤ n.natAbs.size + b + 16 := by omega
  have hp := Nat.pow_le_pow_left hh 2
  have hs : n.natAbs.size + b + 16 ≤ (n.natAbs.size + b + 16)^2 := by nlinarith
  dsimp only [tableGenerationDropFour, tableGenerationWord]
  split_ifs with h hn
  · norm_num; nlinarith only [hb,he,hs,Nat.zero_le ((n.natAbs.size+b+16)^2)]
  · norm_num; nlinarith only [hb,he,hs,Nat.zero_le ((n.natAbs.size+b+16)^2)]
  · rw [add_max]
    apply max_le <;> nlinarith only [hr,hp,hb,he,hv,hs,Nat.zero_le ((n.natAbs.size+b+16)^2)]

theorem table_generation_clip_previous (lo hi n : ℤ) :
    (tableGenerationClip lo hi n).previous = gaussianScanClip lo hi n := rfl

theorem table_generation_clip_bound (lo hi n : ℤ) :
    (tableGenerationClip lo hi n).peak ≤ 8*(lo.natAbs.size+hi.natAbs.size+n.natAbs.size+4) := by
  dsimp only [tableGenerationClip, tableGenerationWord]
  simp only [min_def, max_def]
  split_ifs <;> omega

theorem table_generation_clamp_previous (b : ℕ) (x : GaussianDyadicScalar) :
    (tableGenerationClamp b x).previous = gaussianScanClampPair b x := rfl

theorem table_generation_clamp_bits (b : ℕ) (x : GaussianDyadicScalar) :
    GaussianScalarBits (tableGenerationClamp b x).previous.value (b+1) :=
  (gaussian_scan_clamp_pair_certificate b x).2.1

theorem table_generation_clamp_bound (b : ℕ) (x : GaussianDyadicScalar) :
    (tableGenerationClamp b x).peak ≤ 128*(x.1.natAbs.size+x.2.natAbs.size+b+16) := by
  have h1 := table_generation_clip_bound (-((2:ℤ)^b)) ((2:ℤ)^b) x.1
  have h2 := table_generation_clip_bound (-((2:ℤ)^b)) ((2:ℤ)^b) x.2
  have hb := table_generation_clamp_bits b x
  have hs : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp : ((2:ℤ)^b).natAbs.size = b+1 := by norm_num [Int.natAbs_pow,Nat.size_pow]
  simp only [Int.natAbs_neg, hp] at h1 h2
  dsimp only [GaussianScalarBits, tableGenerationClamp] at hb
  simp only [gaussian_scan_pow2_value, gaussianScanNatCast, gaussianScanIntNeg, Nat.cast_pow,Nat.cast_ofNat] at hb
  dsimp only [tableGenerationClamp, tableGenerationPairWords, tableGenerationWord]
  simp only [gaussian_scan_pow2_value,gaussianScanNatCast,gaussianScanIntNeg,Nat.cast_pow,Nat.cast_ofNat,Int.natAbs_neg,Nat.size_pow,hp]
  omega

theorem table_generation_finish_previous (b : ℕ) (x : GaussianDyadicScalar) :
    (tableGenerationFinish b x).previous = gaussianScanPhaseFinish (b+4) b x := by
  simp only [tableGenerationFinish, gaussianScanPhaseFinish, table_generation_drop_previous,
    table_generation_clamp_previous]

theorem table_generation_finish_resident (b : ℕ) (x : GaussianDyadicScalar) :
    let r := tableGenerationFinish b x
    b.size + tableGenerationPairWords x ≤ r.peak ∧
    tableGenerationPairWords r.previous.value ≤ r.peak := by
  dsimp only [tableGenerationFinish]
  constructor <;> omega

theorem table_generation_finish_bound (b : ℕ) (x : GaussianDyadicScalar) :
    (tableGenerationFinish b x).peak ≤ (2:ℕ)^20*(x.1.natAbs.size+x.2.natAbs.size+b+16)^2 := by
  let S := x.1.natAbs.size+x.2.natAbs.size+b+16
  let re := tableGenerationDropFour b x.1
  let im := tableGenerationDropFour b x.2
  have hr : re.peak ≤ 4096*S^2 := (table_generation_drop_bound b x.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
  have hi : im.peak ≤ 4096*S^2 := (table_generation_drop_bound b x.2).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
  have br := table_generation_drop_bits b x.1
  have bi := table_generation_drop_bits b x.2
  change re.previous.value.natAbs.size ≤ x.1.natAbs.size+1 at br
  change im.previous.value.natAbs.size ≤ x.2.natAbs.size+1 at bi
  have hc := table_generation_clamp_bound b (re.previous.value,im.previous.value)
  have bc := table_generation_clamp_bits b (re.previous.value,im.previous.value)
  have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : S ≤ S^2 := by dsimp only [S]; nlinarith
  have hf : (tableGenerationClamp b (re.previous.value,im.previous.value)).peak ≤ 256*S := by
    apply hc.trans; dsimp only [S]; omega
  change b.size + tableGenerationPairWords x + 8 +
    max re.peak (tableGenerationWord re.previous.value + max im.peak
      (tableGenerationWord im.previous.value + max (tableGenerationClamp b (re.previous.value,im.previous.value)).peak
        (2*tableGenerationPairWords (tableGenerationClamp b (re.previous.value,im.previous.value)).previous.value))) ≤ _
  dsimp only [GaussianScalarBits] at bc
  dsimp only [tableGenerationPairWords,tableGenerationWord]
  change _ ≤ (2:ℕ)^20*S^2
  norm_num
  dsimp only [S] at hs hr hi hf ⊢
  omega

/-- G470: both real precision drops and clipping preserve the complete scan. -/
theorem table_generation_finish_certificate : ∀ (b : ℕ) (x : GaussianDyadicScalar),
  let r := tableGenerationFinish b x
  r.previous = gaussianScanPhaseFinish (b+4) b x ∧
  b.size + tableGenerationPairWords x ≤ r.peak ∧ tableGenerationPairWords r.previous.value ≤ r.peak ∧
  GaussianScalarBits r.previous.value (b+1) ∧
  r.peak ≤ (2:ℕ)^20*(x.1.natAbs.size+x.2.natAbs.size+b+16)^2 := by
  intro b x
  have hv := table_generation_finish_previous b x
  refine ⟨hv,(table_generation_finish_resident b x).1,(table_generation_finish_resident b x).2,?_,table_generation_finish_bound b x⟩
  rw [hv]; exact (gaussian_scan_phase_finish_certificate (b+4) b x).2.1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
