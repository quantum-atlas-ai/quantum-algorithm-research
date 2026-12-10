import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticNoncancellation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open TrotterNearOppositeResearch
open scoped Classical

/-- A total-time window retaining both the block approximation and the
single-cut losses, independently of system size and repetition count. -/
def saturationTimeWindow (k : ℕ) : ℝ :=
  min (noncancellationTimeWindow k)
    (min 1 (min (noncancellationSizeWindow k/2)
      (min (leadingConstant k/(32*Real.pi*(originalFullCenterConstant k+1)))
        (noncancellationSizeWindow k*leadingConstant k/(32*Real.pi*(rho k+1))))))

theorem saturationTimeWindow_pos (k : ℕ) : 0 < saturationTimeWindow k := by
  have hc := leadingConstant_pos k
  have hs := noncancellationSizeWindow_pos k
  have hT := originalFullCenterConstant_pos k
  have hρ := rho_nonneg k
  have hπ := Real.pi_pos
  unfold saturationTimeWindow
  exact lt_min (noncancellationTimeWindow_pos k) (lt_min (by norm_num)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))

theorem saturationTimeWindow_le_noncancellation (k : ℕ) :
    saturationTimeWindow k ≤ noncancellationTimeWindow k := min_le_left _ _

/-- A single site's leading scale is small enough to choose a proper
integer block whenever the full extensive scale reaches saturation. -/
theorem saturation_step_scale_le (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ 1) (ht : |t| ≤ saturationTimeWindow k) :
    |ε| * |t|^(2*k+3)/(r : ℝ)^(2*k+2) ≤ noncancellationSizeWindow k/2 := by
  unfold saturationTimeWindow at ht
  simp only [le_min_iff] at ht
  rcases ht with ⟨_, ht1, hts, _, _⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : |t|^(2*k+3) ≤ |t| := by
    rw [show 2*k+3=(2*k+2)+1 by omega, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht1)
      (abs_nonneg t)).trans_eq (one_mul _)
  calc
    _ ≤ |t|^(2*k+3)/(r : ℝ)^(2*k+2) :=
      div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hε (by positivity)).trans_eq (one_mul _))
        (by positivity)
    _ ≤ |t|^(2*k+3) := div_le_self (by positivity) (one_le_pow₀ hr1)
    _ ≤ |t| := hp
    _ ≤ _ := hts

theorem saturation_center_error_le (k : ℕ) (t : ℝ)
    (ht : |t| ≤ saturationTimeWindow k) :
    noncancellationSizeWindow k*originalFullCenterConstant k*|t| ≤
      noncancellationSizeWindow k*leadingConstant k/(32*Real.pi) := by
  unfold saturationTimeWindow at ht
  simp only [le_min_iff] at ht
  rcases ht with ⟨_, _, _, htc, _⟩
  have hT : 0 < originalFullCenterConstant k+1 := by
    linarith [originalFullCenterConstant_pos k]
  rw [← div_div] at htc
  have hb := (le_div_iff₀ hT).mp htc
  have hh : originalFullCenterConstant k*|t| ≤ leadingConstant k/(32*Real.pi) := by
    nlinarith [abs_nonneg t]
  calc
    _ = noncancellationSizeWindow k*(originalFullCenterConstant k*|t|) := by ring
    _ ≤ noncancellationSizeWindow k*(leadingConstant k/(32*Real.pi)) :=
      mul_le_mul_of_nonneg_left hh (noncancellationSizeWindow_pos k).le
    _ = _ := by ring

theorem saturation_cut_error_le (k : ℕ) (g t : ℝ) (hg : |g| ≤ 1)
    (ht : |t| ≤ saturationTimeWindow k) :
    (rho k+1)*|t| * |g| ≤ noncancellationSizeWindow k*leadingConstant k/(32*Real.pi) := by
  unfold saturationTimeWindow at ht
  simp only [le_min_iff] at ht
  rcases ht with ⟨_, _, _, _, htc⟩
  have hρ : 0 < rho k+1 := by linarith [rho_nonneg k]
  rw [← div_div] at htc
  have hb := (le_div_iff₀ hρ).mp htc
  calc
    _ ≤ (rho k+1)*|t| * 1 := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = |t| * (rho k+1) := by ring
    _ ≤ _ := hb

/-- Saturation admits a nonempty proper block. The strict upper bound from
the ceiling estimate guarantees a real cut edge, including all boundaries. -/
theorem exists_saturation_block (N : ℕ) (ρ y : ℝ) (hρ : 0 < ρ) (hy : 0 < y)
    (hysmall : y ≤ ρ/2) (hN : ρ ≤ (N : ℝ)*y) :
    ∃ M : ℕ, 0 < M ∧ M < N ∧ ρ/2 ≤ (M : ℝ)*y ∧ (M : ℝ)*y ≤ ρ := by
  let M : ℕ := ⌈ρ/(2*y)⌉₊
  have hq : 0 < ρ/(2*y) := div_pos hρ (by positivity)
  have hM : 0 < M := Nat.ceil_pos.mpr hq
  have hlo : ρ/(2*y) ≤ (M : ℝ) := Nat.le_ceil _
  have hhi : (M : ℝ) < ρ/(2*y)+1 := Nat.ceil_lt_add_one hq.le
  have hqy : (ρ/(2*y))*y = ρ/2 := by field_simp
  have hMy : ρ/2 ≤ (M : ℝ)*y := by
    simpa only [hqy] using mul_le_mul_of_nonneg_right hlo hy.le
  have hMy' : (M : ℝ)*y < ρ := by
    have h := mul_lt_mul_of_pos_right hhi hy
    rw [add_mul, hqy, one_mul] at h
    linarith
  have hcast : (M : ℝ) < N := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hy.le
    linarith
  exact ⟨M, hM, by exact_mod_cast hcast, hMy, hMy'.le⟩

def saturationLowerConstant (k : ℕ) : ℝ :=
  min (leadingConstant k/8) (noncancellationSizeWindow k*leadingConstant k/(16*Real.pi))

theorem saturationLowerConstant_pos (k : ℕ) : 0 < saturationLowerConstant k := by
  have hc := leadingConstant_pos k
  have hs := noncancellationSizeWindow_pos k
  have hπ := Real.pi_pos
  unfold saturationLowerConstant
  exact lt_min (by positivity) (by positivity)

#print axioms saturationTimeWindow
#print axioms saturationTimeWindow_pos
#print axioms saturationTimeWindow_le_noncancellation
#print axioms saturation_step_scale_le
#print axioms saturation_center_error_le
#print axioms saturation_cut_error_le
#print axioms exists_saturation_block
#print axioms saturationLowerConstant
#print axioms saturationLowerConstant_pos
end TrotterNonquadraticResearch
