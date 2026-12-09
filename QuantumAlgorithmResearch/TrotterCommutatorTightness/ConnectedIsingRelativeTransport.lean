import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRealRemainder
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError
/-! Centered transport to the actual relative product, preserving order. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

theorem relative_contraction_power_centered (W U J D : Matrix I I ℂ) (r : ℕ)
    (hW : ‖W‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hJ : ‖J‖ ≤ 1) (hJU : J*U^r=1) :
    ‖J*W^r-1-(r : ℝ) • D‖ ≤
      (r : ℝ)*‖W-U-D‖ + ((r : ℝ)*((r : ℝ)-1)/2)*‖D‖*(‖W-1‖+‖U-1‖) +
        (r : ℝ)*‖D‖*‖J-1‖ := by
  have hid : J*W^r-1-(r : ℝ) • D =
      J*(W^r-U^r-(r : ℝ) • D) + (r : ℝ) • ((J-1)*D) := by
    simp only [mul_sub,mul_smul_comm,sub_mul,one_mul,hJU,smul_sub]
    abel
  have h1 : ‖J*(W^r-U^r-(r : ℝ) • D)‖ ≤ ‖W^r-U^r-(r : ℝ) • D‖ :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (W^r-U^r-(r : ℝ) • D)])
  have h2 : ‖(r : ℝ) • ((J-1)*D)‖ ≤ (r : ℝ)*‖D‖*‖J-1‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg r)).trans_eq (by ring)
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans
    (add_le_add (TrotterPauliResearch.contraction_power_centered W U D hW hU r) le_rfl))

theorem relative_power_sixth_small (W U J C : Matrix I I ℂ) (h : ℝ) (r : ℕ)
    (hr : 0 < r) (hW : ‖W‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hJ : ‖J‖ ≤ 1)
    (hJU : J*U^r=1) (hC : ‖C‖ ≤ 9/2)
    (hrem : ‖W-U-h^5 • C‖ ≤ 1400*|h|^6)
    (hinc : ‖W-1‖+‖U-1‖ ≤ 14*|h|)
    (hJinc : ‖J-1‖ ≤ (40/9 : ℝ)*(r : ℝ)*|h|) :
    ‖J*W^r-1-((r : ℝ)*h^5) • C‖ ≤ 1420*(r : ℝ)^2*|h|^6 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpred : 0 ≤ (r : ℝ)-1 := by linarith
  have hcoef : 0 ≤ (r : ℝ)*((r : ℝ)-1)/2 := by positivity
  have hC5 : ‖C‖ ≤ 5 := by linarith
  have hn : ‖h^5 • C‖ = |h|^5*‖C‖ := by rw [norm_smul,Real.norm_eq_abs,abs_pow]
  have he := relative_contraction_power_centered W U J (h^5 • C) r hW hU hJ hJU
  rw [smul_smul,hn] at he
  have hbudget : 1400*(r : ℝ)+35*(r : ℝ)*((r : ℝ)-1)+20*(r : ℝ)^2 ≤
      1420*(r : ℝ)^2 := by nlinarith only [mul_nonneg hr0 hpred]
  calc
    _ ≤ _ := he
    _ ≤ (r : ℝ)*(1400*|h|^6) +
        ((r : ℝ)*((r : ℝ)-1)/2)*(|h|^5*5)*(14*|h|) +
        (r : ℝ)*(|h|^5*(9/2))*((40/9 : ℝ)*(r : ℝ)*|h|) := by gcongr
    _ = (1400*(r : ℝ)+35*(r : ℝ)*((r : ℝ)-1)+20*(r : ℝ)^2)*|h|^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (by positivity)

#print axioms relative_contraction_power_centered
#print axioms relative_power_sixth_small
end TrotterConnectedIsingResearch
