import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingActualTransport
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthExtensive
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRealActionLower
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! The original full-register uniform small-window lower bound. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem original_ising_uniform_lower (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  let x := |t|
  let b := x^5/(r : ℝ)^4
  let v := t^5/(r : ℝ)^4
  let eta := 1420*x*b
  let F := relativeRealWord n 1 t r-1
  let delta := ‖F‖
  let S := ∑ j : Fin n, |F (j,false) (j,true)|
  let L := delta^2*(1-delta)⁻¹/2
  have hx0 : 0 ≤ x := abs_nonneg t
  have hb0 : 0 ≤ b := div_nonneg (pow_nonneg hx0 _) (by positivity)
  have hd0 : 0 ≤ delta := norm_nonneg F
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  change x ≤ 1/60000 at ht
  have hr4 : (1 : ℝ) ≤ (r : ℝ)^4 := by
    calc
      _ = (1 : ℝ)^4 := by norm_num
      _ ≤ _ := by gcongr
  have hb5 : b ≤ x^5 := div_le_self (pow_nonneg hx0 _) hr4
  have hx4 : x^4 ≤ (1/6 : ℝ)^4 := by gcongr; linarith
  have hx36 : 36*x^4 ≤ 1 := by norm_num at hx4; linarith
  have hx5 : 36*x^5 ≤ x := by
    have h := mul_le_mul_of_nonneg_right hx36 hx0
    nlinarith only [h]
  have h36b : 36*b ≤ x := by linarith
  have habs : |v|=b := by
    dsimp [v,b,x]
    have hd : |(r : ℝ)^4|=(r : ℝ)^4 := abs_of_nonneg (pow_nonneg (Nat.cast_nonneg r) 4)
    rw [abs_div,abs_pow,hd]
  have heta : eta=1420*|t|^6/(r : ℝ)^4 := by dsimp [eta,b,x]; ring
  have hrem : ‖F-v • isingFifthCoefficient n‖ ≤ eta := by
    rw [heta]
    exact actual_ising_all_r_transport n t r hr ht
  have hcn : ‖v • isingFifthCoefficient n‖ ≤ 5*b := by
    rw [norm_smul,Real.norm_eq_abs,habs]
    have hc : ‖isingFifthCoefficient n‖ ≤ 5 :=
      (isingFifthCoefficient_norm_le_nine_halves n).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hc hb0).trans_eq (by ring)
  have hd : delta ≤ 6*b := by
    have he : F=(F-v • isingFifthCoefficient n)+v • isingFifthCoefficient n := by abel
    have hh : delta ≤ eta+5*b := by
      calc
        _ = ‖(F-v • isingFifthCoefficient n)+v • isingFifthCoefficient n‖ := congrArg norm he
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hrem hcn
    have hx : 1420*x ≤ 1 := by linarith
    have hp := mul_le_mul_of_nonneg_right hx hb0
    dsimp [eta] at hh
    nlinarith only [hh,hp]
  have hdsmall : delta ≤ 1/3 := by linarith
  have hsum : (n : ℝ)*b/20-(n : ℝ)*eta ≤ S := by
    have h := onsite_absolute_sum_transfer F (v • isingFifthCoefficient n) eta hrem
    have hscale : (∑ j : Fin n, |(v • isingFifthCoefficient n) (j,false) (j,true)|) =
        b*∑ j : Fin n, |isingFifthCoefficient n (j,false) (j,true)| := by
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,habs,Finset.mul_sum]
    rw [hscale] at h
    have hc := mul_le_mul_of_nonneg_left (isingFifthCoefficient_onsite_mass n hn) hb0
    change (n : ℝ)*b/20-(n : ℝ)*eta ≤
      ∑ j : Fin n, |F (j,false) (j,true)|
    nlinarith only [h,hc]
  have hd2 : delta^2 ≤ 36*b^2 := by
    calc
      _ ≤ (6*b)^2 := by gcongr
      _ = _ := by ring
  have hinv : (1-delta)⁻¹ ≤ (2 : ℝ) := by
    rw [←one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1-delta)).2
    linarith
  have hL : L ≤ x*b := by
    calc
      _ ≤ delta^2*2/2 := by dsimp [L]; gcongr
      _ = delta^2 := by ring
      _ ≤ 36*b^2 := hd2
      _ ≤ x*b := by nlinarith only [mul_le_mul_of_nonneg_right h36b hb0]
  have hnum : (n : ℝ)*b/40 ≤ S-(n : ℝ)*L := by
    have hLs := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg n)
    have hx : 1421*x ≤ (1/40 : ℝ) := by linarith
    have hp := mul_le_mul_of_nonneg_left hx (mul_nonneg (Nat.cast_nonneg n) hb0)
    dsimp [eta] at hsum
    nlinarith only [hsum,hLs,hp]
  have he := actual_ising_real_action_lower n 1 t r hdsmall
  change min ((S-(n : ℝ)*L)/Real.pi) 1 ≤ _ at he
  have hscale : (n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4) = ((n : ℝ)*b/40)/Real.pi := by
    dsimp [b,x]
    ring
  rw [hscale]
  exact (min_le_min (div_le_div_of_nonneg_right hnum Real.pi_pos.le) le_rfl).trans he

#print axioms original_ising_uniform_lower
end TrotterConnectedIsingResearch
