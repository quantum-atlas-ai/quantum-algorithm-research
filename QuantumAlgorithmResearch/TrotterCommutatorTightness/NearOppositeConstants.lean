import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeTangent
/-! The actual recursive Suzuki multipliers are strictly negative at every
later unmatched odd degree. No algebraic-root independence is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open scoped Classical BigOperators

theorem recursiveScale_gt_third (j : ℕ) : (1/3 : ℝ) < recursiveSuzukiScale j := by
  let c := (4 : ℝ) ^ (1/(2*j+3 : ℝ))
  have he0 : 0 < 1/(2*j+3 : ℝ) := by positivity
  have he1 : 1/(2*j+3 : ℝ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hc1 : 1 < c := Real.one_lt_rpow (by norm_num) he0
  have hc4 : c < 4 := by
    simpa only [Real.rpow_one] using!
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ)<4) he1
  change (1/3 : ℝ) < (4-c)⁻¹
  rw [← one_div, lt_div_iff₀ (by linarith : 0 < 4-c)]
  linarith

def upgradeMultiplier (j n : ℕ) : ℝ :=
  4 * recursiveSuzukiScale j ^ n + (1-4*recursiveSuzukiScale j)^n

theorem upgradeMultiplier_negative (j k : ℕ) (hjk : j < k) :
    upgradeMultiplier j (2*k+3) < 0 := by
  let a := recursiveSuzukiScale j
  let v := 4*a-1
  have ha : 0 < a := by have := (recursiveSuzukiScale_bounds j).1; dsimp [a]; linarith
  have hav : a < v := by have := recursiveScale_gt_third j; dsimp [a,v]; linarith
  have hoq : Odd (2*j+3) := ⟨j+1, by omega⟩
  have hon : Odd (2*k+3) := ⟨k+1, by omega⟩
  have hq : v^(2*j+3)=4*a^(2*j+3) := by
    have h := recursiveSuzukiScale_order_condition j
    change 4*a^(2*j+3)+(1-4*a)^(2*j+3)=0 at h
    rw [show 1-4*a = -v by dsimp [v]; ring, hoq.neg_pow] at h
    linarith
  have hpower : a^(2*(k-j)) < v^(2*(k-j)) :=
    pow_lt_pow_left₀ hav ha.le (by omega)
  have hn : 2*k+3=(2*j+3)+2*(k-j) := by omega
  have hlt := mul_lt_mul_of_pos_left hpower (show 0 < 4*a^(2*j+3) by positivity)
  change 4*a^(2*k+3)+(1-4*a)^(2*k+3)<0
  rw [show 1-4*a = -v by dsimp [v]; ring, hon.neg_pow, hn,
    pow_add a (2*j+3) (2*(k-j)), pow_add v (2*j+3) (2*(k-j)), hq]
  nlinarith only [hlt]

/-- An explicit positive order-dependent number, written in the same exact
stage parameters as the actual frozen recursive word. -/
def leadingConstant (k : ℕ) : ℝ :=
  (4^(k+1) * ((2*k+3).factorial : ℝ))⁻¹ *
    ∏ j ∈ Finset.range k, -upgradeMultiplier j (2*k+3)

theorem leadingConstant_pos (k : ℕ) : 0 < leadingConstant k := by
  unfold leadingConstant
  apply mul_pos
  · positivity
  · apply Finset.prod_pos
    intro j hj
    exact neg_pos.mpr (upgradeMultiplier_negative j k (Finset.mem_range.mp hj))

theorem leadingConstant_zero : leadingConstant 0 = 1/24 := by
  norm_num [leadingConstant]

#print axioms recursiveScale_gt_third
#print axioms upgradeMultiplier_negative
#print axioms leadingConstant_pos
#print axioms leadingConstant_zero
end TrotterNearOppositeResearch
