import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthPairing
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! A uniform extensive onsite mass for the actual fifth coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open scoped BigOperators

theorem first_recursive_scale_gt_two_fifths :
    (2/5 : ℝ) < Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 := by
  let a := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0
  have hquarter : (1/4 : ℝ) < a := (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_bounds 0).1
  have ha : 0 < a := by linarith
  have hc : 4*a^3+(1-4*a)^3=0 := by
    simpa only [Nat.mul_zero,Nat.zero_add] using Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_order_condition 0
  have hcube : (4*a-1)^3=4*a^3 := by nlinarith only [hc]
  change 2/5 < a
  by_contra hn
  have hle : a ≤ (2/5 : ℝ) := le_of_not_gt hn
  have hlin : 4*a-1 ≤ (3/2 : ℝ)*a := by linarith
  have hp : (4*a-1)^3 ≤ ((3/2 : ℝ)*a)^3 := by gcongr; linarith
  have ha3 : 0 < a^3 := pow_pos ha 3
  nlinarith only [hcube,hp,ha3]

theorem ising_pair_coefficients_positive (a : ℝ) (ha : (2/5 : ℝ) < a)
    (hb : a < (5/12 : ℝ)) :
    (1/40 : ℝ) < isingBoundaryCoefficient a ∧ (1/40 : ℝ) < isingBulkCoefficient a := by
  have hs : (4/25 : ℝ) < a^2 := by nlinarith [sq_nonneg (a-2/5)]
  constructor
  · unfold isingBoundaryCoefficient
    nlinarith only [hb,hs]
  · unfold isingBulkCoefficient
    nlinarith only [ha,hs]

theorem isingFifthCoefficient_sum_negative (n : ℕ) (hn : 2 ≤ n) :
    (∑ j : Fin n, isingFifthCoefficient n (j,false) (j,true)) < -(n : ℝ)/20 := by
  have hg := ising_pair_coefficients_positive (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)
    first_recursive_scale_gt_two_fifths first_recursive_scale_lt_five_twelfths
  have hN : 0 ≤ (n : ℝ)-2 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hterm := mul_le_mul_of_nonneg_left hg.2.le hN
  rw [isingFifthCoefficient_pairing n hn]
  nlinarith only [hg.1,hterm]

theorem isingFifthCoefficient_onsite_mass (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ)/20 ≤ ∑ j : Fin n, |isingFifthCoefficient n (j,false) (j,true)| := by
  have hs := isingFifthCoefficient_sum_negative n hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (n : ℝ)/20 ≤ |∑ j : Fin n, isingFifthCoefficient n (j,false) (j,true)| := by
    rw [abs_of_nonpos (by linarith : (∑ j : Fin n,
      isingFifthCoefficient n (j,false) (j,true)) ≤ 0)]
    linarith
  exact hm.trans (Finset.abs_sum_le_sum_abs _ _)

#print axioms first_recursive_scale_gt_two_fifths
#print axioms ising_pair_coefficients_positive
#print axioms isingFifthCoefficient_sum_negative
#print axioms isingFifthCoefficient_onsite_mass
end TrotterConnectedIsingResearch
