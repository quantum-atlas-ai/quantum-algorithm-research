import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectSeries
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSeriesMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticEpsilonProjection
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Factorial coefficient bounds for the actual original left-generator
defect. The perturbation factor is extracted before numerical evaluation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def prefixConeRate (k : ℕ) : ℝ := 192*((5 : ℝ)^k)^2

theorem prefixConeRate_pos (k : ℕ) : 0 < prefixConeRate k := by
  unfold prefixConeRate
  positivity

private theorem originalStage_mass (N k : ℕ) (j : Fin (taggedStages N k).length) :
    jointMass (taggedValue ((taggedStages N k).get j)) ≤ 3/2 := by
  let z := (taggedStages N k).get j
  have hz : |z.1| ≤ 1 := (taggedStages_scale_le_half N k z (List.get_mem _ _)).trans
    (by norm_num)
  change jointMass (taggedValue z) ≤ 3/2
  rw [taggedValue,jointMass_smul]
  exact (mul_le_mul_of_nonneg_left (labelJoint_mass_le z.2) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hz (by norm_num)).trans_eq (by ring))

theorem originalPrefix_coefficient_mass (N k : ℕ)
    (j : Fin (taggedStages N k).length) (n : ℕ) :
    jointMass (PowerSeries.coeff n
      (sourceSeriesConjList ((taggedStages N k).take j.val) 1
        (PowerSeries.C (taggedValue ((taggedStages N k).get j))))) ≤
      (3/2 : ℝ)*prefixConeRate k^n/(n.factorial : ℝ) := by
  obtain ⟨ys,_l,_h,_horder,_hwidth,_hlen,hmass,he,_hsp,_hsource⟩ := originalPrefix_cone N k j
  have hc := congrArg (PowerSeries.coeff n) he
  rw [hc]
  have hq := originalStage_mass N k j
  have hR : 0 ≤ 2*(ys.map (fun z => jointMass (taggedValue z))).sum := by
    apply mul_nonneg (by norm_num)
    exact List.sum_nonneg (fun x hx => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact jointMass_nonneg _)
  have hp : (2*(ys.map (fun z => jointMass (taggedValue z))).sum)^n ≤ prefixConeRate k^n :=
    pow_le_pow_left₀ hR hmass n
  exact (sourceSeriesConjList_coefficient_mass ys _ n).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul hq hp (pow_nonneg hR _) (by norm_num)) (Nat.cast_nonneg _))

theorem originalDefectCoefficient_mass (N k n : ℕ) :
    jointMass (originalDefectCoefficient N k n) ≤
      9*(N : ℝ)*(5 : ℝ)^k*prefixConeRate k^n/(n.factorial : ℝ) := by
  by_cases hn : n=0
  · subst n
    rw [originalDefectCoefficient_zero,jointMass_zero]
    positivity
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  rw [originalDefectCoefficient_pos N k n hnpos]
  have hlenN : (taggedStages N k).length ≤ 6*N*5^k := by
    rw [taggedStages_length]
    exact Nat.mul_le_mul_right (5^k) (by omega)
  have hlen : ((taggedStages N k).length : ℝ) ≤ 6*(N : ℝ)*(5 : ℝ)^k := by
    exact_mod_cast hlenN
  have hRate : 0 ≤ (3/2 : ℝ)*prefixConeRate k^n/(n.factorial : ℝ) := by
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (prefixConeRate_pos k).le _))
      (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j : Fin (taggedStages N k).length, jointMass (PowerSeries.coeff n
        (sourceSeriesConjList ((taggedStages N k).take j.val) 1
          (PowerSeries.C (taggedValue ((taggedStages N k).get j))))) := jointMass_sum _ _
    _ ≤ ∑ _j : Fin (taggedStages N k).length,
        (3/2 : ℝ)*prefixConeRate k^n/(n.factorial : ℝ) :=
      Finset.sum_le_sum (fun j _ => originalPrefix_coefficient_mass N k j n)
    _ = ((taggedStages N k).length : ℝ)*
        ((3/2 : ℝ)*prefixConeRate k^n/(n.factorial : ℝ)) := by simp
    _ ≤ (6*(N : ℝ)*(5 : ℝ)^k)*((3/2 : ℝ)*prefixConeRate k^n/(n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hlen hRate
    _ = _ := by ring

/-- The zero time coefficient cancels the actual Hamiltonian; all positive
ones have zero epsilon projection because the projected source letters commute. -/
theorem originalDefectCoefficient_epsilon_constant_zero (N k n : ℕ) (g : ℝ) :
    (jointAtCoupling g (originalDefectCoefficient N k n)).coeff 0 = 0 := by
  have hz : jointAtEpsilonZero (originalDefectCoefficient N k n) = 0 := by
    by_cases hn : n=0
    · subst n
      rw [originalDefectCoefficient_zero,map_zero]
    · rw [originalDefectCoefficient_pos N k n (Nat.pos_of_ne_zero hn),map_sum]
      simp_rw [sourceSeriesConjList_epsilon_projection_coeff_zero _ _ 1 n
        (Nat.pos_of_ne_zero hn)]
      exact Finset.sum_const_zero
  rw [jointAtCoupling_coeff_zero_projection,hz,map_zero]

/-- Every actual normalized defect coefficient has the perturbation factor
and an N-linear factorial majorant. No low-order matching is assumed here. -/
theorem originalDefectCoefficient_eval_norm (N k n : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖jointEval ε g (originalDefectCoefficient N k n)‖ ≤
      (N : ℝ)*|ε| *(9*(5 : ℝ)^k)*prefixConeRate k^n/(n.factorial : ℝ) := by
  have hb := jointEval_epsilon_bound (originalDefectCoefficient N k n) ε g hε hg
    (originalDefectCoefficient_epsilon_constant_zero N k n g)
  exact hb.trans ((mul_le_mul_of_nonneg_left (originalDefectCoefficient_mass N k n)
    (abs_nonneg ε)).trans_eq (by ring))

#print axioms prefixConeRate
#print axioms prefixConeRate_pos
#print axioms originalPrefix_coefficient_mass
#print axioms originalDefectCoefficient_mass
#print axioms originalDefectCoefficient_epsilon_constant_zero
#print axioms originalDefectCoefficient_eval_norm
end TrotterNonquadraticResearch
