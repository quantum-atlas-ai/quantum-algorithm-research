import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBase
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeConstants
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! First variations of the actual recursive Suzuki coefficients. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki TrotterConnectedIsingResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nearDualWord (k : ℕ) : PowerSeries Tangent :=
  coefficientWord (tangentSuzuki [tangentA,tangentB] k)

theorem nearDualWord_base : nearDualWord 0 = strangCoefficientSeries tangentA tangentB 1 := by
  change coefficientWord [(1/2 : ℝ) • tangentA,(1/2 : ℝ) • tangentB,
    (1/2 : ℝ) • tangentB,(1/2 : ℝ) • tangentA] = _
  exact coefficientWord_strang tangentA tangentB 1

theorem nearDualWord_base_fst : fstSeries (nearDualWord 0)=1 := by
  change (splitSeries (nearDualWord 0)).fst=1
  rw [nearDualWord_base,near_strang_split]
  rfl

theorem nearDualWord_successor (k : ℕ) :
    nearDualWord (k+1) =
      timeScale (recursiveSuzukiScale k) (nearDualWord k) *
      timeScale (recursiveSuzukiScale k) (nearDualWord k) *
      timeScale (1-4*recursiveSuzukiScale k) (nearDualWord k) *
      timeScale (recursiveSuzukiScale k) (nearDualWord k) *
      timeScale (recursiveSuzukiScale k) (nearDualWord k) := by
  simp only [nearDualWord,tangentSuzuki,coefficientWord_append,coefficientWord_scale]

theorem nearDualWord_fst (k : ℕ) : fstSeries (nearDualWord k)=1 := by
  induction k with
  | zero => exact nearDualWord_base_fst
  | succ k ih =>
    have h (a : ℝ) : (splitSeries (timeScale a (nearDualWord k))).fst=1 := by
      rw [splitSeries_timeScale,TrivSqZeroExt.fst_mk,ih,map_one]
    change (splitSeries (nearDualWord (k+1))).fst=1
    rw [nearDualWord_successor,map_mul,map_mul,map_mul,map_mul]
    simp only [TrivSqZeroExt.fst_mul,h,one_mul]

theorem nearDualWord_snd_successor (k : ℕ) :
    sndSeries (nearDualWord (k+1)) =
      (4 : ℝ) • timeScale (recursiveSuzukiScale k) (sndSeries (nearDualWord k)) +
      timeScale (1-4*recursiveSuzukiScale k) (sndSeries (nearDualWord k)) := by
  have h (a : ℝ) : splitSeries (timeScale a (nearDualWord k)) =
      tangentPair 1 (timeScale a (sndSeries (nearDualWord k))) := by
    rw [splitSeries_timeScale,nearDualWord_fst,map_one]
    rfl
  change (splitSeries (nearDualWord (k+1))).snd=_
  rw [nearDualWord_successor,map_mul,map_mul,map_mul,map_mul,h,h]
  simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul,tangentPair_fst,tangentPair_snd,
    smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,one_mul,mul_one]
  module

theorem nearDualWord_coefficient_product (k n : ℕ) :
    (PowerSeries.coeff n (nearDualWord k)).snd =
      (∏ j ∈ Finset.range k, upgradeMultiplier j n) •
        (PowerSeries.coeff n (nearDualWord 0)).snd := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← coeff_sndSeries (nearDualWord (k+1)) n]
    rw [nearDualWord_snd_successor,map_add,PowerSeries.coeff_smul,
      coeff_timeScale,coeff_timeScale,coeff_sndSeries,ih,Finset.prod_range_succ]
    simp only [smul_smul,← add_smul,upgradeMultiplier]
    congr 1
    ring

theorem near_actual_coefficient_hasDerivAt (k n : ℕ) :
    HasDerivAt (fun ε => suzukiSeries (recursiveSuzukiGenerators [nearA ε,nearB ε] k) n)
      (PowerSeries.coeff n (nearDualWord k)).snd 0 := by
  simpa only [List.map_cons,List.map_nil,nearA,nearB,nearDualWord] using
    actual_recursive_coefficient_hasDerivAt [tangentA,tangentB] k n

#print axioms nearDualWord_fst
#print axioms nearDualWord_snd_successor
#print axioms nearDualWord_coefficient_product
#print axioms near_actual_coefficient_hasDerivAt
end TrotterNearOppositeResearch
