import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPrefixCore
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticBudgetEnvelope
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Joint coefficient mass of the actual leading epsilon residue.
Composition weights and prefix positions are dominated before applying
the full tuple mass bound. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem taggedConjCore_mass_le_tuples {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) :
    jointMass (taggedConjCore xs B p) ≤
      ∑ v : Fin p → Fin xs.length,
        jointMass (taggedNestedResidue (B :: List.ofFn (fun i => xs.get (v i)))) := by
  have hc := composition_weighted_sum_le_tuples xs.length p
    (fun v => jointMass (taggedNestedResidue (B :: List.ofFn (fun i => xs.get (v i)))))
    (fun _ => jointMass_nonneg _)
  simp only [compositionTuple_map_get] at hc
  calc
    _ ≤ ∑ q : ↥(pfCompositions xs.length p),
        jointMass ((∏ i, ((q.val i).factorial : ℝ))⁻¹ •
          taggedNestedResidue (B :: compositionTagWord xs q.val)) :=
      jointMass_sum _ _
    _ = ∑ q : ↥(pfCompositions xs.length p),
        (∏ i, ((q.val i).factorial : ℝ))⁻¹ *
          jointMass (taggedNestedResidue (B :: compositionTagWord xs q.val)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [jointMass_smul, abs_of_nonneg]
      exact inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    _ ≤ _ := hc

theorem taggedNestedResidue_tuple_sum {N : ℕ} (xs : List (TaggedStage N)) (m : ℕ) :
    (∑ v : Fin (m+2) → Fin xs.length,
      jointMass (taggedNestedResidue (List.ofFn (fun i => xs.get (v i))))) =
        taggedNestedMass xs m := by
  rw [sum_tuple_cons (m+1)]
  simp_rw [sum_tuple_cons m]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, taggedNestedResidue,
    nestedResidue]
  simp_rw [← taggedTailMass_tuple_eq]
  have hb (a : Fin xs.length) :
      (∑ b : Fin xs.length, taggedTailMass xs m (taggedPairCore (xs.get b) (xs.get a))) =
        (xs.map (fun b => taggedTailMass xs m (taggedPairCore b (xs.get a)))).sum :=
    sum_get_positions xs (fun b => taggedTailMass xs m (taggedPairCore b (xs.get a)))
  simp_rw [hb]
  exact sum_get_positions xs
    (fun a => (xs.map (fun b => taggedTailMass xs m (taggedPairCore b a))).sum)

theorem taggedPrefixCore_mass_le {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (hp : 0 < p) :
    jointMass (taggedPrefixCore xs p) ≤ taggedNestedMass xs (p-1) := by
  let F := fun v : Fin (p+1) → Fin xs.length =>
    jointMass (taggedNestedResidue (List.ofFn (fun i => xs.get (v i))))
  have hj (j : Fin xs.length) :
      jointMass (taggedConjCore (xs.take j.val) (xs.get j) p) ≤
        ∑ v : Fin p → Fin j.val, F (pfPrefixTuple j v) := by
    have hlen : (xs.take j.val).length = j.val := by
      rw [List.length_take, Nat.min_eq_left j.isLt.le]
    let e : (Fin p → Fin (xs.take j.val).length) ≃ (Fin p → Fin j.val) :=
      Equiv.arrowCongr (Equiv.refl _) (finCongr hlen)
    have hsum :
        (∑ v : Fin p → Fin (xs.take j.val).length,
          jointMass (taggedNestedResidue
            (xs.get j :: List.ofFn (fun i => (xs.take j.val).get (v i))))) =
        ∑ v : Fin p → Fin j.val, F (pfPrefixTuple j v) := by
      apply Fintype.sum_equiv e
      intro v
      apply congrArg (fun ys : List (TaggedStage N) => jointMass (taggedNestedResidue ys))
      change xs.get j :: List.ofFn (fun i => (xs.take j.val).get (v i)) =
        List.ofFn (fun i => xs.get (pfPrefixTuple j (e v) i))
      have hzero : pfPrefixTuple j (e v) 0 = j := by simp [pfPrefixTuple]
      rw [List.ofFn_succ, hzero]
      apply congrArg (List.cons (xs.get j))
      apply congrArg List.ofFn
      funext i
      have hi : ¬ i.succ.val = 0 := by simp
      simp only [pfPrefixTuple, dif_neg hi]
      simp only [List.get_eq_getElem, List.getElem_take]
      simp [e, Equiv.arrowCongr]
    exact (taggedConjCore_mass_le_tuples (xs.take j.val) (xs.get j) p).trans_eq hsum
  calc
    _ ≤ ∑ j : Fin xs.length, jointMass (taggedConjCore (xs.take j.val) (xs.get j) p) :=
      jointMass_sum _ _
    _ ≤ ∑ j : Fin xs.length, ∑ v : Fin p → Fin j.val, F (pfPrefixTuple j v) :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ ≤ ∑ v : Fin (p+1) → Fin xs.length, F v :=
      pfPrefixTuple_sum_le p xs.length F (fun _ => jointMass_nonneg _)
    _ = taggedNestedMass xs (p-1) := by
      dsimp only [F]
      cases p with
      | zero => omega
      | succ m => exact taggedNestedResidue_tuple_sum xs m

theorem originalLeadingCore_mass (N k : ℕ) :
    jointMass (originalLeadingCore N k) ≤
      (N : ℝ)*nonquadraticBudgetConstant k/(2*k+3 : ℝ) := by
  have hd : (0 : ℝ) < ((2*k+3 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2*k+3 by omega)
  rw [originalLeadingCore, jointMass_smul, abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ (((2*k+3 : ℕ) : ℝ)⁻¹) *
        taggedNestedMass (taggedStages N k) (2*(k+1)-1) :=
      mul_le_mul_of_nonneg_left (taggedPrefixCore_mass_le _ _ (by omega))
        (le_of_lt (inv_pos.mpr hd))
    _ ≤ (((2*k+3 : ℕ) : ℝ)⁻¹) *
        (10*(N : ℝ)*(7/3 : ℝ)^(2*k)*extensionConstant k 0 (2*k+1)) := by
      rw [show 2*(k+1)-1=2*k+1 by omega]
      exact mul_le_mul_of_nonneg_left (taggedNestedMass_linear N k (2*k+1))
        (le_of_lt (inv_pos.mpr hd))
    _ = _ := by
      unfold nonquadraticBudgetConstant
      norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

#print axioms taggedConjCore_mass_le_tuples
#print axioms taggedNestedResidue_tuple_sum
#print axioms taggedPrefixCore_mass_le
#print axioms originalLeadingCore_mass
end TrotterNonquadraticResearch
