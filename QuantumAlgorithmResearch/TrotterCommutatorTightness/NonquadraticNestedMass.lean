import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLocalStepBudget
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def taggedTailMass {N : ℕ} (xs : List (TaggedStage N)) :
    ℕ → Joint (RegisterMatrix N) → ℝ
  | 0, q => jointMass q
  | n+1, q => (xs.map (fun z =>
      taggedTailMass xs n (taggedValue z*q-q*taggedValue z))).sum

def extensionConstant (k m : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => extensionConstant k (m+1) n * (3*rho k*(7+3*(m : ℝ)))

def taggedNestedMass {N : ℕ} (xs : List (TaggedStage N)) (m : ℕ) : ℝ :=
  (xs.map (fun a => (xs.map (fun b =>
    taggedTailMass xs m (taggedPairCore b a))).sum)).sum

theorem taggedAdList_append {N : ℕ} (xs ys : List (TaggedStage N))
    (p : Joint (RegisterMatrix N)) :
    taggedAdList (xs++ys) p = taggedAdList ys (taggedAdList xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih (taggedValue x*p-p*taggedValue x)

theorem nestedResidue_append_singleton {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (z : TaggedStage N) :
    nestedResidue a b (us++[z]) =
      taggedValue z*nestedResidue a b us-nestedResidue a b us*taggedValue z := by
  simp only [nestedResidue, taggedAdList_append, taggedAdList]

theorem taggedTailMass_nonneg {N : ℕ} (xs : List (TaggedStage N))
    (n : ℕ) (q : Joint (RegisterMatrix N)) : 0 ≤ taggedTailMass xs n q := by
  induction n generalizing q with
  | zero => exact jointMass_nonneg q
  | succ n ih =>
    apply List.sum_nonneg
    intro r hr
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hr
    exact ih _

theorem extensionConstant_nonneg (k m n : ℕ) : 0 ≤ extensionConstant k m n := by
  induction n generalizing m with
  | zero => norm_num [extensionConstant]
  | succ n ih =>
    exact mul_nonneg (ih (m+1))
      (mul_nonneg (mul_nonneg (by norm_num) (rho_nonneg k)) (by positivity))

/-- Each extension uses the interval proved for the actual current residue.
No support or width premise is passed into this iteration. -/
theorem taggedTailMass_nestedResidue_le {N : ℕ} (k n : ℕ) (a b : TaggedStage N)
    (us : List (TaggedStage N)) :
    taggedTailMass (taggedStages N k) n (nestedResidue a b us) ≤
      extensionConstant k us.length n * jointMass (nestedResidue a b us) := by
  induction n generalizing us with
  | zero =>
    simp only [taggedTailMass, extensionConstant, one_mul]
    exact le_refl _
  | succ n ih =>
    have hpoint (z : TaggedStage N) :
        taggedTailMass (taggedStages N k) n
          (taggedValue z*nestedResidue a b us-nestedResidue a b us*taggedValue z) ≤
        extensionConstant k (us.length+1) n *
          jointMass (taggedValue z*nestedResidue a b us-
            nestedResidue a b us*taggedValue z) := by
      simpa only [nestedResidue_append_singleton, List.length_append,
        List.length_singleton] using ih (us++[z])
    calc
      _ ≤ ((taggedStages N k).map (fun z => extensionConstant k (us.length+1) n *
          jointMass (taggedValue z*nestedResidue a b us-
            nestedResidue a b us*taggedValue z))).sum :=
        List.sum_le_sum (fun z _ => hpoint z)
      _ = extensionConstant k (us.length+1) n *
          ((taggedStages N k).map (fun z =>
            jointMass (taggedValue z*nestedResidue a b us-
              nestedResidue a b us*taggedValue z))).sum :=
        List.sum_map_mul_left _ _ _
      _ ≤ extensionConstant k (us.length+1) n *
          (3*rho k*(7+3*(us.length : ℝ))*jointMass (nestedResidue a b us)) :=
        mul_le_mul_of_nonneg_left (nestedResidue_stage_mass_sum k a b us)
          (extensionConstant_nonneg k (us.length+1) n)
      _ = _ := by rw [extensionConstant]; ring

private theorem list_double_sum_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → ℝ) :
    (xs.map (fun a => (ys.map (fun b => f a b)).sum)).sum =
      (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

theorem taggedNestedMass_le_pairCoreMass (N k m : ℕ) :
    taggedNestedMass (taggedStages N k) m ≤
      pairCoreMass (taggedStages N k)*extensionConstant k 0 m := by
  have hpoint (a b : TaggedStage N) :
      taggedTailMass (taggedStages N k) m (taggedPairCore b a) ≤
        extensionConstant k 0 m*jointMass (taggedPairCore b a) := by
    simpa only [nestedResidue, taggedAdList, List.length_nil] using
      taggedTailMass_nestedResidue_le k m a b []
  have hswap :
      ((taggedStages N k).map (fun a => ((taggedStages N k).map
        (fun b => jointMass (taggedPairCore b a))).sum)).sum =
        pairCoreMass (taggedStages N k) := by
    rw [list_double_sum_swap (taggedStages N k) (taggedStages N k)
      (fun a b => jointMass (taggedPairCore b a))]
    rfl
  calc
    _ ≤ ((taggedStages N k).map (fun a => ((taggedStages N k).map
        (fun b => extensionConstant k 0 m*jointMass (taggedPairCore b a))).sum)).sum :=
      List.sum_le_sum (fun a _ => List.sum_le_sum (fun b _ => hpoint a b))
    _ = extensionConstant k 0 m *
        ((taggedStages N k).map (fun a => ((taggedStages N k).map
          (fun b => jointMass (taggedPairCore b a))).sum)).sum := by
      simp only [List.sum_map_mul_left]
    _ = _ := by rw [hswap, mul_comm]

theorem taggedNestedMass_linear (N k m : ℕ) :
    taggedNestedMass (taggedStages N k) m ≤
      (10*(N : ℝ)*(7/3 : ℝ)^(2*k))*extensionConstant k 0 m :=
  (taggedNestedMass_le_pairCoreMass N k m).trans
    (mul_le_mul_of_nonneg_right (pairCoreMass_taggedStages_linear N k)
      (extensionConstant_nonneg k 0 m))

#print axioms taggedAdList_append
#print axioms nestedResidue_append_singleton
#print axioms taggedTailMass_nonneg
#print axioms extensionConstant_nonneg
#print axioms taggedTailMass_nestedResidue_le
#print axioms taggedNestedMass_le_pairCoreMass
#print axioms taggedNestedMass_linear
end TrotterNonquadraticResearch
