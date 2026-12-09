import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPairs
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSourceResidue
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The inner commutator budget consumes the original signed stage list.
The epsilon residue has sharp source mass one; disjoint source pairs vanish. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem sourcePairCore_eq_zero_of_not_potential {N : ℕ} (s t : SourceLabel N)
    (h : ¬ potentialPair s t) : sourcePairCore s t = 0 := by
  rcases s with ⟨j,b⟩ | e <;> rcases t with ⟨k,c⟩ | f
  · change ¬ (j=k ∧ b≠c) at h
    by_cases hjk : j=k
    · subst k
      have hbc : b=c := by by_contra hn; exact h ⟨rfl,hn⟩
      subst c
      exact sourcePairCore_same_kind j j b
    · exact sourcePairCore_onsite_distinct j k b c hjk
  · change ¬ (j=edgeLeft f ∨ j=edgeRight f) at h
    exact sourcePairCore_onsite_bond_disjoint j b f
      (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
  · change ¬ (k=edgeLeft e ∨ k=edgeRight e) at h
    exact sourcePairCore_bond_onsite_disjoint k c e
      (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
  · exact sourcePairCore_bonds e f

def taggedPairCore {N : ℕ} (a b : TaggedStage N) : Joint (RegisterMatrix N) :=
  (a.1*b.1) • sourcePairCore a.2 b.2

theorem taggedValue_commutator_epsilonShift {N : ℕ} (a b : TaggedStage N) :
    taggedValue a * taggedValue b - taggedValue b * taggedValue a =
      epsilonShift (taggedPairCore a b) := by
  simp only [taggedValue, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm b.1 a.1]
  have hs (r : ℝ) (p q : Joint (RegisterMatrix N)) :
      r • p - r • q = r • (p-q) := by
    apply Polynomial.ext
    intro n
    apply Polynomial.ext
    intro m
    simp only [Polynomial.coeff_sub, Polynomial.coeff_smul]
    exact (smul_sub r _ _).symm
  rw [hs, labelJoint_commutator_epsilonShift]
  simp only [epsilonShift, taggedPairCore, mul_smul_comm]

theorem taggedPairCore_mass_le {N : ℕ} (a b : TaggedStage N) :
    jointMass (taggedPairCore a b) ≤
      |a.1| * (|b.1| * (if potentialPair a.2 b.2 then 1 else 0)) := by
  by_cases h : potentialPair a.2 b.2
  · rw [if_pos h, mul_one, taggedPairCore, jointMass_smul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (sourcePairCore_mass a.2 b.2)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
  · simp only [if_neg h, taggedPairCore,
      sourcePairCore_eq_zero_of_not_potential a.2 b.2 h, smul_zero, jointMass_zero,
      mul_zero, le_refl]

theorem epsilonShift_constant {N : ℕ} (p : Joint (RegisterMatrix N)) (g : ℝ) :
    (jointAtCoupling g (epsilonShift p)).coeff 0 = 0 := by
  simp [epsilonShift, map_mul, jointAtCoupling_C]

/-- The source-specific residue removes the generic inner factor two. -/
theorem tagged_commutator_norm_le {N : ℕ} (a b : TaggedStage N) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖pfComm (jointEval ε g (taggedValue a)) (jointEval ε g (taggedValue b))‖ ≤
      |ε| * jointMass (taggedPairCore a b) := by
  have he : pfComm (jointEval ε g (taggedValue a)) (jointEval ε g (taggedValue b)) =
      jointEval ε g (epsilonShift (taggedPairCore a b)) := by
    rw [← taggedValue_commutator_epsilonShift]
    simp only [map_sub, map_mul, pfComm]
  rw [he]
  exact (jointEval_epsilon_bound _ ε g hε hg (epsilonShift_constant _ g)).trans
    (mul_le_mul_of_nonneg_left (jointMass_epsilonShift_le _) (abs_nonneg ε))

private theorem sum_map_le {α : Type} (xs : List α) (f h : α → ℝ)
    (hle : ∀ x ∈ xs, f x ≤ h x) : (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle x (by simp))
      (ih (fun y hy => hle y (by simp only [List.mem_cons]; exact Or.inr hy)))

def pairCoreMass {N : ℕ} (xs : List (TaggedStage N)) : ℝ :=
  (xs.map (fun a => (xs.map (fun b => jointMass (taggedPairCore a b))).sum)).sum

theorem pairCoreMass_le {N : ℕ} (xs : List (TaggedStage N)) :
    pairCoreMass xs ≤ potentialPairWeight xs := by
  unfold pairCoreMass potentialPairWeight
  apply sum_map_le
  intro a _
  calc
    _ ≤ (xs.map (fun b => |a.1| *
        (|b.1| * (if potentialPair a.2 b.2 then 1 else 0)))).sum :=
      sum_map_le xs _ _ (fun b _ => taggedPairCore_mass_le a b)
    _ = _ := List.sum_map_mul_left xs _ _

theorem pairCoreMass_taggedStages_linear (N k : ℕ) :
    pairCoreMass (taggedStages N k) ≤ 10*(N : ℝ)*(7/3 : ℝ)^(2*k) :=
  (pairCoreMass_le _).trans (potentialPairWeight_taggedStages_linear N k)

theorem tagged_commutator_sum_le {N : ℕ} (xs : List (TaggedStage N))
    (ε g : ℝ) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    (xs.map (fun a => (xs.map (fun b =>
      ‖pfComm (jointEval ε g (taggedValue a))
        (jointEval ε g (taggedValue b))‖)).sum)).sum ≤ |ε| * pairCoreMass xs := by
  unfold pairCoreMass
  rw [← List.sum_map_mul_left]
  apply sum_map_le
  intro a _
  rw [← List.sum_map_mul_left]
  exact sum_map_le xs _ _ (fun b _ => tagged_commutator_norm_le a b ε g hε hg)

/-- A linear-N inner budget for the exact original Suzuki generators, with
all repeated and negative stages retained. This is not the full nested budget. -/
theorem original_commutator_sum_linear (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    (hs.map (fun X => (hs.map (fun Y => ‖pfComm X Y‖)).sum)).sum ≤
      |ε| * (10*(N : ℝ)*(7/3 : ℝ)^(2*k)) := by
  dsimp only
  rw [← taggedStages_map_actual N k ε g]
  simp only [List.map_map, Function.comp_def]
  exact (tagged_commutator_sum_le (taggedStages N k) ε g hε hg).trans
    (mul_le_mul_of_nonneg_left (pairCoreMass_taggedStages_linear N k) (abs_nonneg ε))

#print axioms sourcePairCore_eq_zero_of_not_potential
#print axioms taggedValue_commutator_epsilonShift
#print axioms taggedPairCore_mass_le
#print axioms epsilonShift_constant
#print axioms tagged_commutator_norm_le
#print axioms pairCoreMass_le
#print axioms pairCoreMass_taggedStages_linear
#print axioms tagged_commutator_sum_le
#print axioms original_commutator_sum_linear
end TrotterNonquadraticResearch
