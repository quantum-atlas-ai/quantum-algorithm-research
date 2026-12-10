import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLocalStepBudget
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPrefixCore
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The original half-forward/half-reverse list sums to the full formal
Hamiltonian without merging or deleting any stage positions. -/
theorem taggedStages_zero_value_sum (N : ℕ) :
    ((taggedStages N 0).map taggedValue).sum = (jointInput N).sum := by
  rw [taggedStages_map_joint]
  simp only [jointSuzuki, List.sum_append, ← List.smul_sum, List.sum_reverse]
  rw [← add_smul, show (1/2 : ℝ)+(1/2)=1 by norm_num, one_smul]

private theorem jointMass_list_sum {R : Type} [NormedRing R] (xs : List (Joint R)) :
    jointMass xs.sum ≤ (xs.map jointMass).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (jointMass_add p xs.sum).trans (add_le_add le_rfl ih)

private theorem tagged_sum_commutator {N : ℕ} (xs : List (TaggedStage N))
    (p : Joint (RegisterMatrix N)) :
    (xs.map taggedValue).sum*p-p*(xs.map taggedValue).sum =
      (xs.map (fun z => taggedValue z*p-p*taggedValue z)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul, mul_zero]; abel
  | cons z xs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
    rw [← ih]
    abel

private theorem tagged_sum_commutator_mass_le {N : ℕ} (xs : List (TaggedStage N))
    (p : Joint (RegisterMatrix N)) :
    jointMass ((xs.map taggedValue).sum*p-p*(xs.map taggedValue).sum) ≤
      (xs.map (fun z => jointMass (taggedValue z*p-p*taggedValue z))).sum := by
  rw [tagged_sum_commutator]
  simpa only [List.map_map, Function.comp_def] using
    jointMass_list_sum (xs.map (fun z => taggedValue z*p-p*taggedValue z))

theorem spatialSupport_hamiltonian_mass_le {N : ℕ} (lo hi : ℕ)
    (p : Joint (RegisterMatrix N)) (hp : SpatialSupport lo hi p) :
    jointMass ((jointInput N).sum*p-p*(jointInput N).sum) ≤
      3*((touchingLabels N lo hi).card : ℝ)*jointMass p := by
  have ha := tagged_sum_commutator_mass_le (taggedStages N 0) p
  rw [taggedStages_zero_value_sum] at ha
  have hs := spatialSupport_stage_mass_sum N 0 lo hi p hp
  simp only [rho_zero, mul_one] at hs
  exact ha.trans hs

/-- The interval bound is supplied by the actual residue locality theorem,
as already consumed in the original stage-position mass sum. -/
theorem nestedResidue_hamiltonian_mass_le {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) :
    jointMass ((jointInput N).sum*nestedResidue a b us-
      nestedResidue a b us*(jointInput N).sum) ≤
      3*(7+3*(us.length : ℝ))*jointMass (nestedResidue a b us) := by
  have ha := tagged_sum_commutator_mass_le (taggedStages N 0) (nestedResidue a b us)
  rw [taggedStages_zero_value_sum] at ha
  have hs := nestedResidue_stage_mass_sum 0 a b us
  simp only [rho_zero, mul_one] at hs
  exact ha.trans hs

/-- The total path length includes its two inner root positions. Empty and
one-position lists have zero residue and are covered without a length premise. -/
theorem taggedNestedResidue_hamiltonian_mass_le {N : ℕ} (xs : List (TaggedStage N)) :
    jointMass ((jointInput N).sum*taggedNestedResidue xs-
      taggedNestedResidue xs*(jointInput N).sum) ≤
      3*(3*(xs.length : ℝ)+1)*jointMass (taggedNestedResidue xs) := by
  have he : (0 : Joint (RegisterMatrix N))-0=0 := by abel
  cases xs with
  | nil => simp [taggedNestedResidue, he]
  | cons a xs =>
    cases xs with
    | nil => simp [taggedNestedResidue, he]
    | cons b us =>
      simp only [taggedNestedResidue, List.length_cons, Nat.cast_add, Nat.cast_one]
      convert nestedResidue_hamiltonian_mass_le a b us using 1
      ring

#print axioms taggedStages_zero_value_sum
#print axioms spatialSupport_hamiltonian_mass_le
#print axioms nestedResidue_hamiltonian_mass_le
#print axioms taggedNestedResidue_hamiltonian_mass_le
end TrotterNonquadraticResearch
