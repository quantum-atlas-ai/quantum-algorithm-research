import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticEpsilonShift
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSourceCommutators
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Exact epsilon residues of the actual labelled source commutators.
The coupling monomial and the source labels are retained. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def sourcePairCore {N : ℕ} : SourceLabel N → SourceLabel N → Joint (RegisterMatrix N)
  | Sum.inl (j,false), Sum.inl (k,true) =>
      if j=k then Polynomial.C (Polynomial.C (sourceCoreAB j)) else 0
  | Sum.inl (j,true), Sum.inl (k,false) =>
      if j=k then -Polynomial.C (Polynomial.C (sourceCoreAB j)) else 0
  | Sum.inl (j,_), Sum.inr e =>
      Polynomial.monomial 1 (Polynomial.C (sourceCoreOnsiteBond j e))
  | Sum.inr e, Sum.inl (j,_) =>
      -Polynomial.monomial 1 (Polynomial.C (sourceCoreOnsiteBond j e))
  | _, _ => 0

theorem labelJoint_commutator_epsilonShift {N : ℕ} (s t : SourceLabel N) :
    labelJoint s * labelJoint t - labelJoint t * labelJoint s =
      epsilonShift (sourcePairCore s t) := by
  rcases s with ⟨j,b⟩ | e <;> rcases t with ⟨k,c⟩ | f
  · cases b <;> cases c
    · simp only [labelJoint, sourcePairCore, epsilonShift_zero]
      by_cases h : j=k
      · subst k
        abel
      · exact jointAA_source_commutator_disjoint j k h
    · by_cases h : j=k
      · subst k
        simpa only [labelJoint, sourcePairCore, if_pos rfl, ite_true, epsilonShift_const] using
          jointAB_source_commutator j
      · simpa only [labelJoint, sourcePairCore, if_neg h, epsilonShift_zero] using
          jointAB_source_commutator_disjoint j k h
    · by_cases h : j=k
      · subst k
        simpa only [labelJoint, sourcePairCore, if_pos rfl, ite_true, epsilonShift_neg,
          epsilonShift_const] using jointBA_source_commutator j
      · simpa only [labelJoint, sourcePairCore, if_neg h, epsilonShift_zero] using
          jointBA_source_commutator_disjoint j k h
    · simp only [labelJoint, sourcePairCore, epsilonShift_zero]
      by_cases h : j=k
      · subst k
        abel
      · exact jointBB_source_commutator_disjoint j k h
  · cases b
    · simpa only [labelJoint, sourcePairCore, epsilonShift_coupling] using
        jointAC_source_commutator j f
    · simpa only [labelJoint, sourcePairCore, epsilonShift_coupling] using
        jointBC_source_commutator j f
  · cases c
    · simpa only [labelJoint, sourcePairCore, epsilonShift_neg, epsilonShift_coupling] using
        jointCA_source_commutator k e
    · simpa only [labelJoint, sourcePairCore, epsilonShift_neg, epsilonShift_coupling] using
        jointCB_source_commutator k e
  · simpa only [labelJoint, sourcePairCore, epsilonShift_zero] using
      jointCC_source_commutator e f

theorem sourcePairCore_mass {N : ℕ} (s t : SourceLabel N) :
    jointMass (sourcePairCore s t) ≤ 1 := by
  rcases s with ⟨j,b⟩ | e <;> rcases t with ⟨k,c⟩ | f
  · cases b <;> cases c
    · simp only [sourcePairCore, jointMass_zero]
      norm_num
    · by_cases h : j=k
      · simpa only [sourcePairCore, if_pos h, jointMass_C, polynomialMass_C] using
          sourceCoreAB_norm j
      · simp only [sourcePairCore, if_neg h, jointMass_zero]
        norm_num
    · by_cases h : j=k
      · simpa only [sourcePairCore, if_pos h, jointMass_neg, jointMass_C,
          polynomialMass_C] using sourceCoreAB_norm j
      · simp only [sourcePairCore, if_neg h, jointMass_zero]
        norm_num
    · simp only [sourcePairCore, jointMass_zero]
      norm_num
  · cases b <;>
      simpa only [sourcePairCore, jointMass_monomial, polynomialMass_C] using
        sourceCoreOnsiteBond_norm j f
  · cases c <;>
      simpa only [sourcePairCore, jointMass_neg, jointMass_monomial, polynomialMass_C] using
        sourceCoreOnsiteBond_norm k e
  · simp only [sourcePairCore, jointMass_zero]
    norm_num

@[simp] theorem sourcePairCore_same_kind {N : ℕ} (j k : Fin N) (b : Bool) :
    sourcePairCore (Sum.inl (j,b)) (Sum.inl (k,b)) = 0 := by
  cases b <;> rfl

@[simp] theorem sourcePairCore_bonds {N : ℕ} (e f : Fin (N-1)) :
    sourcePairCore (Sum.inr e) (Sum.inr f) = 0 := rfl

theorem sourcePairCore_onsite_distinct {N : ℕ} (j k : Fin N) (b c : Bool) (hjk : j ≠ k) :
    sourcePairCore (Sum.inl (j,b)) (Sum.inl (k,c)) = 0 := by
  cases b <;> cases c <;> simp only [sourcePairCore, if_neg hjk]

@[simp] theorem sourcePairCore_self {N : ℕ} (s : SourceLabel N) :
    sourcePairCore s s = 0 := by
  rcases s with ⟨j,b⟩ | e
  · exact sourcePairCore_same_kind j j b
  · exact sourcePairCore_bonds e e

theorem sourcePairCore_onsite_bond_disjoint {N : ℕ} (j : Fin N) (b : Bool)
    (e : Fin (N-1)) (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    sourcePairCore (Sum.inl (j,b)) (Sum.inr e) = 0 := by
  cases b <;>
    simp only [sourcePairCore, sourceCoreOnsiteBond_disjoint j e hleft hright, map_zero]

theorem sourcePairCore_bond_onsite_disjoint {N : ℕ} (j : Fin N) (b : Bool)
    (e : Fin (N-1)) (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    sourcePairCore (Sum.inr e) (Sum.inl (j,b)) = 0 := by
  cases b <;>
    simp only [sourcePairCore, sourceCoreOnsiteBond_disjoint j e hleft hright, map_zero] <;> abel

theorem jointEval_epsilonShift {N : ℕ} (q : Joint (RegisterMatrix N)) (ε g : ℝ) :
    jointEval ε g (epsilonShift q) = ε • jointEval ε g q := by
  simp only [epsilonShift, map_mul, jointEval_C, Polynomial.X,
    polynomialEval_monomial, pow_one, smul_mul_assoc, one_mul]

theorem jointMass_epsilonShift_le {N : ℕ} (q : Joint (RegisterMatrix N)) :
    jointMass (epsilonShift q) ≤ jointMass q := by
  have h := jointMass_mul (Polynomial.C (Polynomial.X : Polynomial (RegisterMatrix N))) q
  simpa only [epsilonShift, jointMass_C, Polynomial.X, polynomialMass_monomial,
    norm_one, one_mul] using h

#print axioms sourcePairCore
#print axioms epsilonShift
#print axioms epsilonShift_zero
#print axioms epsilonShift_neg
#print axioms epsilonShift_const
#print axioms epsilonShift_coupling
#print axioms labelJoint_commutator_epsilonShift
#print axioms sourcePairCore_mass
#print axioms sourcePairCore_same_kind
#print axioms sourcePairCore_bonds
#print axioms sourcePairCore_onsite_distinct
#print axioms sourcePairCore_self
#print axioms sourcePairCore_onsite_bond_disjoint
#print axioms sourcePairCore_bond_onsite_disjoint
#print axioms jointEval_epsilonShift
#print axioms jointMass_epsilonShift_le
end TrotterNonquadraticResearch
