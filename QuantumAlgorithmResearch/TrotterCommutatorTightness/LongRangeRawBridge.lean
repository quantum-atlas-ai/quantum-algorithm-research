import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNestedMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticTupleBudget

/-! The actual Frozen raw tuple budgets are exactly the position-indexed
local-tail recursion. The tuple head is innermost; repeated and zero source
positions remain distinct choices throughout the finite sums. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem chosenList_cons_position
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) {m : ℕ}
    (a : Fin xs.length) (idx : Fin m → Fin xs.length) :
    pfChosenList xs (Fin.cons a idx) = xs.get a :: pfChosenList xs idx := by
  simp [pfChosenList,List.finRange,List.map_ofFn,List.ofFn_succ,Function.comp_def]

/-- Exact actual-list inner budget, with every original position counted.
The successor removes the tuple head and feeds its commutator into the
remaining fold, matching the source's head-innermost convention. -/
theorem pfCommAlphaInner_eq_localTailMass
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ))
    (P : Matrix (V → Fin 2) (V → Fin 2) ℂ) (m : ℕ) :
    pfCommAlphaInner xs P m =
      localTailMass (fun i : Fin xs.length => xs.get i) m P := by
  induction m generalizing P with
  | zero => simpa only [localTailMass] using pf_comm_alpha_inner_zero xs P
  | succ m ih =>
    unfold pfCommAlphaInner
    rw [TrotterNonquadraticResearch.sum_tuple_cons m,localTailMass]
    apply Finset.sum_congr rfl
    intro a _
    rw [← ih (xs.get a * P - P * xs.get a)]
    unfold pfCommAlphaInner
    apply Finset.sum_congr rfl
    intro idx _
    rw [chosenList_cons_position]
    rfl

/-- The first source position is the genuine root of every full raw tuple;
the remaining p arbitrary positions are the exact local-tail recursion. -/
theorem pfCommAlphaSelf_eq_localTailMass_sum
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) (p : ℕ) :
    pfCommAlphaSelf xs (p+1) =
      ∑ i : Fin xs.length,
        localTailMass (fun j : Fin xs.length => xs.get j) p (xs.get i) := by
  unfold pfCommAlphaSelf
  rw [TrotterNonquadraticResearch.sum_tuple_cons p]
  apply Finset.sum_congr rfl
  intro a _
  rw [← pfCommAlphaInner_eq_localTailMass xs (xs.get a) p]
  unfold pfCommAlphaInner
  apply Finset.sum_congr rfl
  intro idx _
  rw [chosenList_cons_position]

/-- Order zero retains exactly the supplied innermost matrix, even for an
empty source list. -/
theorem raw_inner_zero
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ))
    (P : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    pfCommAlphaInner xs P 0 = ‖P‖ := by
  rw [pfCommAlphaInner_eq_localTailMass,localTailMass]

/-- An empty source has no positive-length outer position tuples. -/
theorem raw_empty_inner_succ
    (P : Matrix (V → Fin 2) (V → Fin 2) ℂ) (m : ℕ) :
    pfCommAlphaInner ([] : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) P (m+1) = 0 := by
  rw [pfCommAlphaInner_eq_localTailMass,localTailMass]
  simp

/-- Empty full raw tuples vanish at every positive tuple arity. -/
theorem raw_empty_self_succ (p : ℕ) :
    pfCommAlphaSelf ([] : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) (p+1) = 0 := by
  rw [pfCommAlphaSelf_eq_localTailMass_sum]
  simp

#print axioms pfCommAlphaInner_eq_localTailMass
#print axioms pfCommAlphaSelf_eq_localTailMass_sum
#print axioms raw_inner_zero
#print axioms raw_empty_inner_succ
#print axioms raw_empty_self_succ
end TrotterLongRangeResearch
