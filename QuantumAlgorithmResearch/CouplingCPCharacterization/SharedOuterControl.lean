import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedSpectator
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The paid coherent outer control of the actual reflection

The actual body excludes both allocated outer bits. Only the extra input
is initialized zero. The control and every internal body bit are arbitrary.
This endpoint controls the actual reflection; it does not yet establish an
error bound against the spectator-extended ideal Householder target.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical

theorem sharedReflection_outer_admissible (s r q : ℕ) (v : List ℚ) :
    SharedAdmissible (sharedOuterFlag s r q) (sharedOuterExtra s r q)
      (sharedReflectionNativeAt s r q v) := by
  have hd := (sharedLower_legal_iff _).mp (sharedReflectionWord_legal s r q v)
  have hf := sharedReflectionNativeAt_outside s r q (sharedOuterFlag s r q) (le_refl _)
  have he := sharedReflectionNativeAt_outside s r q (sharedOuterExtra s r q)
    (by dsimp [sharedOuterFlag,sharedOuterExtra]; omega)
  have hfe : sharedOuterFlag s r q ≠ sharedOuterExtra s r q := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [sharedOuterFlag,sharedOuterExtra] at hv
    omega
  intro g hg
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_cons.mpr ⟨?_,hd g hg⟩⟩
  · intro hm
    rcases List.mem_cons.mp hm with hm|hm
    · exact hfe hm
    · exact hf (sharedReflectionNativeAt_within s r q v g hg hm)
  · intro hm
    exact he (sharedReflectionNativeAt_within s r q v g hg hm)

def sharedOuterReflectionWord (s r q : ℕ) (v : List ℚ) : List FiniteGateCode :=
  sharedLower (sharedControl (sharedOuterFlag s r q) (sharedOuterExtra s r q)
    (sharedReflectionNativeAt s r q v))

def sharedOuterReflectionBill (s r q : ℕ) (v : List ℚ) : ℕ :=
  ((sharedReflectionNativeAt s r q v).map sharedControlCost).sum

/-- Complete complex columns for both control branches. There is no clean
body, zero control, state preparation or correctness certificate input. -/
theorem sharedOuterReflection_columns (s r q : ℕ) (v : List ℚ) :
    ControlledOnClean (sharedOuterFlag s r q) (sharedOuterExtra s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v))
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) :=
  sharedControl_columns _ _ _ (sharedReflection_outer_admissible s r q v)

theorem sharedOuterReflection_extra_clean (s r q : ℕ) (v : List ℚ)
    (x y : Reg (sharedWidth s r q)) (hx : x (sharedOuterExtra s r q) = false)
    (hy : y (sharedOuterExtra s r q) ≠ false) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) y x = 0 :=
  sharedControl_extra_clean _ _ _ (sharedReflection_outer_admissible s r q v) x y hx hy

/-- The same fully emitted word supplies exact fees, a uniform overhead,
global unitarity, both coherent branches and exact extra restoration. -/
theorem sharedOuterReflection_endpoint (s r q : ℕ) (v : List ℚ) :
    finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) =
      sharedOuterReflectionBill s r q v ∧
    sharedOuterReflectionBill s r q v ≤ 17 * sharedReflectionBill s r q v ∧
    ControlledOnClean (sharedOuterFlag s r q) (sharedOuterExtra s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v))
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) ∧
    (∀ x y : Reg (sharedWidth s r q), x (sharedOuterExtra s r q) = false →
      y (sharedOuterExtra s r q) ≠ false →
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) y x = 0) := by
  have h := sharedControl_endpoint _ _ _ (sharedReflection_outer_admissible s r q v)
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,h.2.2.2.2.2,
    sharedOuterReflection_extra_clean s r q v⟩
  simpa only [sharedReflectionNativeAt_lower, sharedReflectionWord_length,
    sharedOuterReflectionBill] using h.2.2.2.2.1

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
