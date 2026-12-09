import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlReference
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlDiscrete
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
Identify the actual finite-prefix X/Toffoli references with the canonical
outer+old controlled reference. The proof consumes their complete basis
actions and the canonical controlLift basis law. It then reuses the already
proved complete physical J-intertwinings, including the literal inverse.

No matrix is emitted by a constructor and no successful gate-action premise
is accepted by the final statements. CNOT correctness always requires distinct
old control/target; an aliased old tag retains Word's empty fallback only.
N=0 introduces no address, and N=1 introduces no distinct old CNOT pair.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlCanonicalDiscrete

open Matrix TaylorFiniteInstructions
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem ket_column {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (x y : I) : ApplyGate U (Qatlib.Foundations.PureStateMath.Ket y) x = U x y := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

private theorem matrix_eq_of_basis {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (h : ∀ y, ApplyGate A (Qatlib.Foundations.PureStateMath.Ket y) = ApplyGate B (Qatlib.Foundations.PureStateMath.Ket y)) : A = B := by
  ext x y
  simpa only [ket_column] using congrFun (h y) x

/-- Elementary linear algebra for a proved basis permutation. Final discrete
consumers below supply this premise from the actual X/CNOT gate theorems. -/
private theorem controlLift_basis_permutation (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (f : Reg N → Reg N) (hf : ∀ d, ApplyGate U (Qatlib.Foundations.PureStateMath.Ket d) = Qatlib.Foundations.PureStateMath.Ket (f d)) (y : Reg (N + 1)) :
    ApplyGate (FiniteKnownControlReference.controlLift N U) (Qatlib.Foundations.PureStateMath.Ket y) =
      if y 0 then Qatlib.Foundations.PureStateMath.Ket (FiniteKnownControlReference.join N true
        (f (FiniteKnownControlReference.oldRead N y))) else Qatlib.Foundations.PureStateMath.Ket y := by
  cases hy : y 0
  · simpa only [hy, Bool.false_eq_true, if_false] using
      FiniteKnownControlReference.controlLift_ket_false N U y hy
  · rw [FiniteKnownControlReference.controlLift_ket_true N U y hy]
    simp only [if_true]
    have he (d : Reg N) : U d (FiniteKnownControlReference.oldRead N y) =
        Qatlib.Foundations.PureStateMath.Ket (f (FiniteKnownControlReference.oldRead N y)) d := by
      rw [← ket_column U d (FiniteKnownControlReference.oldRead N y)]
      exact congrFun (hf (FiniteKnownControlReference.oldRead N y)) d
    simp_rw [he]
    change (∑ d : Reg N,
      (if d = f (FiniteKnownControlReference.oldRead N y) then (1 : ℂ) else 0) •
        Qatlib.Foundations.PureStateMath.Ket (FiniteKnownControlReference.join N true d)) = _
    simp [ite_smul]

private theorem join_read (N : ℕ) (y : Reg (N + 1)) :
    FiniteKnownControlReference.join N (y 0) (FiniteKnownControlReference.oldRead N y) = y :=
  (FinitePauliControlPrefix.readEquiv N).symm_apply_apply y

/-- The canonical reader keeps every old coordinate when one is updated. -/
theorem join_update (N : ℕ) (b : Bool) (d : Reg N) (t : Fin N) (v : Bool) :
    FiniteKnownControlReference.join N b (Function.update d t v) =
      Function.update (FiniteKnownControlReference.join N b d) t.succ v := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero t))]
    rfl
  · simp only [FiniteKnownControlReference.join_succ]
    by_cases hkt : k = t
    · subst k
      rw [Function.update_self, Function.update_self]
    · have hne : k.succ ≠ t.succ := fun h => hkt (Fin.succ_injective N h)
      rw [Function.update_of_ne hkt, Function.update_of_ne hne,
        FiniteKnownControlReference.join_succ]

private theorem old_x_basis {N : ℕ} (t : Fin N) (d : Reg N) :
    ApplyGate (wireGate N t PauliX) (Qatlib.Foundations.PureStateMath.Ket d) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update d t (d t ^^ true)) := by
  rw [applyGate_wireGate_ket]
  cases hd : d t <;> simp [PauliX, permMatrix]

/-- Full matrix equality with the actual controlled-X prefix word. -/
theorem xReference_eq_gateReference {N : ℕ} (t : Fin N) :
    FiniteKnownControlDiscrete.xReference t = FiniteKnownControlReference.gateReference (.x t) := by
  apply matrix_eq_of_basis
  intro y
  rw [FiniteKnownControlDiscrete.xReference_basis]
  change Qatlib.Foundations.PureStateMath.Ket (Function.update y t.succ (y t.succ ^^ y 0)) =
    ApplyGate (FiniteKnownControlReference.controlLift N (wireGate N t PauliX)) (Qatlib.Foundations.PureStateMath.Ket y)
  rw [controlLift_basis_permutation N _
    (fun d => Function.update d t (d t ^^ true)) (old_x_basis t)]
  cases hy : y 0
  · simp [Function.update_eq_self]
  · simp only [if_true]
    rw [join_update]
    have hj : FiniteKnownControlReference.join N true
        (FiniteKnownControlReference.oldRead N y) = y := by
      rw [← hy]
      exact join_read N y
    rw [hj]
    rfl

/-- Full matrix equality with the actual fifteen-tag prefix Toffoli. The
third local wire is old target data and no old workspace is clean. -/
theorem cnotReference_eq_gateReference {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    FiniteKnownControlDiscrete.cnotReference c t =
      FiniteKnownControlReference.gateReference (.cnot c t) := by
  apply matrix_eq_of_basis
  intro y
  rw [FiniteKnownControlDiscrete.cnotReference_basis c t hct]
  change Qatlib.Foundations.PureStateMath.Ket (Function.update y t.succ (y t.succ ^^ (y 0 && y c.succ))) =
    ApplyGate (FiniteKnownControlReference.controlLift N (cnotGate N c t)) (Qatlib.Foundations.PureStateMath.Ket y)
  rw [controlLift_basis_permutation N _
    (fun d => Function.update d t (d t ^^ d c)) (applyGate_cnotGate_ket N c t hct)]
  cases hy : y 0
  · simp [Function.update_eq_self]
  · simp only [if_true, Bool.true_and]
    rw [join_update]
    have hj : FiniteKnownControlReference.join N true
        (FiniteKnownControlReference.oldRead N y) = y := by
      rw [← hy]
      exact join_read N y
    rw [hj]
    rfl

/-- Canonical strong physical X law with the actual same J. -/
theorem x_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.x t)) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * FiniteKnownControlReference.gateReference (.x t) := by
  simpa only [xReference_eq_gateReference] using FiniteKnownControlDiscrete.x_intertwining t b

theorem cnot_intertwining {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.cnot c t)) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * FiniteKnownControlReference.gateReference (.cnot c t) := by
  simpa only [cnotReference_eq_gateReference c t hct] using
    FiniteKnownControlDiscrete.cnot_intertwining c t hct b

theorem canonical_x_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.x t)) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * FiniteKnownControlReference.gateReference (.x t) :=
  x_intertwining t b

theorem canonical_cnot_intertwining {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.cnot c t)) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * FiniteKnownControlReference.gateReference (.cnot c t) :=
  cnot_intertwining c t hct b

/-- Literal inverse words, retaining the same complete clean-new-work frame. -/
theorem x_inverse_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (wordAdjoint (FiniteKnownControlWord.stepWord b (.x t))) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (FiniteKnownControlReference.gateReference (.x t))ᴴ := by
  simpa only [xReference_eq_gateReference] using
    FiniteKnownControlDiscrete.x_inverse_intertwining t b

theorem cnot_inverse_intertwining {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.matrix (wordAdjoint (FiniteKnownControlWord.stepWord b (.cnot c t))) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (FiniteKnownControlReference.gateReference (.cnot c t))ᴴ := by
  simpa only [cnotReference_eq_gateReference c t hct] using
    FiniteKnownControlDiscrete.cnot_inverse_intertwining c t hct b

theorem canonical_x_adjoint_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    (FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.x t)))ᴴ *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (FiniteKnownControlReference.gateReference (.x t))ᴴ := by
  have hh := x_inverse_intertwining t b
  rw [FiniteKnownControlWord.matrix_wordAdjoint _
    (FiniteKnownControlWord.stepWord_legal (.x t) b)] at hh
  exact hh

theorem canonical_cnot_adjoint_intertwining {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    (FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.cnot c t)))ᴴ *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (FiniteKnownControlReference.gateReference (.cnot c t))ᴴ := by
  have hh := cnot_inverse_intertwining c t hct b
  rw [FiniteKnownControlWord.matrix_wordAdjoint _
    (FiniteKnownControlWord.stepWord_legal (.cnot c t) b)] at hh
  exact hh

theorem x_reference_unitary {N : ℕ} (t : Fin N) :
    FiniteKnownControlReference.gateReference (.x t) ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ := by
  rw [← xReference_eq_gateReference]
  exact FiniteKnownControlDiscrete.xReference_unitary t

theorem cnot_reference_unitary {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    FiniteKnownControlReference.gateReference (.cnot c t) ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ := by
  rw [← cnotReference_eq_gateReference c t hct]
  exact FiniteKnownControlDiscrete.cnotReference_unitary c t hct

/-- Explicit invalid-tag boundary: the constructor's empty fallback is
preserved, without a canonical controlled-CNOT correctness claim. -/
theorem aliased_cnot_fallback {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.stepWord b (.cnot t t) = [] := by
  simp [FiniteKnownControlWord.stepWord]

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlCanonicalDiscrete
