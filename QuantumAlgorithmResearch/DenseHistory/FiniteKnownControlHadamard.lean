import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlReference
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The actual seventeen-tag Hadamard component of ControlWord, on the same
global clean-new-scratch frame. We reuse the proved exact local CH matrix;
no one-qubit V identity, square-root algebra or source-action premise is
reproved or supplied by the caller. Local context transport covers arbitrary
old and new scratch contents. The final rectangular intertwining retains
the complete outer+old state and proves restoration of the extra scratch.

N=1 uses the actual injection Fin 3 into Fin (N+2), never Fin 3 into Fin 2.
The references are proof objects and are absent from the finite constructor.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlHadamard

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem bits_eq (c t s c' t' s' : Bool) :
    FinitePauliCentral.bits c t s = FinitePauliCentral.bits c' t' s' ↔
      c = c' ∧ t = t' ∧ s = s' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The full local CH reference preserves its third wire, even when dirty.
This is a coordinate consequence of the already proved actual CH matrix. -/
theorem local_matrix_pair :
    FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledH =
      FiniteKnownControlRotation.controlledMatrix (0 : Fin 3) 1 Hadamard := by
  ext x y
  have hx : x = FinitePauliCentral.bits (x 0) (x 1) (x 2) :=
    (FiniteKnownControlConstants.readEquiv.symm_apply_apply x).symm
  have hy : y = FinitePauliCentral.bits (y 0) (y 1) (y 2) :=
    (FiniteKnownControlConstants.readEquiv.symm_apply_apply y).symm
  rw [hx, hy]
  generalize x 0 = a, x 1 = u, x 2 = r, y 0 = c, y 1 = v, y 2 = s
  have hm := congrArg (fun M : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ =>
      M (a, (u, r)) (c, (v, s))) FiniteKnownControlConstants.controlledH_matrix
  change FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledH
      (FinitePauliCentral.bits a u r) (FinitePauliCentral.bits c v s) = _ at hm
  have hspec :
      (∀ k : Fin 3, k ≠ 1 →
        FinitePauliCentral.bits a u r k = FinitePauliCentral.bits c v s k) ↔
        a = c ∧ r = s := by
    constructor
    · intro h
      exact ⟨h 0 (by decide), h 2 (by decide)⟩
    · rintro ⟨rfl, rfl⟩ k hk
      fin_cases k
      · rfl
      · exact False.elim (hk rfl)
      · rfl
  have hwire : wireGate 3 1 Hadamard
      (FinitePauliCentral.bits a u r) (FinitePauliCentral.bits c v s) =
      if a = c ∧ r = s then Hadamard u v else 0 := by
    rw [wireGate_apply]
    change (if ∀ k : Fin 3, k ≠ 1 →
      FinitePauliCentral.bits a u r k = FinitePauliCentral.bits c v s k
      then Hadamard u v else 0) = _
    rw [ite_cond_congr (propext hspec)]
  rw [hm, FiniteKnownControlRotation.controlledMatrix_entry 0 1 (by decide)
    Hadamard hadamard_unitary, hwire]
  simp only [controlOracle, Qatlib.Concepts.BlockEncoding.LCU.select, TensorGate, Matrix.one_apply,
    bits_eq]
  cases a <;> cases c <;> by_cases hrs : r = s <;> by_cases huv : u = v <;>
    simp [FinitePauliCentral.bits, hrs, huv]

private theorem context_read {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L) :
    wireContextExtend e s (fun i => s (e i)) = s := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact (wire_context_extend a L e s).1 _ i
  · exact (wire_context_extend a L e s).2.1 _ j hj

private theorem context_add {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e s (ψ + φ) = wireContextEmbed e s ψ + wireContextEmbed e s φ := by
  simp [wireContextEmbed, add_smul, Finset.sum_add_distrib]

private theorem context_smul {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e s (z • ψ) = z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed, Finset.smul_sum, smul_smul]

private theorem context_target {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (t : Fin a) (x : Reg a) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    wireContextEmbed e s (multiWireState t x φ) =
      multiWireState (e t) (wireContextExtend e s x) φ := by
  simp only [multiWireState, context_add, context_smul, wire_context_ket,
    wire_context_update]

/-- Complete physical basis action of the actual H word. No clean premise
is used for any old bit or even for the extra spectator scratch. -/
theorem actual_basis {N : ℕ} (t : Fin N) (b : ℕ) (s : Reg (N + 2)) :
    ApplyGate (FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t))) (Qatlib.Foundations.PureStateMath.Ket s) =
      multiWireState (FiniteKnownControlWord.oldWire t) s
        (ApplyGate (if s (FiniteKnownControlWord.outer N) then Hadamard else 1)
          (Qatlib.Foundations.PureStateMath.Ket (s (FiniteKnownControlWord.oldWire t)))) := by
  let e := FiniteKnownControlWord.localFin3 t
  let x : Reg 3 := fun i => s (e i)
  have he : wireContextExtend e s x = s := context_read e s
  have hh := context_program e s FiniteKnownControlConstants.controlledH
    FiniteKnownControlConstants.controlledH_legal (Qatlib.Foundations.PureStateMath.Ket x)
  simp only [wire_context_ket, he, run_reflectionCompile] at hh
  have hlocal := FiniteKnownControlRotation.controlledMatrix_action
    (0 : Fin 3) 1 (by decide) Hadamard hadamard_unitary x (Qatlib.Foundations.PureStateMath.Ket (x 1))
  rw [multiWireState_ket] at hlocal
  change ApplyGate
      (FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t))) (Qatlib.Foundations.PureStateMath.Ket s) =
    wireContextEmbed e s
      (ApplyGate (FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledH) (Qatlib.Foundations.PureStateMath.Ket x)) at hh
  rw [local_matrix_pair, hlocal, context_target, he] at hh
  simpa only [x, e, FiniteKnownControlWord.localFin3_zero,
    FiniteKnownControlWord.localFin3_one] using hh

private theorem outer_ne_target {N : ℕ} (t : Fin N) :
    FiniteKnownControlWord.outer N ≠ FiniteKnownControlWord.oldWire t := by
  intro h
  have hv : (0 : ℕ) = t.val + 1 := congrArg Fin.val h
  omega

/-- Stronger full-space equality for this H component. In contrast to the
phase component, H never needs clean new work. -/
theorem actual_matrix_pair {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)) =
      FiniteKnownControlRotation.controlledMatrix
        (FiniteKnownControlWord.outer N) (FiniteKnownControlWord.oldWire t) Hadamard := by
  ext y x
  have hh := FiniteKnownControlRotation.controlledMatrix_action
    (FiniteKnownControlWord.outer N) (FiniteKnownControlWord.oldWire t) (outer_ne_target t)
    Hadamard hadamard_unitary x (Qatlib.Foundations.PureStateMath.Ket (x (FiniteKnownControlWord.oldWire t)))
  rw [multiWireState_ket] at hh
  have he := (actual_basis t b x).trans hh.symm
  simpa [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using congrFun he y

/-- Actual zero-scratch point insertion commutes with an old-prefix update.
No old input coordinate is initialized or forgotten. -/
theorem cleanPoint_update (N : ℕ) (x : Reg (N + 1)) (i : Fin (N + 1)) (v : Bool) :
    FiniteKnownControlWord.cleanPoint N (Function.update x i v) =
      Function.update (FiniteKnownControlWord.cleanPoint N x) (Fin.castAdd 1 i) v := by
  funext j
  refine Fin.addCases (m := N + 1) (n := 1) (fun k => ?_) (fun k => ?_) j
  · by_cases hki : k = i
    · subst k
      rw [FiniteKnownControlWord.cleanPoint_prefix, Function.update_self, Function.update_self]
    · have hne : Fin.castAdd 1 k ≠ Fin.castAdd 1 i :=
        fun h => hki (Fin.castAdd_injective _ _ h)
      rw [FiniteKnownControlWord.cleanPoint_prefix, Function.update_of_ne hki,
        Function.update_of_ne hne, FiniteKnownControlWord.cleanPoint_prefix]
  · have hne : Fin.natAdd (N + 1) k ≠ Fin.castAdd 1 i := by
      intro h
      have hv := congrArg Fin.val h
      have hi := i.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    rw [Function.update_of_ne hne]
    fin_cases k
    change FiniteKnownControlWord.cleanPoint N (Function.update x i v) (FiniteKnownControlWord.work N) =
      FiniteKnownControlWord.cleanPoint N x (FiniteKnownControlWord.work N)
    rw [FiniteKnownControlWord.cleanPoint_work, FiniteKnownControlWord.cleanPoint_work]

theorem cleanFrame_target {N : ℕ} (t : Fin N) (x : Reg (N + 1)) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    FiniteKnownControlWord.cleanFrame N *ᵥ multiWireState t.succ x φ =
      multiWireState (FiniteKnownControlWord.oldWire t) (FiniteKnownControlWord.cleanPoint N x) φ := by
  have he : Fin.castAdd 1 t.succ = FiniteKnownControlWord.oldWire t := by apply Fin.ext; rfl
  simp only [multiWireState, Matrix.mulVec_add, Matrix.mulVec_smul,
    FiniteKnownControlWord.cleanFrame_ket, cleanPoint_update, he]

private theorem matrix_intertwining_of_kets {H I : Type*} [Fintype H] [Fintype I]
    [DecidableEq I] (A : Matrix H H ℂ) (J : Matrix H I ℂ) (V : Matrix I I ℂ)
    (h : ∀ x, A *ᵥ (J *ᵥ Qatlib.Foundations.PureStateMath.Ket x) = J *ᵥ (V *ᵥ Qatlib.Foundations.PureStateMath.Ket x)) : A * J = J * V := by
  ext y x
  have hh := congrFun (h x) y
  simpa [Matrix.mulVec_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket] using hh

/-- Strong complete J-intertwining against the physical prefix pair
reference. Equality concerns all output wires, including restored scratch. -/
theorem pair_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N *
        FiniteKnownControlRotation.controlledMatrix (0 : Fin (N + 1)) t.succ Hadamard := by
  apply matrix_intertwining_of_kets
  intro x
  rw [FiniteKnownControlWord.cleanFrame_ket]
  change ApplyGate (FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)))
    (Qatlib.Foundations.PureStateMath.Ket (FiniteKnownControlWord.cleanPoint N x)) = _
  rw [actual_basis]
  have hp := FiniteKnownControlRotation.controlledMatrix_action
    (0 : Fin (N + 1)) t.succ (Ne.symm (Fin.succ_ne_zero t))
    Hadamard hadamard_unitary x (Qatlib.Foundations.PureStateMath.Ket (x t.succ))
  rw [multiWireState_ket] at hp
  change _ = FiniteKnownControlWord.cleanFrame N *ᵥ
    ApplyGate (FiniteKnownControlRotation.controlledMatrix (0 : Fin (N + 1)) t.succ Hadamard) (Qatlib.Foundations.PureStateMath.Ket x)
  rw [hp, cleanFrame_target]
  have ho : FiniteKnownControlWord.outer N = Fin.castAdd 1 (0 : Fin (N + 1)) := rfl
  have ht : FiniteKnownControlWord.oldWire t = Fin.castAdd 1 t.succ := by apply Fin.ext; rfl
  simp only [ho, ht, FiniteKnownControlWord.cleanPoint_prefix]

theorem pair_eq_gateReference {N : ℕ} (t : Fin N) :
    FiniteKnownControlRotation.controlledMatrix (0 : Fin (N + 1)) t.succ Hadamard =
      FiniteKnownControlReference.gateReference (.h t) := by
  rw [FiniteKnownControlReference.rotation_controlledMatrix_eq_controlLift t Hadamard hadamard_unitary]
  rfl

/-- Required actual unified-reference bridge, without any supplied action law. -/
theorem h_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)) *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * FiniteKnownControlReference.gateReference (.h t) := by
  rw [← pair_eq_gateReference]
  exact pair_intertwining t b

theorem h_reference_unitary {N : ℕ} (t : Fin N) :
    FiniteKnownControlReference.gateReference (.h t) ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ := by
  rw [← pair_eq_gateReference]
  exact FiniteKnownControlRotation.controlledMatrix_unitary 0 t.succ
    (Ne.symm (Fin.succ_ne_zero t)) Hadamard

theorem h_actual_unitary {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)) ∈
      Matrix.unitaryGroup (Reg (N + 2)) ℂ :=
  reflectionProgramMatrix_unitary _ (FiniteKnownControlWord.stepWord_legal (.h t) b)

/-- Arbitrary coherent outer+old input, with equality of every physical
output amplitude; the only initialized coordinate is the new AND scratch. -/
theorem h_clean_action {N : ℕ} (t : Fin N) (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N + 1))) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)) *ᵥ
        (FiniteKnownControlWord.cleanFrame N *ᵥ ψ) =
      FiniteKnownControlWord.cleanFrame N *ᵥ
        (FiniteKnownControlReference.gateReference (.h t) *ᵥ ψ) := by
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun M => M *ᵥ ψ) (h_intertwining t b)

/-- The actual inverse obeys the same strong clean-new-scratch law. -/
theorem h_adjoint_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    (FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.h t)))ᴴ *
        FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (FiniteKnownControlReference.gateReference (.h t))ᴴ :=
  FiniteKnownControlWord.adjoint_intertwining _ _ _
    (h_actual_unitary t b)
    (h_reference_unitary t) (h_intertwining t b)

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlHadamard
