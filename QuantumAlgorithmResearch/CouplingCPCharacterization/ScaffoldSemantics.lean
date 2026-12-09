import QuantumAlgorithmResearch.CouplingCPCharacterization.ScaffoldCore
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.MultiKnownQubitControl
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab

/-!
# Exact amplitude semantics of the emitted scaffold words

The fifteen Toffoli instructions and seventeen controlled-H instructions are
interpreted by the fixed finite-code semantics. Small matrix identities are
lifted through target fibers, without expanding the ambient register matrix.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Matrix
open scoped BigOperators

/-- The actual finite Toffoli word is the previously verified local table. -/
theorem toffoliCode_circuit (n : ℕ) (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteCodeCircuit n (toffoliCode a.val b.val t.val) =
      reflectionCompile (toffoliLocalSteps a b t) := by
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hatv : a.val ≠ t.val := fun h => hat (Fin.ext h)
  have hbtv : b.val ≠ t.val := fun h => hbt (Fin.ext h)
  simp [finiteCodeCircuit, toffoliCode, toffoliLocalSteps, reflectionCompile,
    reflectionGateMatrix, finiteCodeMatrix, a.isLt, b.isLt, t.isLt,
    habv, hatv, hbtv]

theorem toffoliCode_legal (n : ℕ) (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteWordLegal n (toffoliCode a.val b.val t.val) = true := by
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hatv : a.val ≠ t.val := fun h => hat (Fin.ext h)
  have hbtv : b.val ≠ t.val := fun h => hbt (Fin.ext h)
  simp [finiteWordLegal, toffoliCode, finiteCodeLegal, a.isLt, b.isLt, t.isLt,
    habv, hatv, hbtv]

theorem toffoliCode_length (a b t : ℕ) : (toffoliCode a b t).length = 15 := rfl

/-- All basis amplitudes, not just output probabilities, agree with Boolean AND-update. -/
theorem toffoliCode_run (n : ℕ) (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg n) :
    Run 1 (finiteCodeCircuit n (toffoliCode a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b))) := by
  rw [toffoliCode_circuit n a b t hab hat hbt]
  exact (local_toffoli_fifteen_exact n a b t hab hat hbt).2.2 x

private noncomputable def quarterMatrix : Matrix Bool Bool ℂ :=
  (tGate * tGate) * Hadamard * tGate * Hadamard * (tGateAdj * tGateAdj)

private theorem quarterMatrix_unitary : quarterMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  have hS := mul_mem_unitaryGroup tGate_mem_unitary tGate_mem_unitary
  have hD := mul_mem_unitaryGroup tGateAdj_mem_unitary tGateAdj_mem_unitary
  exact mul_mem_unitaryGroup
    (mul_mem_unitaryGroup (mul_mem_unitaryGroup
      (mul_mem_unitaryGroup hS hadamard_unitary) tGate_mem_unitary) hadamard_unitary) hD

private theorem sqrt_two_inverse : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have hsq := sqrt2_sq
    rw [h] at hsq
    norm_num at hsq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  calc
    (Real.sqrt 2 : ℂ)⁻¹ * 2 =
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
        rw [← pow_two, sqrt2_sq]
    _ = (Real.sqrt 2 : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem t_phase_value :
    Complex.exp (((Real.pi : ℂ) / 4) * Complex.I) =
      (Real.sqrt 2 : ℂ) / 2 + ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by
  have h := Complex.exp_ofReal_mul_I (Real.pi / 4)
  norm_num [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  exact h

private theorem tGateAdj_eq : tGateAdj = tGate.conjTranspose := by
  symm
  rw [tGate, tGateAdj, Rz, Matrix.diagonal_conjTranspose, Rz]
  congr 1
  funext b
  cases b
  · simp
  · change star (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofNat]

private theorem tGate_square : tGate * tGate = Qatlib.Concepts.GateVocabulary.GateVocab.phaseS := by
  ext i j
  cases i <;> cases j <;>
    simp [tGate, Rz, Qatlib.Concepts.GateVocabulary.GateVocab.phaseS, Matrix.mul_apply, t_phase_value]
  ring_nf
  norm_num [sqrt2_sq, Complex.I_sq]
  ring

private theorem tGateAdj_square :
    tGateAdj * tGateAdj = Qatlib.Concepts.GateVocabulary.GateVocab.phaseS.conjTranspose := by
  rw [tGateAdj_eq, ← Matrix.conjTranspose_mul, tGate_square]

private noncomputable def quarterA : ℂ :=
  (2 + (Real.sqrt 2 : ℂ)) / 4 + ((Real.sqrt 2 : ℂ) / 4) * Complex.I

private noncomputable def quarterB : ℂ :=
  -(Real.sqrt 2 : ℂ) / 4 + (((Real.sqrt 2 : ℂ) - 2) / 4) * Complex.I

/-- A compact exact two-by-two value, preserving its actual global phase. -/
private theorem quarterMatrix_apply (i j : Bool) :
    quarterMatrix i j = if i = j then quarterA else if i then -quarterB else quarterB := by
  have hc : (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) := by
    rw [pow_succ, sqrt2_sq]
  have hi : Complex.I^3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [quarterMatrix, tGate_square, tGateAdj_square]
  cases i <;> cases j <;>
    simp [Qatlib.Concepts.GateVocabulary.GateVocab.phaseS, Hadamard, tGate, Rz, Matrix.mul_apply,
      sqrt_two_inverse, t_phase_value, quarterA, quarterB] <;>
    ring_nf <;> norm_num [sqrt2_sq, Complex.I_sq, hc, hi] <;> ring

private theorem quarterMatrix_z_conjugation :
    quarterMatrix * PauliZ * quarterMatrix.conjTranspose = Hadamard := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, quarterMatrix_apply,
      quarterA, quarterB, PauliZ, Hadamard, sqrt_two_inverse, Complex.conj_ofNat] <;>
    ring_nf <;> norm_num [sqrt2_sq, Complex.I_sq] <;> ring

theorem quarterWord_legal (n : ℕ) (t : Fin n) :
    finiteWordLegal n (quarterWord t.val) = true := by
  simp [finiteWordLegal, quarterWord, finiteCodeLegal, t.isLt]

/-- The seven actual letters have the same local matrix on every physical target wire. -/
private theorem quarterWord_matrix (n : ℕ) (t : Fin n) :
    finiteCodeWordMatrix n (quarterWord t.val) = wireGate n t quarterMatrix := by
  simp [quarterWord, finite_phase_word_cons, finiteCodeMatrix, t.isLt,
    show finiteCodeWordMatrix n [] = 1 from rfl, wireGate_mul, quarterMatrix,
    Matrix.mul_assoc]

theorem controlledHCode_legal (n : ℕ) (c t : Fin n) (hct : c ≠ t) :
    finiteWordLegal n (controlledHCode c.val t.val) = true := by
  have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  have hq := quarterWord_legal n t
  have ha := (finite_gate_word_paid_adjoint_semantics n (quarterWord t.val)
    (0 : Qatlib.Foundations.PureStateMath.QState (Reg n)) hq).1
  simpa [controlledHCode, finiteWordLegal, finiteCodeLegal, c.isLt, t.isLt, hctv] using
    And.intro ha hq

theorem controlledHCode_length (c t : ℕ) : (controlledHCode c t).length = 17 := by
  simp [controlledHCode, finiteWordAdjoint, quarterWord]

private theorem controlledHCode_matrix (n : ℕ) (c t : Fin n) (hct : c ≠ t) :
    finiteCodeWordMatrix n (controlledHCode c.val t.val) =
      wireGate n t quarterMatrix * wireGate n t Hadamard * cnotGate n c t *
        wireGate n t Hadamard * wireGate n t quarterMatrix.conjTranspose := by
  have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  have hz : finiteCodeWordMatrix n [.h t.val, .cx c.val t.val, .h t.val] =
      wireGate n t Hadamard * cnotGate n c t * wireGate n t Hadamard := by
    simp [finite_phase_word_cons, finiteCodeMatrix, c.isLt, t.isLt, hctv,
      show finiteCodeWordMatrix n [] = 1 from rfl, Matrix.mul_assoc]
  rw [controlledHCode, finiteWordMatrix_append, finiteWordMatrix_append,
    finiteWordMatrix_adjoint n _ (quarterWord_legal n t), quarterWord_matrix, hz,
    wireGate_conjTranspose]
  simp only [Matrix.mul_assoc]

private theorem controlledHCode_fiber (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (x : Reg n) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (finiteCodeCircuit n (controlledHCode c.val t.val)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x c then Hadamard else 1) φ) := by
  rw [finite_phase_word_run, controlledHCode_matrix n c t hct]
  simp only [applyGate_mul, multiWireState_single, multiWireState_cnot c t hct]
  have hlocal : quarterMatrix * Hadamard * (if x c then PauliX else 1) *
      Hadamard * quarterMatrix.conjTranspose = if x c then Hadamard else 1 := by
    cases hx : x c
    · simp only [Bool.false_eq_true, if_false, Matrix.mul_one]
      rw [Matrix.mul_assoc quarterMatrix Hadamard Hadamard, hadamard_mul_self, Matrix.mul_one]
      exact Matrix.mem_unitaryGroup_iff.mp quarterMatrix_unitary
    · simp only [if_true]
      rw [Matrix.mul_assoc quarterMatrix Hadamard PauliX,
        Matrix.mul_assoc quarterMatrix (Hadamard * PauliX) Hadamard,
        Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_x_conjugation, quarterMatrix_z_conjugation]
  have hact := congrArg (fun M : Matrix Bool Bool ℂ => ApplyGate M φ) hlocal
  simpa only [applyGate_mul] using congrArg (multiWireState t x) hact

/-- Controlled H on every basis vector, retaining its exact complex amplitudes. -/
theorem controlledHCode_run (n : ℕ) (c t : Fin n) (hct : c ≠ t) (x : Reg n) :
    Run 1 (finiteCodeCircuit n (controlledHCode c.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      if x c then ∑ b : Bool, Hadamard b (x t) • Qatlib.Foundations.PureStateMath.Ket (Function.update x t b)
      else Qatlib.Foundations.PureStateMath.Ket x := by
  rw [← multiWireState_ket t x, controlledHCode_fiber n c t hct]
  cases hx : x c
  · simp
  · simp only [if_true]
    rw [← multiWireState_single, multiWireState_ket, applyGate_wireGate_ket]
    simp [add_comm]

/-- Full frozen finite-scaffold endpoint, without importing research contracts. -/
theorem scaffold_endpoint :
    (∀ (n : ℕ) (a b t : Fin n), a ≠ b → a ≠ t → b ≠ t →
      finiteWordLegal n (toffoliCode a.val b.val t.val) = true ∧
      (toffoliCode a.val b.val t.val).length = 15 ∧
      ∀ x : Reg n,
        Run 1 (finiteCodeCircuit n (toffoliCode a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b)))) ∧
    (∀ (n : ℕ) (c t : Fin n), c ≠ t →
      finiteWordLegal n (controlledHCode c.val t.val) = true ∧
      (controlledHCode c.val t.val).length = 17 ∧
      ∀ x : Reg n,
        Run 1 (finiteCodeCircuit n (controlledHCode c.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
          if x c then ∑ b : Bool, Hadamard b (x t) • Qatlib.Foundations.PureStateMath.Ket (Function.update x t b)
          else Qatlib.Foundations.PureStateMath.Ket x) := by
  exact ⟨fun n a b t hab hat hbt => ⟨toffoliCode_legal n a b t hab hat hbt,
    toffoliCode_length _ _ _, toffoliCode_run n a b t hab hat hbt⟩,
    fun n c t hct => ⟨controlledHCode_legal n c t hct,
      controlledHCode_length _ _, controlledHCode_run n c t hct⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
