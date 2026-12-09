module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATCircuit
public import Mathlib.Data.Nat.Log

/-!

# Uniform circuit reduction for Sum-QLS with positive square-root factors
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public noncomputable section

open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

namespace SumQLSSat

open SumQLSRound2 (columnMass rowProjection)

variable {n m : ℕ}

/-- Padding repeats the first clause and gives the label register a binary size. -/
def padFormula (F : Formula n m) (hm : 0 < m) (l : ℕ) : Formula n (2 ^ l) :=
  fun j => if hj : j.val < m then F ⟨j.val, hj⟩ else F ⟨0, hm⟩

/-- Padding to a size at least the original clause count preserves every satisfying assignment. -/
theorem padFormula_satisfies (F : Formula n m) (hm : 0 < m) {l : ℕ}
    (hl : m ≤ 2 ^ l) (s : Assignment n) :
    Satisfies (padFormula F hm l) s ↔ Satisfies F s := by
  constructor
  · intro h j
    have hj : j.val < 2 ^ l := j.isLt.trans_le hl
    simpa [padFormula, j.isLt] using h ⟨j.val, hj⟩
  · intro h j
    unfold padFormula
    split
    · exact h _
    · exact h _

/-- A positive clause count can be padded to a power of two with fewer than twice as many clauses. -/
theorem binary_padding_bounds (hm : 0 < m) :
    Nat.clog 2 m ≤ m ∧ m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2 * m := by
  refine ⟨Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le, Nat.le_pow_clog (by decide) _, ?_⟩
  cases hl : Nat.clog 2 m with
  | zero => simp; omega
  | succ l =>
    have hlt : l < Nat.clog 2 m := by omega
    have hsmall := Nat.pow_lt_of_lt_clog (b := 2) hlt
    rw [pow_succ]
    omega

/-- An ancillary register is packed into the prefix before the data wires. -/
def prefixRegister (l a : ℕ) : (Fin (2 ^ l) × Assignment a) ≃ Fin (2 ^ (l + a)) :=
  (packedRegister l a).trans (binaryLabel (l + a)).symm

/-- The full register, split into logical label and data, and discarded workspace. -/
def fullRegister (l n a : ℕ) :
    ((Fin (2 ^ l) × Assignment n) × Assignment a) ≃ Assignment (l + a + n) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr (prefixRegister l a) (Equiv.refl _)).trans
          (packedRegister (l + a) n))))

/-- The prepared vector is the execution of the emitted finite gate word on zero qubits. -/
def circuitState (w : ℕ) (gs : List FiniteGateCode) : QState (Assignment w) :=
  ApplyGate (finiteCodeWordMatrix w gs) (Ket (fun _ => false))

/-- The prepared vector is normalized and agrees with the circuit interpreter. -/
theorem circuitState_run (w : ℕ) (gs : List FiniteGateCode) (h : finiteWordLegal w gs = true) :
    Normalized (circuitState w gs) ∧
      Run 1 (finiteCodeCircuit w gs) (Ket (fun _ => false)) = circuitState w gs := by
  have hg := finite_code_word_determinant_invariant w gs h
  exact ⟨normalized_applyGate hg.1 (normalized_ket _), hg.2.2.2.2 _⟩

/-- Keep one workspace coordinate of the state in logical label and data order. -/
def workspaceSlice {l n a : ℕ} (ψ : QState (Assignment (l + a + n))) (v : Assignment a) :
    QState (Fin (2 ^ l) × Assignment n) :=
  fun js => ψ (fullRegister l n a (js, v))

/-- Partial trace over the actual workspace wires of the preparation circuit. -/
def reducedDensity {l n a : ℕ} (ψ : QState (Assignment (l + a + n))) :
    Matrix (Fin (2 ^ l) × Assignment n) (Fin (2 ^ l) × Assignment n) ℂ :=
  ∑ v : Assignment a, outerProduct (workspaceSlice (l := l) (n := n) ψ v)

/-- The physical Born marginal is the diagonal of the reduced state. -/
theorem basisLaw_reducedDensity {l n a : ℕ} (ψ : QState (Assignment (l + a + n)))
    (js : Fin (2 ^ l) × Assignment n) :
    basisLaw (reducedDensity (l := l) (n := n) (a := a) ψ) js =
      ∑ v : Assignment a, Complex.normSq (ψ (fullRegister l n a (js, v))) := by
  simp [basisLaw, reducedDensity, Matrix.sum_apply, Complex.re_sum, outerProduct_apply,
    Complex.mul_conj, workspaceSlice]

/-- Tracing out workspace preserves positive semidefiniteness and the unit normalization. -/
theorem reducedDensity_density {l n a : ℕ} (ψ : QState (Assignment (l + a + n)))
    (hψ : Normalized ψ) :
    (reducedDensity (l := l) (n := n) (a := a) ψ).PosSemidef ∧
      (reducedDensity (l := l) (n := n) (a := a) ψ).trace = 1 := by
  constructor
  · unfold reducedDensity
    exact Finset.sum_induction _ _ (fun _ _ hx hy => hx.add hy)
      Matrix.PosSemidef.zero (fun i _ => outerProduct_posSemidef _)
  · unfold reducedDensity
    rw [Matrix.trace_sum]
    simp only [trace_outerProduct, ← Complex.ofReal_sum, workspaceSlice]
    rw [← Fintype.sum_prod_type_right'
      (fun js v => ‖ψ (fullRegister l n a (js, v))‖ ^ 2),
      Equiv.sum_comp (fullRegister l n a) (fun x => ‖ψ x‖ ^ 2)]
    exact_mod_cast hψ

/-- Appending a native word multiplies its matrix after the preparation matrix. -/
theorem nativeWord_append (w : ℕ) (gs hs : List FiniteGateCode) :
    finiteCodeWordMatrix w (gs ++ hs) = finiteCodeWordMatrix w hs * finiteCodeWordMatrix w gs := by
  induction gs with
  | nil => simp [finiteCodeWordMatrix]
  | cons g gs ih => rw [List.cons_append, finite_phase_word_cons, ih, finite_phase_word_cons,
      Matrix.mul_assoc]

/-- The decoder leaves each workspace slice separate and acts on it with the logical decoder. -/
theorem workspaceSlice_decode {l n a : ℕ} (ψ : QState (Assignment (l + a + n)))
    (v : Assignment a) :
    workspaceSlice (l := l) (n := n)
      (ApplyGate (finiteCodeWordMatrix _ (squareRootDecoderWord (l + a) n)) ψ) v =
      ApplyGate (decoder (fun _ => 1)) (workspaceSlice (l := l) (n := n) ψ v) := by
  classical
  funext js
  rw [workspaceSlice, (squareRootDecoderWord_matrix (l + a) n).2]
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (fullRegister l n a), Fintype.sum_prod_type]
  rcases js with ⟨j, s⟩
  apply Finset.sum_congr rfl
  intro kt _
  rcases kt with ⟨k, t⟩
  have he (u : Assignment a) :
      (packedRegister (l + a) n).symm (fullRegister l n a ((k, t), u)) =
        (prefixRegister l a (k, u), t) := by simp [fullRegister]
  have hd :
      (packedRegister (l + a) n).symm (fullRegister l n a ((j, s), v)) =
        (prefixRegister l a (j, v), s) := by simp [fullRegister]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he, hd, decoder, Matrix.mul_one, block,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq, workspaceSlice]
  by_cases h : j = k
  · subst k
    simp [ite_mul]
  · simp [h]

/-- Executing the native decoder after the emitted preparation word gives exactly the conjugated
logical density, even when the preparation entangles its output with workspace. -/
theorem reducedDensity_decode {l n a : ℕ} (gs : List FiniteGateCode) :
    reducedDensity (l := l) (n := n) (a := a)
      (circuitState _ (gs ++ squareRootDecoderWord (l + a) n)) =
      conjugate (decoder (fun _ => 1))
        (reducedDensity (l := l) (n := n) (a := a) (circuitState _ gs)) := by
  rw [circuitState, nativeWord_append, applyGate_mul]
  change reducedDensity (ApplyGate _ (circuitState _ gs)) = _
  unfold reducedDensity conjugate
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [workspaceSlice_decode]
  ext i j
  simp only [outerProduct_apply, ApplyGate, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum, map_mul]
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [RCLike.star_def]
    ring


/-- The actual acceptance probability of five independent native executions and classical checks. -/
def nativeSATProbability {l a : ℕ} (F : Formula n (2 ^ l)) (gs : List FiniteGateCode) : ℝ :=
  acceptFive F (basisLaw (reducedDensity (l := l) (n := n) (a := a)
    (circuitState _ (gs ++ squareRootDecoderWord (l + a) n))))

/-- The gate list executed by the decision procedure uses five preparations and five native
decoders. The number of quantum gates is independent of the decoder workspace size. -/
theorem nativeSAT_gateCount (l n a : ℕ) (gs : List FiniteGateCode) :
    5 * GateCount (finiteCodeCircuit (l + a + n) (gs ++ squareRootDecoderWord (l + a) n)) =
      5 * (gs.length + n) := by
  rw [(finiteCodeCircuit_counts _ _).2, List.length_append, squareRootDecoderWord_length]

/-- On the actual fixed gate run, the lift contract implies one-sided bounded error. -/
theorem nativeSAT_correct {l a : ℕ} (F : Formula n (2 ^ l)) (gs : List FiniteGateCode)
    (hg : finiteWordLegal (l + a + n) gs = true)
    (y : Matrix (Fin (2 ^ l) × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y)
    (hrow : 1 / 4 ≤ columnMass
      (rowProjection (factor F (shift n (2 ^ l)) (fun _ => 1)) (inverse F (shift n (2 ^ l))) * y) /
        columnMass y)
    (herr : columnNorm
      (inverse F (shift n (2 ^ l)) * (factor F (shift n (2 ^ l)) (fun _ => 1) * y - rhs n)) ≤
      tolerance n (2 ^ l) * columnNorm (inverse F (shift n (2 ^ l)) * rhs n))
    (hprep : (liftDensity y - reducedDensity (l := l) (n := n) (a := a)
      (circuitState _ gs)).traceNorm / 2 ≤ tolerance n (2 ^ l)) :
    ((∃ s, Satisfies F s) →
      1 / 5 < accept F (basisLaw (reducedDensity (l := l) (n := n) (a := a)
        (circuitState _ (gs ++ squareRootDecoderWord (l + a) n))))) ∧
      ((∃ s, Satisfies F s) → 2 / 3 < nativeSATProbability (a := a) F gs) ∧
      ((¬ ∃ s, Satisfies F s) → nativeSATProbability (a := a) F gs = 0) := by
  let U : Fin (2 ^ l) → Matrix (Assignment n) (Assignment n) ℂ := fun _ => 1
  let ρ := reducedDensity (l := l) (n := n) (a := a) (circuitState _ gs)
  have hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1 := by intro; simp [U]
  obtain ⟨hp, ht⟩ := reducedDensity_density (l := l) (n := n) (a := a) _
    (circuitState_run _ gs hg).1
  have hsuccess (h : ∃ s, Satisfies F s) :=
    verified_sat_density F (Nat.two_pow_pos l) U hU y hy h hrow herr ρ (decoder U)
      hp ht hprep (decoder_unitary U hU).2 (by simp)
  refine ⟨fun h => ?_, fun h => ?_, fun h => verified_unsat_rejects F h _⟩
  · rw [reducedDensity_decode]
    exact (hsuccess h).1
  · rw [nativeSATProbability, reducedDensity_decode]
    exact (hsuccess h).2

/-- The parameters charged by a compiler polynomial in the input lengths of the problem statement. The locality
dimension and right-hand-side sparsity are bounded by eight and one. -/
def solverSize (n m : ℕ) : ℕ :=
  n + m + 8 + localTermBits n m + promiseBits n m +
    (shiftExponent n m + 1) + precisionExponent n m + 1

/-- Padding, explicit bit widths, and the condition and precision exponents preserve polynomial size. -/
theorem padded_solverSize_bound (n m l : ℕ) (hp : 2 ^ l ≤ 2 * m) :
    solverSize n (2 ^ l) ≤ 450 * (n + m + 16) := by
  have h := sat_resource_fields n (2 ^ l)
  unfold solverSize
  omega

/-- Classical verification reads at most three assignment bits per clause. -/
theorem verifier_literal_reads (F : Formula n m) :
    (∑ j, (F j).support.card) ≤ 3 * m := by
  calc
    _ ≤ ∑ _ : Fin m, 3 := Finset.sum_le_sum fun j _ => (F j).arity
    _ = _ := by simp [Nat.mul_comm]

/-- Bits written by the reduction's explicit local tables and promise, and by its native
Hadamard instructions. Each instruction uses one opcode and an address of width at most the
number of physical wires plus one. -/
def reductionOutputBits (n m l a : ℕ) : ℕ :=
  2 ^ l * localTermBits n (2 ^ l) + promiseBits n (2 ^ l) + n * (l + a + n + 2) + m

/-- The classical data and decoder address outputs have a polynomial bound in the same parameters
as the physical decision circuit. -/
theorem reductionOutputBits_bound (n m l a : ℕ) (hl : l ≤ m) (hp : 2 ^ l ≤ 2 * m) :
    reductionOutputBits n m l a ≤
      (2 * m + 1) * (450 * (n + m + 16)) + n * (m + a + n + 2) + m := by
  have h := padded_solverSize_bound n m l hp
  have hfields (q : ℕ) : localTermBits n q ≤ solverSize n q ∧ promiseBits n q ≤ solverSize n q := by
    unfold solverSize
    omega
  have hlocal := (hfields (2 ^ l)).1.trans h
  have hpromise := (hfields (2 ^ l)).2.trans h
  unfold reductionOutputBits
  rw [Nat.add_mul, one_mul]
  have h₁ := Nat.mul_le_mul hp hlocal
  have h₂ := Nat.mul_le_mul_left n (show l + a + n + 2 ≤ m + a + n + 2 by omega)
  omega

end SumQLSSat
