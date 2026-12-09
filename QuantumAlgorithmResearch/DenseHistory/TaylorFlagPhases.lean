import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Exact finite flag phases and actual length-predicate phase sandwiches.

Frozen T is diag(1, exp(i*pi/4)). Two T tags give +i, two T-adjoint
tags give -i, and four T tags give -1 on the true flag. These are
phase-accurate statements on the whole basis register, not SU(2) Rz
identifications or projective replacements.

The active/equality consumers use the actual finite Boolean flag words and
their literal adjoints. Their input length bits are arbitrary; node work
and the output flag start clean and are restored exactly. No predicate
correctness law is supplied by the caller. This is not an oracle SELECT
implementation or a classical graph-generation cost theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases

open Matrix TaylorFiniteInstructions TaylorLengthFlags TaylorConstantCompare
open scoped Classical

/-- The zero-time convention may choose false; both choices have unit modulus. -/
noncomputable def zeta (negativeTau : Bool) : ℂ :=
  if negativeTau then Complex.I else -Complex.I

def tauInstructions {N : ℕ} (flag : Fin N) (negativeTau : Bool) : List (Instruction N) :=
  if negativeTau then [.t flag, .t flag] else [.tadj flag, .tadj flag]

def paddingInstructions {N : ℕ} (flag : Fin N) : List (Instruction N) :=
  [.t flag, .t flag, .t flag, .t flag]

/-- Cache the supplied finite compute word and emit its actual literal inverse. -/
def sandwich {N : ℕ} (compute phase : List (Instruction N)) : List (Instruction N) :=
  let cached := compute
  cached ++ phase ++ wordAdjoint cached

def outputFlag (q nodes : ℕ) : Fin (q + nodes + 1) := ⟨q + nodes, by omega⟩

def activeTauInstructions (q K j : ℕ) (negativeTau : Bool) :
    List (Instruction (q + (activeProgram q K j).nodes + 1)) :=
  let compute := activeInstructions q K j
  sandwich compute (tauInstructions (outputFlag q (activeProgram q K j).nodes) negativeTau)

def equalityPaddingInstructions (q c : ℕ) :
    List (Instruction (q + (eqProgram q c).nodes + 1)) :=
  let compute := equalityInstructions q c
  sandwich compute (paddingInstructions (outputFlag q (eqProgram q c).nodes))

theorem zeta_norm (negativeTau : Bool) : ‖zeta negativeTau‖ = 1 := by
  cases negativeTau <;> simp [zeta]

theorem tauInstructions_length {N : ℕ} (flag : Fin N) (negativeTau : Bool) :
    (tauInstructions flag negativeTau).length = 2 := by
  cases negativeTau <;> rfl

theorem paddingInstructions_length {N : ℕ} (flag : Fin N) :
    (paddingInstructions flag).length = 4 := rfl

theorem tauInstructions_legal {N : ℕ} (flag : Fin N) (negativeTau : Bool) :
    reflectionLegal ((tauInstructions flag negativeTau).map interpret) := by
  cases negativeTau with
  | false =>
    intro g hg
    have he : g = .inl (flag, tGateAdj) := by
      simpa [tauInstructions, interpret] using hg
    subst g
    exact tGateAdj_mem_unitary
  | true =>
    intro g hg
    have he : g = .inl (flag, tGate) := by
      simpa [tauInstructions, interpret] using hg
    subst g
    exact tGate_mem_unitary

private theorem padding_as_tau {N : ℕ} (flag : Fin N) :
    paddingInstructions flag = tauInstructions flag true ++ tauInstructions flag true := rfl

theorem paddingInstructions_legal {N : ℕ} (flag : Fin N) :
    reflectionLegal ((paddingInstructions flag).map interpret) := by
  rw [padding_as_tau, List.map_append, reflectionLegal_append]
  exact ⟨tauInstructions_legal flag true, tauInstructions_legal flag true⟩

theorem tau_resources {N : ℕ} (flag : Fin N) (negativeTau : Bool) :
    reflectionLegal ((tauInstructions flag negativeTau).map interpret) ∧
      (tauInstructions flag negativeTau).length = 2 ∧
      QueryCount (reflectionCompile ((tauInstructions flag negativeTau).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((tauInstructions flag negativeTau).map interpret)) = 2 := by
  refine ⟨tauInstructions_legal flag negativeTau, tauInstructions_length flag negativeTau,
    queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, List.length_map, tauInstructions_length]

theorem padding_resources {N : ℕ} (flag : Fin N) :
    reflectionLegal ((paddingInstructions flag).map interpret) ∧
      (paddingInstructions flag).length = 4 ∧
      QueryCount (reflectionCompile ((paddingInstructions flag).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((paddingInstructions flag).map interpret)) = 4 := by
  refine ⟨paddingInstructions_legal flag, paddingInstructions_length flag,
    queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, List.length_map, paddingInstructions_length]

private theorem wire_diagonal_basis (N : ℕ) (flag : Fin N) (d : Bool → ℂ) (x : Reg N) :
    ApplyGate (wireGate N flag (Matrix.diagonal d)) (Qatlib.Foundations.PureStateMath.Ket x) = d (x flag) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [applyGate_wireGate_ket]
  have hup : Function.update x flag (x flag) = x := Function.update_eq_self flag x
  cases hx : x flag <;> simp only [Matrix.diagonal_apply, if_true, if_false,
    Bool.false_eq_true, Bool.true_eq_false, zero_smul, add_zero, zero_add]
  all_goals rw [hx] at hup; rw [hup]

private theorem positive_exp_square :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [← Complex.exp_add,
    show (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) +
        (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast
      ring,
    Complex.exp_pi_div_two_mul_I]

private theorem negative_exp_square :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [← Complex.exp_add,
    show (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) +
        (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) / 2 * Complex.I) by
      push_cast
      ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- All other data, work and spectator wires remain exactly the same basis state. -/
theorem tau_basis {N : ℕ} (flag : Fin N) (negativeTau : Bool) (x : Reg N) :
    Run 1 (reflectionCompile ((tauInstructions flag negativeTau).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x flag then zeta negativeTau else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  cases negativeTau with
  | false =>
    change ApplyGate (wireGate N flag (Rz (-(Real.pi / 4))))
        (ApplyGate (wireGate N flag (Rz (-(Real.pi / 4)))) (Qatlib.Foundations.PureStateMath.Ket x)) =
      (if x flag then -Complex.I else 1) • Qatlib.Foundations.PureStateMath.Ket x
    simp only [Rz]
    rw [wire_diagonal_basis, reflectionApplyGate_smul, wire_diagonal_basis, smul_smul]
    cases hx : x flag
    · simp
    · simp only [if_true]
      rw [negative_exp_square]
  | true =>
    change ApplyGate (wireGate N flag (Rz (Real.pi / 4)))
        (ApplyGate (wireGate N flag (Rz (Real.pi / 4))) (Qatlib.Foundations.PureStateMath.Ket x)) =
      (if x flag then Complex.I else 1) • Qatlib.Foundations.PureStateMath.Ket x
    simp only [Rz]
    rw [wire_diagonal_basis, reflectionApplyGate_smul, wire_diagonal_basis, smul_smul]
    cases hx : x flag
    · simp
    · simp only [if_true]
      rw [positive_exp_square]

theorem padding_basis {N : ℕ} (flag : Fin N) (x : Reg N) :
    Run 1 (reflectionCompile ((paddingInstructions flag).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x flag then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [padding_as_tau, List.map_append, reflectionCompile_append, run_append,
    tau_basis, run_reflectionCompile_smul, tau_basis, smul_smul]
  cases hx : x flag <;> simp [zeta, Complex.I_mul_I]

private theorem sandwich_length {N : ℕ} (compute phase : List (Instruction N)) :
    (sandwich compute phase).length = 2 * compute.length + phase.length := by
  simp only [sandwich, List.length_append, wordAdjoint_length]
  omega

private theorem sandwich_legal {N : ℕ} (compute phase : List (Instruction N))
    (hc : reflectionLegal (compute.map interpret)) (hp : reflectionLegal (phase.map interpret)) :
    reflectionLegal ((sandwich compute phase).map interpret) := by
  simp only [sandwich, List.map_append, interpret_wordAdjoint, reflectionLegal_append]
  exact ⟨⟨hc, hp⟩, reflectionAdjoint_legal _ hc⟩

private theorem uncompute_basis {N : ℕ} (compute : List (Instruction N))
    (hc : reflectionLegal (compute.map interpret)) (x y : Reg N)
    (hxy : Run 1 (reflectionCompile (compute.map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y) :
    Run 1 (reflectionCompile ((wordAdjoint compute).map interpret)) (Qatlib.Foundations.PureStateMath.Ket y) = Qatlib.Foundations.PureStateMath.Ket x := by
  rw [interpret_wordAdjoint, ← hxy, run_reflectionCompile, run_reflectionCompile,
    reflectionAdjoint_matrix _ hc, ← applyGate_mul]
  have hu := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary _ hc)
  simp only [Matrix.star_eq_conjTranspose] at hu
  rw [hu, applyGate_one]

private theorem sandwich_basis {N : ℕ} (compute phase : List (Instruction N))
    (hc : reflectionLegal (compute.map interpret)) (x y : Reg N) (a : ℂ)
    (hxy : Run 1 (reflectionCompile (compute.map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y)
    (hphase : Run 1 (reflectionCompile (phase.map interpret)) (Qatlib.Foundations.PureStateMath.Ket y) = a • Qatlib.Foundations.PureStateMath.Ket y) :
    Run 1 (reflectionCompile ((sandwich compute phase).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) = a • Qatlib.Foundations.PureStateMath.Ket x := by
  simp only [sandwich, List.map_append, reflectionCompile_append, run_append]
  rw [hxy, hphase, run_reflectionCompile_smul, uncompute_basis compute hc x y hxy]

theorem booleanDAGInput_flag (q nodes : ℕ) (x : Reg q) (y : Reg 1) :
    booleanDAGInput q nodes 1 x y (outputFlag q nodes) = y 0 := by
  simp [booleanDAGInput, outputFlag, show ¬q + nodes < q by omega]

theorem active_tau_resources (q K j : ℕ) (negativeTau : Bool) :
    reflectionLegal ((activeTauInstructions q K j negativeTau).map interpret) ∧
      (activeTauInstructions q K j negativeTau).length ≤ 1200 * q + 604 ∧
      QueryCount (reflectionCompile ((activeTauInstructions q K j negativeTau).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((activeTauInstructions q K j negativeTau).map interpret)) =
        (activeTauInstructions q K j negativeTau).length := by
  have hc := active_resources q K j
  refine ⟨?_, ?_, queryCount_reflectionCompile _, ?_⟩
  · exact sandwich_legal _ _ hc.1 (tauInstructions_legal _ negativeTau)
  · change (sandwich (activeInstructions q K j)
      (tauInstructions (outputFlag q (activeProgram q K j).nodes) negativeTau)).length ≤ _
    rw [sandwich_length, tauInstructions_length]
    have hlen := hc.2.1
    omega
  · rw [gateCount_reflectionCompile, List.length_map]

theorem equality_padding_resources (q c : ℕ) :
    reflectionLegal ((equalityPaddingInstructions q c).map interpret) ∧
      (equalityPaddingInstructions q c).length ≤ 1200 * q + 606 ∧
      QueryCount (reflectionCompile ((equalityPaddingInstructions q c).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((equalityPaddingInstructions q c).map interpret)) =
        (equalityPaddingInstructions q c).length := by
  have hc := equality_resources q c
  refine ⟨?_, ?_, queryCount_reflectionCompile _, ?_⟩
  · exact sandwich_legal _ _ hc.1 (paddingInstructions_legal _)
  · change (sandwich (equalityInstructions q c)
      (paddingInstructions (outputFlag q (eqProgram q c).nodes))).length ≤ _
    rw [sandwich_length, paddingInstructions_length]
    have hlen := hc.2.1
    omega
  · rw [gateCount_reflectionCompile, List.length_map]

/-- The actual active comparison is computed, phased and exactly uncomputed. -/
theorem active_tau_basis (q K j : ℕ) (negativeTau : Bool) (x : Reg q) :
    Run 1 (reflectionCompile ((activeTauInstructions q K j negativeTau).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false))) =
      (if decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K)
        then zeta negativeTau else 1) •
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false)) := by
  let p : Bool := decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K)
  let start := booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false)
  let filled := booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => p)
  have hxy : Run 1 (reflectionCompile ((activeInstructions q K j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket start) = Qatlib.Foundations.PureStateMath.Ket filled := by
    simpa only [start, filled, p, Bool.false_xor] using active_basis q K j x (fun _ => false)
  have hp : Run 1 (reflectionCompile
      ((tauInstructions (outputFlag q (activeProgram q K j).nodes) negativeTau).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket filled) = (if p then zeta negativeTau else 1) • Qatlib.Foundations.PureStateMath.Ket filled := by
    simpa only [filled, booleanDAGInput_flag] using
      tau_basis (outputFlag q (activeProgram q K j).nodes) negativeTau filled
  exact sandwich_basis _ _ (active_resources q K j).1 start filled _ hxy hp

/-- Equality handles every raw length label; clean flag and node work are restored. -/
theorem equality_padding_basis (q c : ℕ) (x : Reg q) :
    Run 1 (reflectionCompile ((equalityPaddingInstructions q c).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q c).nodes 1 x (fun _ => false))) =
      (if decide (booleanWordLSBValue q x = c) then (-1 : ℂ) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q c).nodes 1 x (fun _ => false)) := by
  let p : Bool := decide (booleanWordLSBValue q x = c)
  let start := booleanDAGInput q (eqProgram q c).nodes 1 x (fun _ => false)
  let filled := booleanDAGInput q (eqProgram q c).nodes 1 x (fun _ => p)
  have hxy : Run 1 (reflectionCompile ((equalityInstructions q c).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket start) = Qatlib.Foundations.PureStateMath.Ket filled := by
    simpa only [start, filled, p, Bool.false_xor] using equality_basis q c x (fun _ => false)
  have hp : Run 1 (reflectionCompile
      ((paddingInstructions (outputFlag q (eqProgram q c).nodes)).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket filled) = (if p then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket filled := by
    simpa only [filled, booleanDAGInput_flag] using
      padding_basis (outputFlag q (eqProgram q c).nodes) filled
  exact sandwich_basis _ _ (equality_resources q c).1 start filled _ hxy hp

/-- The actual finite rational time input determines its sign without an oracle. -/
def negativeTime (τ : ℚ) : Bool := decide (τ < 0)

theorem zeta_time (τ : ℚ) :
    zeta (negativeTime τ) = if τ < 0 then Complex.I else -Complex.I := by
  by_cases ht : τ < 0 <;> simp [zeta, negativeTime, ht]

theorem zero_time : negativeTime 0 = false ∧ zeta (negativeTime 0) = -Complex.I := by
  norm_num [negativeTime, zeta]

/-- Rename the actual phase sandwich into the same fixed capacity as its flag. -/
def fixedActiveTauInstructions (q K j : ℕ) (negativeTau : Bool) :
    List (Instruction (q+(20*q+10)+1)) :=
  TaylorInstructionEmbedding.renameWord (activeEmbedding q K j)
    (activeTauInstructions q K j negativeTau)

theorem fixed_active_tau_length (q K j : ℕ) (negativeTau : Bool) :
    (fixedActiveTauInstructions q K j negativeTau).length ≤ 1200*q+604 := by
  rw [fixedActiveTauInstructions, TaylorInstructionEmbedding.renameWord_length]
  exact (active_tau_resources q K j negativeTau).2.1

/-- Arbitrary spare-capacity contents are retained by the renamed phase word. -/
theorem fixed_active_tau_basis (q K j : ℕ) (negativeTau : Bool)
    (s : Reg (q+(20*q+10)+1)) (x : Reg q) :
    Run 1 (reflectionCompile ((fixedActiveTauInstructions q K j negativeTau).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
        (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false)))) =
      (if decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K)
        then zeta negativeTau else 1) •
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
        (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false))) := by
  let a := if decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K)
    then zeta negativeTau else 1
  let v := Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false))
  have h := TaylorInstructionEmbedding.context_program (activeEmbedding q K j) s
    (activeTauInstructions q K j negativeTau) (active_tau_resources q K j negativeTau).1 v
  rw [show Run 1 (reflectionCompile ((activeTauInstructions q K j negativeTau).map interpret)) v =
    a • v from active_tau_basis q K j negativeTau x] at h
  have hs : wireContextEmbed (activeEmbedding q K j) s (a • v) =
      a • wireContextEmbed (activeEmbedding q K j) s v := by
    simp [wireContextEmbed, Finset.smul_sum, smul_smul]
  rw [hs] at h
  simpa [a, fixedActiveTauInstructions, v, wire_context_ket] using h

end QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases
