import QuantumAlgorithmResearch.DenseHistory.TaylorControlledNode
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.CircuitImpl.SqrtApprox
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
Signed-prefix and root rotation circuits from finite rational data.

Signed prefix controls are actual X masks around the already proved clean-AND
node. The mask descriptor is the finite list of false-pattern control wires;
every descriptor emits one known Pauli X. The return mask is the literal
adjoint word, also proved to be the reversed X list. Both actual and reference
words retain the same masks and the same physical workspace extension.

The root is a single computable rational RotationInstruction at precision b+1.
Tree enumeration, canonical addresses, zero-mass filtering, and the global
from-zero layer invariant remain separate obligations.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPrefixNode

open Matrix
open TaylorTreeRotation TaylorControlledNode
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A finite mask descriptor. The pattern is read only at the listed controls. -/
def negativeWires {N : ℕ} (S : List (Fin N)) (pattern : Reg N) : List (Fin N) :=
  S.filter (fun j => !pattern j)

def falseCount {N : ℕ} (S : List (Fin N)) (pattern : Reg N) : ℕ :=
  (negativeWires S pattern).length

noncomputable def maskSteps {N : ℕ} (S : List (Fin N)) (pattern : Reg N) :
    List (ReflectionGate N) := knownFlipSteps (negativeWires S pattern)

def maskedBasis {N : ℕ} (S : List (Fin N)) (pattern x : Reg N) : Reg N :=
  fun j => if j ∈ negativeWires S pattern then !(x j) else x j

def prefixMatches {N : ℕ} (S : List (Fin N)) (pattern x : Reg N) : Bool :=
  S.all (fun j => x j == pattern j)

theorem negativeWires_nodup {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (hS : S.Nodup) : (negativeWires S pattern).Nodup := hS.filter _

theorem maskSteps_legal {N : ℕ} (S : List (Fin N)) (pattern : Reg N) :
    reflectionLegal (maskSteps S pattern) := knownFlipSteps_legal _

theorem maskSteps_length {N : ℕ} (S : List (Fin N)) (pattern : Reg N) :
    (maskSteps S pattern).length = falseCount S pattern := by
  simp only [maskSteps, knownFlipSteps, List.length_map, falseCount]

theorem falseCount_le {N : ℕ} (S : List (Fin N)) (pattern : Reg N) :
    falseCount S pattern ≤ S.length := List.length_filter_le _ _

/-- The actual inverse list is precisely the reversed X list. -/
theorem maskSteps_adjoint_reverse {N : ℕ} (S : List (Fin N)) (pattern : Reg N) :
    reflectionAdjoint (maskSteps S pattern) = (maskSteps S pattern).reverse := by
  have hX : PauliXᴴ = PauliX := permMatrix_conjTranspose Bool.not_not
  simp only [reflectionAdjoint, maskSteps, knownFlipSteps, List.map_reverse,
    List.map_map, Function.comp_def, reflectionGateAdjoint, hX]

theorem maskSteps_ket {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (hS : S.Nodup) (x : Reg N) :
    Run 1 (reflectionCompile (maskSteps S pattern)) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (maskedBasis S pattern x) :=
  knownFlipSteps_action _ (negativeWires_nodup S pattern hS) x

theorem maskedBasis_of_not_mem {N : ℕ} (S : List (Fin N)) (pattern x : Reg N)
    (j : Fin N) (hj : j ∉ S) : maskedBasis S pattern x j = x j := by
  have hn : j ∉ negativeWires S pattern := by
    intro h
    exact hj (List.mem_filter.mp h).1
  simp only [maskedBasis, if_neg hn]

theorem maskedBasis_involutive {N : ℕ} (S : List (Fin N)) (pattern x : Reg N) :
    maskedBasis S pattern (maskedBasis S pattern x) = x := by
  funext j
  by_cases hj : j ∈ negativeWires S pattern <;> simp [maskedBasis, hj]

/-- The masks cannot change the target, even in a coherent target fiber. -/
theorem maskedBasis_update {N : ℕ} (S : List (Fin N)) (pattern x : Reg N)
    (t : Fin N) (ht : t ∉ S) (b : Bool) :
    maskedBasis S pattern (Function.update x t b) =
      Function.update (maskedBasis S pattern x) t b := by
  have htn : t ∉ negativeWires S pattern := by
    intro h
    exact ht (List.mem_filter.mp h).1
  funext j
  by_cases hj : j = t
  · subst j
    simp [maskedBasis, htn]
  · simp [maskedBasis, Function.update_of_ne hj]

theorem maskSteps_fiber {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (hS : S.Nodup) (t : Fin N) (ht : t ∉ S) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (reflectionCompile (maskSteps S pattern)) (multiWireState t x φ) =
      multiWireState t (maskedBasis S pattern x) φ := by
  have hb (b : Bool) :
      ApplyGate (reflectionProgramMatrix (maskSteps S pattern)) (Qatlib.Foundations.PureStateMath.Ket (Function.update x t b)) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update (maskedBasis S pattern x) t b) := by
    rw [← run_reflectionCompile, maskSteps_ket S pattern hS,
      maskedBasis_update S pattern x t ht b]
  rw [run_reflectionCompile]
  simp only [multiWireState, reflectionApplyGate_add, reflectionApplyGate_smul, hb]

/-- Literal reverse execution restores the entire masked background for every
target state. No clean-work assumption is needed for this mask identity. -/
theorem maskSteps_uncompute {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (hS : S.Nodup) (t : Fin N) (ht : t ∉ S) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (reflectionCompile (reflectionAdjoint (maskSteps S pattern)))
      (multiWireState t (maskedBasis S pattern x) φ) = multiWireState t x φ := by
  have hl := maskSteps_legal S pattern
  rw [← maskSteps_fiber S pattern hS t ht x φ,
    run_reflectionCompile, run_reflectionCompile, reflectionAdjoint_matrix _ hl,
    ApplyGate, ApplyGate, Matrix.mulVec_mulVec]
  have hu := reflectionProgramMatrix_unitary _ hl
  rw [show (reflectionProgramMatrix (maskSteps S pattern))ᴴ *
      reflectionProgramMatrix (maskSteps S pattern) = 1 from hu.1, Matrix.one_mulVec]

/-- Positive conjunction after the actual mask is exactly the specified prefix. -/
theorem mask_prefix_matches {N : ℕ} (S : List (Fin N)) (pattern x : Reg N) :
    subsetControlTrue S (maskedBasis S pattern x) = prefixMatches S pattern x := by
  have he (j : Fin N) (hj : j ∈ S) :
      maskedBasis S pattern x j = (x j == pattern j) := by
    cases hp : pattern j <;> cases hx : x j <;>
      simp [maskedBasis, negativeWires, List.mem_filter, hj, hp, hx]
  apply Bool.eq_iff_iff.mpr
  simp only [subsetControlTrue, prefixMatches, List.all_eq_true]
  constructor <;> intro h j hj
  · rw [← he j hj]
    exact h j hj
  · rw [he j hj]
    exact h j hj

theorem prefixMatches_iff {N : ℕ} (S : List (Fin N)) (pattern x : Reg N) :
    prefixMatches S pattern x = true ↔ ∀ j ∈ S, x j = pattern j := by
  simp [prefixMatches]

theorem maskedBasis_work_clean {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (h : subsetRotationFrameCorrected S t ws) (pattern x : Reg N)
    (hc : ∀ w ∈ ws, x w = false) :
    ∀ w ∈ ws, maskedBasis S pattern x w = false := by
  intro w hw
  have hn : w ∉ S := by
    intro hs
    exact h.2.2.2.2.2 w hs w hw rfl
  rw [maskedBasis_of_not_mem S pattern x w hn]
  exact hc w hw

/-- Signed-prefix physical word. Every X and every inverse X is present. -/
noncomputable def prefixSteps {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (A D b : ℕ) : List (ReflectionGate N) :=
  maskSteps S pattern ++ subsetSteps S ws t A D b ++
    reflectionAdjoint (maskSteps S pattern)

noncomputable def referencePrefixSteps {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (A D : ℕ) : List (ReflectionGate N) :=
  maskSteps S pattern ++ referenceSubsetSteps S ws t A D ++
    reflectionAdjoint (maskSteps S pattern)

theorem prefixSteps_legal_cost {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D b : ℕ) :
    reflectionLegal (prefixSteps S pattern ws t A D b) ∧
    (prefixSteps S pattern ws t A D b).length =
      2 * falseCount S pattern + 30 * (S.length - 1) + 4 := by
  have hm := maskSteps_legal S pattern
  have hs := subsetSteps_legal_cost S ws t h hn A D b
  constructor
  · simp only [prefixSteps, reflectionLegal_append]
    exact ⟨⟨hm, hs.1⟩, reflectionAdjoint_legal _ hm⟩
  · simp only [prefixSteps, List.length_append, reflectionAdjoint_length,
      maskSteps_length, hs.2]
    omega

theorem prefixSteps_unitary {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D b : ℕ) :
    reflectionProgramMatrix (prefixSteps S pattern ws t A D b) ∈
      Matrix.unitaryGroup (Reg N) ℂ :=
  reflectionProgramMatrix_unitary _ (prefixSteps_legal_cost S pattern ws t h hn A D b).1

theorem referencePrefixSteps_legal {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D : ℕ) :
    reflectionLegal (referencePrefixSteps S pattern ws t A D) := by
  have hm := maskSteps_legal S pattern
  have ha := (subsetAndLadderCorrected_transport S ws t h).1
  have hs : reflectionLegal (referenceSubsetSteps S ws t A D) := by
    simp only [referenceSubsetSteps, reflectionLegal_append]
    exact ⟨⟨ha, multiKnownPairSteps_legal _ _
      (subsetFlagWireCorrected_ne S ws t h hn) _⟩, reflectionAdjoint_legal _ ha⟩
  simp only [referencePrefixSteps, reflectionLegal_append]
  exact ⟨⟨hm, hs⟩, reflectionAdjoint_legal _ hm⟩

theorem referencePrefixSteps_unitary {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D : ℕ) :
    reflectionProgramMatrix (referencePrefixSteps S pattern ws t A D) ∈
      Matrix.unitaryGroup (Reg N) ℂ :=
  reflectionProgramMatrix_unitary _ (referencePrefixSteps_legal S pattern ws t h hn A D)

/-- Exact active/nonactive behavior for an arbitrary coherent target fiber,
with the original clean-work premise preserved, not strengthened. -/
theorem prefixSteps_action {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D b : ℕ) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool)
    (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (reflectionCompile (prefixSteps S pattern ws t A D b)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if prefixMatches S pattern x then nodeRotation A D b else 1) φ) := by
  have ht : t ∉ S := by intro hs; exact h.2.2.2.1 t hs rfl
  have hc' := maskedBasis_work_clean S ws t h pattern x hc
  simp only [prefixSteps, reflectionCompile_append, run_append]
  rw [maskSteps_fiber S pattern h.1 t ht,
    subsetSteps_action S ws t h hn A D b (maskedBasis S pattern x) φ hc',
    mask_prefix_matches,
    maskSteps_uncompute S pattern h.1 t ht x]

theorem prefixSteps_ket {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D b : ℕ) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (reflectionCompile (prefixSteps S pattern ws t A D b)) (Qatlib.Foundations.PureStateMath.Ket x) =
      multiWireState t x
        (ApplyGate (if prefixMatches S pattern x then nodeRotation A D b else 1) (Qatlib.Foundations.PureStateMath.Ket (x t))) := by
  simpa only [multiWireState_ket] using
    prefixSteps_action S pattern ws t h hn A D b x (Qatlib.Foundations.PureStateMath.Ket (x t)) hc

/-- The physical reference node has its required ideal clean-fiber action. -/
theorem referenceSubsetSteps_action {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (h : subsetRotationFrameCorrected S t ws) (hn : S ≠ [])
    (A D : ℕ) (hD : 0 < D) (hAD : A ≤ D) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool)
    (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (reflectionCompile (referenceSubsetSteps S ws t A D)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if subsetControlTrue S x then idealRotation A D else 1) φ) := by
  have hp := (knownQubitEuler_explicit_angles_cover_unitaries _ (idealRotation_unitary A D hD hAD)).1
  simp only [referenceSubsetSteps, referenceControlledSteps, reflectionCompile_append, run_append]
  rw [subsetAndLadderCorrected_fiber S ws t h x φ,
    multiKnownPairSteps_action _ _ (subsetFlagWireCorrected_ne S ws t h hn), hp,
    subsetLadderBasisCorrected_flag S ws t h hn x hc,
    subsetAndLadderCorrected_uncompute S ws t h x]

theorem referencePrefixSteps_action {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D : ℕ) (hD : 0 < D) (hAD : A ≤ D)
    (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (reflectionCompile (referencePrefixSteps S pattern ws t A D)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if prefixMatches S pattern x then idealRotation A D else 1) φ) := by
  have ht : t ∉ S := by intro hs; exact h.2.2.2.1 t hs rfl
  have hc' := maskedBasis_work_clean S ws t h pattern x hc
  simp only [referencePrefixSteps, reflectionCompile_append, run_append]
  rw [maskSteps_fiber S pattern h.1 t ht,
    referenceSubsetSteps_action S ws t h hn A D hD hAD (maskedBasis S pattern x) φ hc',
    mask_prefix_matches,
    maskSteps_uncompute S pattern h.1 t ht x]

/-- Full-register comparison, including dirty work. Clean-fiber semantics is
not used: both sides conjugate the already proved node difference by one mask. -/
theorem prefixSteps_error {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (h : subsetRotationFrameCorrected S t ws)
    (hn : S ≠ []) (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖reflectionProgramMatrix (prefixSteps S pattern ws t A D b) -
      reflectionProgramMatrix (referencePrefixSteps S pattern ws t A D)‖ ≤ 4 / (2 : ℝ) ^ b := by
  let M := reflectionProgramMatrix (maskSteps S pattern)
  have hm := maskSteps_legal S pattern
  have hM : ‖M‖ ≤ 1 := l2_norm_unitary_le_one (reflectionProgramMatrix_unitary _ hm)
  have hMa : ‖Mᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hM
  have he := subsetSteps_error S ws t h hn A D b hD hAD
  simp only [prefixSteps, referencePrefixSteps, reflectionProgramMatrix_append,
    reflectionAdjoint_matrix _ hm]
  change ‖Mᴴ * (_ * M) - Mᴴ * (_ * M)‖ ≤ _
  rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_assoc]
  exact (l2_norm_sandwich_le _ _ _ hMa hM).trans he

/-- A single finite rational instruction for the uncontrolled tree root. -/
def rootInstructions {N : ℕ} (t : Fin N) (A D b : ℕ) : List (RotationInstruction N) :=
  [.rotate t (packet A D (b + 1)).data]

noncomputable def rootSteps {N : ℕ} (t : Fin N) (A D b : ℕ) : List (ReflectionGate N) :=
  (rootInstructions t A D b).map interpretInstruction

noncomputable def referenceRootSteps {N : ℕ} (t : Fin N) (A D : ℕ) : List (ReflectionGate N) :=
  [.inl (t, idealRotation A D)]

theorem rootSteps_legal_length {N : ℕ} (t : Fin N) (A D b : ℕ) :
    reflectionLegal (rootSteps t A D b) ∧ (rootSteps t A D b).length = 1 ∧
      (rootInstructions t A D b).length = 1 := by
  refine ⟨?_, rfl, rfl⟩
  intro g hg
  have hg' : g = .inl (t, realRotation (packet A D (b + 1)).data) := by
    simpa only [rootSteps, rootInstructions, List.map_cons, List.map_nil,
      interpretInstruction, List.mem_singleton] using hg
  subst g
  exact packet_unitary A D (b + 1)

theorem rootSteps_action {N : ℕ} (t : Fin N) (A D b : ℕ) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (reflectionCompile (rootSteps t A D b)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (realRotation (packet A D (b + 1)).data) φ) := by
  simpa only [rootSteps, rootInstructions, List.map_cons, List.map_nil,
    interpretInstruction, reflectionCompile, run_gate, run_nil, reflectionGateMatrix] using
      multiWireState_single t x (realRotation (packet A D (b + 1)).data) φ

theorem referenceRootSteps_action {N : ℕ} (t : Fin N) (A D : ℕ) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (reflectionCompile (referenceRootSteps t A D)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (idealRotation A D) φ) := by
  simpa only [referenceRootSteps, reflectionCompile, List.map_cons, List.map_nil,
    run_gate, run_nil, reflectionGateMatrix] using multiWireState_single t x (idealRotation A D) φ

theorem referenceRootSteps_unitary {N : ℕ} (t : Fin N) (A D : ℕ)
    (hD : 0 < D) (hAD : A ≤ D) :
    reflectionProgramMatrix (referenceRootSteps t A D) ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  simpa only [referenceRootSteps, reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul]
    using wireGate_unitary N t _ (idealRotation_unitary A D hD hAD)

/-- A one-wire embedding does not amplify error relative to a unitary reference,
including a register with only the target and arbitrary other spectators. -/
theorem wire_distance {N : ℕ} (t : Fin N) (U V : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ‖wireGate N t V - wireGate N t U‖ ≤ ‖V - U‖ := by
  have hd := Qatlib.Concepts.CircuitImpl.SqrtApprox.elementary_controlled_distance
    0 (fun _ => t) t (by intro i hi; omega) (Uᴴ * V) (wireGate N t (Uᴴ * V))
    (by intro x φ; simpa [noWorkPrefixAnd] using multiWireState_single t x (Uᴴ * V) φ)
  have hl : wireGate N t U * (wireGate N t (Uᴴ * V) - 1) =
      wireGate N t V - wireGate N t U := by
    rw [Matrix.mul_sub, wireGate_mul, ← Matrix.mul_assoc,
      show U * Uᴴ = 1 from hU.2, Matrix.one_mul, Matrix.mul_one]
  have hr : Uᴴ * (V - U) = Uᴴ * V - 1 := by
    rw [Matrix.mul_sub, show Uᴴ * U = 1 from hU.1]
  calc
    _ = ‖wireGate N t U * (wireGate N t (Uᴴ * V) - 1)‖ := by rw [hl]
    _ ≤ ‖wireGate N t (Uᴴ * V) - 1‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (wireGate_unitary N t U hU)))
    _ ≤ ‖Uᴴ * V - 1‖ := hd
    _ = ‖Uᴴ * (V - U)‖ := by rw [hr]
    _ ≤ ‖V - U‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Matrix.l2_opNorm_conjTranspose]; exact l2_norm_unitary_le_one hU))

theorem rootSteps_error {N : ℕ} (t : Fin N) (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖reflectionProgramMatrix (rootSteps t A D b) -
      reflectionProgramMatrix (referenceRootSteps t A D)‖ ≤ 4 / (2 : ℝ) ^ b := by
  simp only [rootSteps, rootInstructions, List.map_cons, List.map_nil, interpretInstruction,
    referenceRootSteps, reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul]
  calc
    _ ≤ ‖realRotation (packet A D (b + 1)).data - idealRotation A D‖ :=
      wire_distance t _ _ (idealRotation_unitary A D hD hAD)
    _ ≤ 4 / (2 : ℝ) ^ (b + 1) := packet_rotation_error A D (b + 1) hD hAD
    _ ≤ 4 / (2 : ℝ) ^ b := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      rw [pow_succ]
      apply (div_le_div_iff₀ (mul_pos hp (by norm_num)) hp).mpr
      nlinarith

/-- The root guarantee concerns the interpretation of this actual one-entry
finite list, with no clean ancillary workspace needed. -/
theorem rootInstructions_correct {N : ℕ} (t : Fin N) (A D b : ℕ)
    (hD : 0 < D) (hAD : A ≤ D) :
    (rootInstructions t A D b).length = 1 ∧
    reflectionProgramMatrix (rootSteps t A D b) ∈ Matrix.unitaryGroup (Reg N) ℂ ∧
    ‖reflectionProgramMatrix (rootSteps t A D b) -
      reflectionProgramMatrix (referenceRootSteps t A D)‖ ≤ 4 / (2 : ℝ) ^ b :=
  ⟨rfl, reflectionProgramMatrix_unitary _ (rootSteps_legal_length t A D b).1,
    rootSteps_error t A D b hD hAD⟩

end QuantumAlgorithmResearch.DenseHistory.TaylorPrefixNode
