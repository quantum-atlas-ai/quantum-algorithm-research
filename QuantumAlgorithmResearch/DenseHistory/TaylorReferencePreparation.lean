import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixBasis
import QuantumAlgorithmResearch.DenseHistory.TaylorTreeLayers
import Mathlib.Algebra.BigOperators.Fin
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
Exact preparation by the actual referenceWord.
The within-row invariant distinguishes split and unsplit prefixes, and the
outer invariant starts at the literal all-zero physical basis state. No
prepared-state, normalization, ordering, or mass law is supplied as a premise.
Only the reference word has these exact amplitudes. Actual-word error and
clean-support preservation are deliberately outside this module's endpoint.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorReferencePreparation

open Matrix
open TaylorTreeRotation TaylorControlledNode TaylorPrefixNode TaylorPrefixBasis
open TaylorPrefixMasses TaylorMassTreeWord TaylorTreeAddresses TaylorTreeLayers
open scoped BigOperators

noncomputable def amp (w : List ℕ) (q d k : ℕ) : ℂ :=
  (Real.sqrt ((mass w q d k : ℝ) / (w.sum : ℝ)) : ℂ)

noncomputable def parentPiece (w : List ℕ) (q d k : ℕ) : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q)) :=
  amp w q d k • Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d k)

noncomputable def childPiece (w : List ℕ) (q d k : ℕ) : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q)) :=
  parentPiece w q (d + 1) (2 * k) + parentPiece w q (d + 1) (2 * k + 1)

noncomputable def layerState (w : List ℕ) (q d : ℕ) : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q)) :=
  ∑ k ∈ Finset.range (2 ^ d), parentPiece w q d k

noncomputable def partialState (w : List ℕ) (q d r : ℕ) : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q)) :=
  ∑ k ∈ Finset.range (2 ^ d), if k < r then childPiece w q d k else parentPiece w q d k

private theorem run_sum {N : ℕ} {J : Type*} (gs : List (ReflectionGate N))
    (s : Finset J) (ψ : J → Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    Run 1 (reflectionCompile gs) (∑ j ∈ s, ψ j) =
      ∑ j ∈ s, Run 1 (reflectionCompile gs) (ψ j) := by
  simp only [run_reflectionCompile, ApplyGate, Matrix.mulVec_sum]

private theorem run_add {N : ℕ} (gs : List (ReflectionGate N)) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    Run 1 (reflectionCompile gs) (ψ + φ) =
      Run 1 (reflectionCompile gs) ψ + Run 1 (reflectionCompile gs) φ := by
  simp only [run_reflectionCompile, reflectionApplyGate_add]

private theorem ideal_first_column (A D : ℕ) :
    ApplyGate (idealRotation A D) (Qatlib.Foundations.PureStateMath.Ket false) = fun bit =>
      if bit then (Real.sqrt (1 - (A : ℝ) / (D : ℝ)) : ℂ)
      else (Real.sqrt ((A : ℝ) / (D : ℝ)) : ℂ) := by
  funext bit
  cases bit <;> simp [idealRotation, planeRotation, ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

private theorem amp_split (w : List ℕ) (q d k : ℕ) (hd : d < q)
    (hM : 0 < w.sum) (hD : 0 < mass w q d k) :
    amp w q d k * (Real.sqrt ((mass w q (d + 1) (2 * k) : ℝ) / (mass w q d k : ℝ)) : ℂ) =
        amp w q (d + 1) (2 * k) ∧
      amp w q d k * (Real.sqrt (1 - (mass w q (d + 1) (2 * k) : ℝ) /
        (mass w q d k : ℝ)) : ℂ) = amp w q (d + 1) (2 * k + 1) := by
  have hs := mass_sqrt_split w q d k hd hM hD
  dsimp only at hs
  constructor
  · simpa only [amp, Complex.ofReal_mul] using congrArg (fun x : ℝ => (x : ℂ)) hs.1
  · simpa only [amp, Complex.ofReal_mul] using congrArg (fun x : ℝ => (x : ℂ)) hs.2

/-- The emitter's actual depth-zero dispatch is handled by the one-wire root
action; positive depths use the proved masked physical prefix action. -/
private theorem referenceNode_parent_basis (w : List ℕ) (q d k : ℕ) (hd : d < q)
    (hD : 0 < mass w q d k) :
    Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d k)))
      (Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d k)) =
        multiWireState (targetWire q d hd) (desiredPattern q d k)
          (ApplyGate (idealRotation (mass w q (d + 1) (2 * k)) (mass w q d k)) (Qatlib.Foundations.PureStateMath.Ket false)) := by
  have hAD := mass_left_le w q d k hd
  simp only [referenceNodeSteps, describe, dif_pos hd]
  by_cases hz : d = 0
  · rw [if_pos hz]
    have h := referenceRootSteps_action (targetWire q d hd)
      (mass w q (d + 1) (2 * k)) (mass w q d k) (desiredPattern q d k) (Qatlib.Foundations.PureStateMath.Ket false)
    have hb := multiWireState_ket (targetWire q d hd) (desiredPattern q d k)
    rw [parent_target_zero] at hb
    simpa only [hb] using h
  · rw [if_neg hz]
    exact reference_parent_action q d k _ _ hd (by omega) hD hAD

/-- Scalar transport and actual child-wire identities give the true split. -/
theorem referenceNode_parentPiece (w : List ℕ) (q d k : ℕ) (hd : d < q)
    (hM : 0 < w.sum) (hD : 0 < mass w q d k) :
    Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d k)))
      (parentPiece w q d k) = childPiece w q d k := by
  have hs := amp_split w q d k hd hM hD
  rw [parentPiece, run_reflectionCompile_smul, referenceNode_parent_basis w q d k hd hD,
    ideal_first_column]
  simp only [multiWireState, Bool.false_eq_true, if_false, if_true, smul_add, smul_smul]
  rw [← child_pattern q d k hd false, ← child_pattern q d k hd true]
  simp only [Nat.bit_false_apply, Nat.bit_true_apply]
  rw [hs.1, hs.2]
  rfl

private theorem depth_pos_of_distinct (d label other : ℕ)
    (hl : label < 2 ^ d) (ho : other < 2 ^ d) (hne : other ≠ label) : 0 < d := by
  by_contra h
  have hz : d = 0 := by omega
  rw [hz, pow_zero] at hl ho
  omega

theorem referenceNode_other_parentPiece (w : List ℕ) (q d label other : ℕ) (hd : d < q)
    (hl : label < 2 ^ d) (ho : other < 2 ^ d) (hne : other ≠ label)
    (hD : 0 < mass w q d label) :
    Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d label)))
      (parentPiece w q d other) = parentPiece w q d other := by
  have hpos := depth_pos_of_distinct d label other hl ho hne
  have hz : d ≠ 0 := Nat.ne_of_gt hpos
  have hb : Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d label)))
      (Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d other)) = Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d other) := by
    simpa only [referenceNodeSteps, describe, dif_pos hd, if_neg hz] using
      reference_other_parent q d label other (mass w q (d + 1) (2 * label))
        (mass w q d label) hd hpos hl ho hne hD (mass_left_le w q d label hd)
  simp only [parentPiece, run_reflectionCompile_smul, hb]

theorem referenceNode_other_childPiece (w : List ℕ) (q d label other : ℕ) (hd : d < q)
    (hl : label < 2 ^ d) (ho : other < 2 ^ d) (hne : other ≠ label)
    (hD : 0 < mass w q d label) :
    Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d label)))
      (childPiece w q d other) = childPiece w q d other := by
  have hpos := depth_pos_of_distinct d label other hl ho hne
  have hz : d ≠ 0 := Nat.ne_of_gt hpos
  have hb (bit : Bool) :
      Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d label)))
        (Qatlib.Foundations.PureStateMath.Ket (desiredPattern q (d + 1) (Nat.bit bit other))) =
          Qatlib.Foundations.PureStateMath.Ket (desiredPattern q (d + 1) (Nat.bit bit other)) := by
    simpa only [referenceNodeSteps, describe, dif_pos hd, if_neg hz] using
      reference_other_child q d label other (mass w q (d + 1) (2 * label))
        (mass w q d label) hd hpos hl ho hne hD (mass_left_le w q d label hd) bit
  have hfalse := hb false
  have htrue := hb true
  simp only [Nat.bit_false_apply] at hfalse
  simp only [Nat.bit_true_apply] at htrue
  simp only [childPiece, parentPiece, run_add, run_reflectionCompile_smul, hfalse, htrue]

theorem zero_pieces (w : List ℕ) (q d k : ℕ) (hd : d < q) (hz : mass w q d k = 0) :
    parentPiece w q d k = 0 ∧ childPiece w q d k = 0 := by
  have hs := mass_children_zero w q d k hd hz
  simp [parentPiece, childPiece, amp, hz, hs.1, hs.2]

theorem partialState_zero (w : List ℕ) (q d : ℕ) :
    partialState w q d 0 = layerState w q d := by
  simp only [partialState, Nat.not_lt_zero, if_false, layerState]

theorem partialState_full (w : List ℕ) (q d : ℕ) :
    partialState w q d (2 ^ d) = layerState w q (d + 1) := by
  calc
    _ = ∑ k ∈ Finset.range (2 ^ d), childPiece w q d k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact if_pos (Finset.mem_range.mp hk)
    _ = layerState w q (d + 1) := by
      unfold layerState
      rw [pow_succ, Nat.mul_comm (2 ^ d) 2, sum_range_double]
      rfl

/-- One retained node changes precisely its own unsplit term. Already split
terms use the other-child theorem, including their nonzero target-bit branch. -/
theorem node_partial_step (w : List ℕ) (q d r : ℕ) (hd : d < q)
    (hr : r < 2 ^ d) (hM : 0 < w.sum) (hD : 0 < mass w q d r) :
    Run 1 (reflectionCompile (referenceNodeSteps q (describe w q d r)))
      (partialState w q d r) = partialState w q d (r + 1) := by
  simp only [partialState, run_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkbound : k < 2 ^ d := Finset.mem_range.mp hk
  by_cases hkr : k < r
  · rw [if_pos hkr, if_pos (by omega : k < r + 1)]
    exact referenceNode_other_childPiece w q d r k hd hr hkbound (by omega) hD
  · by_cases he : k = r
    · subst k
      rw [if_neg (Nat.lt_irrefl r), if_pos (Nat.lt_succ_self r)]
      exact referenceNode_parentPiece w q d r hd hM hD
    · rw [if_neg hkr, if_neg (by omega : ¬ k < r + 1)]
      exact referenceNode_other_parentPiece w q d r k hd hr hkbound he hD

/-- A zero-mass label is processed by doing nothing, since all three actual
mass-derived coefficients of this prefix and its children vanish. -/
theorem zero_partial_step (w : List ℕ) (q d r : ℕ) (hd : d < q)
    (hz : mass w q d r = 0) : partialState w q d r = partialState w q d (r + 1) := by
  have hs := zero_pieces w q d r hd hz
  unfold partialState
  apply Finset.sum_congr rfl
  intro k _
  by_cases hkr : k < r
  · rw [if_pos hkr, if_pos (by omega : k < r + 1)]
  · by_cases he : k = r
    · subst k
      rw [if_neg (Nat.lt_irrefl r), if_pos (Nat.lt_succ_self r), hs.1, hs.2]
    · rw [if_neg hkr, if_neg (by omega : ¬ k < r + 1)]

/-- Full within-row induction on the number of visited labels, including the
labels absent from the actual positive-mass filter. -/
theorem referencePrefix_partial (w : List ℕ) (q d : ℕ) (hd : d < q)
    (hM : 0 < w.sum) (r : ℕ) (hr : r ≤ 2 ^ d) :
    Run 1 (reflectionCompile (referencePrefix w q d r)) (layerState w q d) =
      partialState w q d r := by
  revert hr
  induction r with
  | zero =>
    intro _
    simpa only [referencePrefix_zero, reflectionCompile, List.map_nil, run_nil] using
      (partialState_zero w q d).symm
  | succ r ih =>
    intro hr
    have hprev : r ≤ 2 ^ d := by omega
    have hlt : r < 2 ^ d := by omega
    rw [referencePrefix_succ, reflectionCompile_append, run_append, ih hprev]
    by_cases hD : 0 < mass w q d r
    · rw [if_pos hD]
      exact node_partial_step w q d r hd hlt hM hD
    · rw [if_neg hD]
      have hz : mass w q d r = 0 := by omega
      simpa only [reflectionCompile, List.map_nil, run_nil] using
        zero_partial_step w q d r hd hz

theorem referenceRow_prepares (w : List ℕ) (q d : ℕ) (hd : d < q) (hM : 0 < w.sum) :
    Run 1 (reflectionCompile (referenceRow w q d)) (layerState w q d) =
      layerState w q (d + 1) := by
  change Run 1 (reflectionCompile (referencePrefix w q d (2 ^ d))) (layerState w q d) = _
  rw [referencePrefix_partial w q d hd hM (2 ^ d) le_rfl, partialState_full]

theorem layerState_initial (w : List ℕ) (q : ℕ) (hcover : w.length ≤ 2 ^ q)
    (hM : 0 < w.sum) : layerState w q 0 = Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin (physicalWidth q) => false) := by
  have hm : (w.sum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  have ha : amp w q 0 0 = 1 := by
    rw [amp, mass_root w q hcover, div_self hm, Real.sqrt_one, Complex.ofReal_one]
  simp only [layerState, pow_zero, Finset.sum_range_one, parentPiece, ha,
    initial_pattern, one_smul]

/-- A proof prefix of the same chronological row list. At depth q its full
list is literally the existing emitted referenceWord by referenceWord_rows. -/
noncomputable def beforeDepth (w : List ℕ) (q d : ℕ) :
    List (ReflectionGate (physicalWidth q)) := (List.range d).flatMap (referenceRow w q)

theorem beforeDepth_succ (w : List ℕ) (q d : ℕ) :
    beforeDepth w q (d + 1) = beforeDepth w q d ++ referenceRow w q d := by
  simp [beforeDepth, List.range_succ, List.flatMap_append]

theorem beforeDepth_prepares (w : List ℕ) (q : ℕ) (hcover : w.length ≤ 2 ^ q)
    (hM : 0 < w.sum) (d : ℕ) (hd : d ≤ q) :
    Run 1 (reflectionCompile (beforeDepth w q d))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin (physicalWidth q) => false)) = layerState w q d := by
  revert hd
  induction d with
  | zero =>
    intro _
    change Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin (physicalWidth q) => false) = layerState w q 0
    exact (layerState_initial w q hcover hM).symm
  | succ d ih =>
    intro hd
    rw [beforeDepth_succ, reflectionCompile_append, run_append, ih (by omega)]
    exact referenceRow_prepares w q d (by omega) hM

theorem layerState_leaves (w : List ℕ) (q : ℕ) :
    layerState w q q =
      ∑ j : Fin (2 ^ q),
        (Real.sqrt ((w.getD j.val 0 : ℝ) / (w.sum : ℝ)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (desiredPattern q q j.val) := by
  simp only [layerState, parentPiece, amp, mass_leaf]
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => (Real.sqrt ((w.getD j 0 : ℝ) / (w.sum : ℝ)) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (desiredPattern q q j)) (2 ^ q)).symm

/-- The complete endpoint: the actual reference word, from the actual all-zero
physical basis state, prepares the normalized padded finite-weight target.
The q=0 case follows from the empty outer list and the proved initial state;
no Fin 0 target is constructed. Total mass zero is excluded, not normalized. -/
theorem referenceWord_prepares (w : List ℕ) (hM : 0 < w.sum) :
    Run 1 (reflectionCompile (TaylorMassTreeWord.referenceWord w))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin (physicalWidth (width w)) => false)) =
      ∑ j : Fin (2 ^ (width w)),
        (Real.sqrt ((w.getD j.val 0 : ℝ) / (w.sum : ℝ)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (desiredPattern (width w) (width w) j.val) := by
  rw [referenceWord_rows]
  change Run 1 (reflectionCompile (beforeDepth w (width w) (width w)))
    (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin (physicalWidth (width w)) => false)) = _
  rw [beforeDepth_prepares w (width w) (width_covers w) hM (width w) le_rfl,
    layerState_leaves]

end QuantumAlgorithmResearch.DenseHistory.TaylorReferencePreparation
