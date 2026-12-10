import QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord
import Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.RationalWeightPreparation
import Mathlib.Data.List.Nodup
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw

/-!
Ordered layer interfaces for the actual Taylor tree.
The row identities are complete ordered-list equalities, not permutations or
membership characterizations. They do not assert an equivalent producer cost.
The amplitude identities consume actual Nat subtree masses and the existing
square-root transport theorem; no supplied normalization/preparation law occurs.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorTreeLayers

open Qatlib TaylorPrefixMasses TaylorMassTreeWord TaylorTreeAddresses
open scoped BigOperators

/-- The first r labels of a row, in increasing order with the actual positive
mass filter. Descriptors are formed before their own totalMass is inspected. -/
def depthPrefix (w : List ℕ) (q d r : ℕ) : List PrefixDescriptor :=
  ((List.range r).map (describe w q d)).filter (fun v => decide (0 < v.totalMass))

def depthRow (w : List ℕ) (q d : ℕ) : List PrefixDescriptor :=
  depthPrefix w q d (2 ^ d)

/-- Equivalent explicit finite-label filter; this is a value equality only. -/
theorem depthRow_eq_filter_map (w : List ℕ) (q d : ℕ) :
    depthRow w q d =
      ((List.range (2 ^ d)).filter (fun k => decide (0 < mass w q d k))).map
        (describe w q d) := by
  simp only [depthRow, depthPrefix, List.filter_map, Function.comp_def, describe]

/-- Actual producer = increasing depth rows, preserving every retained label's
position. The positivity filter is the same filter as in the source producer. -/
theorem positiveDescriptors_rows (w : List ℕ) (q : ℕ) :
    positiveDescriptors w q = (List.range q).flatMap (depthRow w q) := by
  unfold positiveDescriptors candidates
  rw [List.filter_flatMap]
  rfl

theorem depthPrefix_zero (w : List ℕ) (q d : ℕ) : depthPrefix w q d 0 = [] := by
  simp [depthPrefix]

/-- One-label advance used by the within-layer invariant, including skipped
zero-mass labels. No arithmetic-domain hypothesis is hidden in the list law. -/
theorem depthPrefix_succ (w : List ℕ) (q d r : ℕ) :
    depthPrefix w q d (r + 1) = depthPrefix w q d r ++
      if 0 < mass w q d r then [describe w q d r] else [] := by
  by_cases hp : 0 < mass w q d r <;>
    simp [depthPrefix, List.range_succ, List.filter_append, describe, hp]

theorem depthRow_zero (w : List ℕ) (q : ℕ) :
    depthRow w q 0 = if 0 < mass w q 0 0 then [describe w q 0 0] else [] := by
  simpa only [depthRow, pow_zero, depthPrefix_zero, List.nil_append, Nat.zero_add] using
    depthPrefix_succ w q 0 0

/-- The zero-depth row is a singleton for positive covered mass. At q=0 this
abstract row is not enumerated, since the actual outer depth range is empty. -/
theorem depthRow_zero_of_total_pos (w : List ℕ) (q : ℕ)
    (hcover : w.length ≤ 2 ^ q) (hM : 0 < w.sum) :
    depthRow w q 0 = [describe w q 0 0] := by
  rw [depthRow_zero, mass_root w q hcover, if_pos hM]

theorem depth_of_mem_prefix (w : List ℕ) (q d r : ℕ) (v : PrefixDescriptor)
    (hv : v ∈ depthPrefix w q d r) : v.depth = d := by
  obtain ⟨k, _, he⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
  exact (congrArg PrefixDescriptor.depth he).symm

theorem depthRow_nodup (w : List ℕ) (q d : ℕ) : (depthRow w q d).Nodup := by
  have hi : Function.Injective (describe w q d) := by
    intro a b h
    exact congrArg PrefixDescriptor.label h
  exact (List.Nodup.map hi List.nodup_range).filter _

theorem depthRows_disjoint (w : List ℕ) (q a b : ℕ) (hab : a ≠ b) :
    List.Disjoint (depthRow w q a) (depthRow w q b) := by
  apply List.disjoint_left.mpr
  intro v hva hvb
  exact hab ((depth_of_mem_prefix w q a (2 ^ a) v hva).symm.trans
    (depth_of_mem_prefix w q b (2 ^ b) v hvb))

/-- In particular the root cannot be emitted twice. This is proved from the
actual ranges and descriptor fields, not accepted as a producer certificate. -/
theorem positiveDescriptors_nodup (w : List ℕ) (q : ℕ) :
    (positiveDescriptors w q).Nodup := by
  rw [positiveDescriptors_rows, List.nodup_flatMap]
  refine ⟨fun d _ => depthRow_nodup w q d, ?_⟩
  have hp : (List.range q).Pairwise (fun a b => a ≠ b) := List.nodup_range
  exact hp.imp (fun hab => depthRows_disjoint w q _ _ hab)

theorem root_not_mem_positive_depth (w : List ℕ) (q d : ℕ) (hd : 0 < d) :
    describe w q 0 0 ∉ depthRow w q d := by
  intro hv
  have he := depth_of_mem_prefix w q d (2 ^ d) _ hv
  change 0 = d at he
  omega

noncomputable def referencePrefix (w : List ℕ) (q d r : ℕ) :
    List (ReflectionGate (physicalWidth q)) :=
  (depthPrefix w q d r).flatMap (referenceNodeSteps q)

noncomputable def referenceRow (w : List ℕ) (q d : ℕ) :
    List (ReflectionGate (physicalWidth q)) := referencePrefix w q d (2 ^ d)

theorem referencePrefix_zero (w : List ℕ) (q d : ℕ) : referencePrefix w q d 0 = [] := by
  simp only [referencePrefix, depthPrefix_zero, List.flatMap_nil]

theorem referencePrefix_succ (w : List ℕ) (q d r : ℕ) :
    referencePrefix w q d (r + 1) = referencePrefix w q d r ++
      if 0 < mass w q d r then referenceNodeSteps q (describe w q d r) else [] := by
  rw [referencePrefix, depthPrefix_succ, List.flatMap_append]
  by_cases hp : 0 < mass w q d r <;>
    simp [hp, referencePrefix]

/-- Full reference list identity, before any state-preparation argument. -/
theorem reference_flatMap_rows (w : List ℕ) (q : ℕ) :
    (positiveDescriptors w q).flatMap (referenceNodeSteps q) =
      (List.range q).flatMap (referenceRow w q) := by
  rw [positiveDescriptors_rows, List.flatMap_assoc]
  rfl

theorem referenceWord_rows (w : List ℕ) :
    TaylorMassTreeWord.referenceWord w =
      (List.range (width w)).flatMap (referenceRow w (width w)) :=
  reference_flatMap_rows w (width w)

def instructionRow (w : List ℕ) (q d b : ℕ) :
    List (TaylorFiniteInstructions.Instruction (physicalWidth q)) :=
  (depthRow w q d).flatMap (fun v => nodeInstructions q v b)

/-- The same ordered decomposition also describes the actual finite tag word. -/
theorem produceInstructions_rows (w : List ℕ) (b : ℕ) :
    TaylorMassTreeWord.produceInstructions w b =
      (List.range (width w)).flatMap (fun d => instructionRow w (width w) d b) := by
  unfold TaylorMassTreeWord.produceInstructions TaylorPrefixMasses.produce
  rw [positiveDescriptors_rows, List.flatMap_assoc]
  rfl

/-- Pair the two children without relying on a product-equivalence convention. -/
theorem sum_range_double {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), f j) =
      ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [add_assoc]

/-- Cast-only reuse of the existing rational square-root transport theorem. -/
private theorem sqrt_nat_transport (D A M : ℕ) (hAD : A ≤ D) (hM : 0 < M) :
    Real.sqrt ((D : ℝ) / (M : ℝ)) * Real.sqrt ((A : ℝ) / (D : ℝ)) =
      Real.sqrt ((A : ℝ) / (M : ℝ)) := by
  have h := Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.weight_sqrt_transport (D : ℚ) (A : ℚ) (M : ℚ)
    (by positivity) (by positivity) (by exact_mod_cast hAD) (by exact_mod_cast hM)
  push_cast at h
  simpa only [mul_comm] using h

/-- Both exact amplitude identities for one actual positive-mass prefix.
The caller supplies only the original total-mass and active-node domain facts;
child balance and both child bounds are derived from the real mass producer. -/
theorem mass_sqrt_split (w : List ℕ) (q d label : ℕ) (hd : d < q)
    (hM : 0 < w.sum) (hD : 0 < mass w q d label) :
    let D := mass w q d label
    let A := mass w q (d + 1) (2 * label)
    let B := mass w q (d + 1) (2 * label + 1)
    Real.sqrt ((D : ℝ) / (w.sum : ℝ)) * Real.sqrt ((A : ℝ) / (D : ℝ)) =
        Real.sqrt ((A : ℝ) / (w.sum : ℝ)) ∧
      Real.sqrt ((D : ℝ) / (w.sum : ℝ)) * Real.sqrt (1 - (A : ℝ) / (D : ℝ)) =
        Real.sqrt ((B : ℝ) / (w.sum : ℝ)) := by
  dsimp only
  have hs := mass_children w q d label hd
  have hA := mass_left_le w q d label hd
  have hB : mass w q (d + 1) (2 * label + 1) ≤ mass w q d label := by omega
  refine ⟨sqrt_nat_transport _ _ _ hA hM, ?_⟩
  have hr : (mass w q d label : ℝ) =
      (mass w q (d + 1) (2 * label) : ℝ) + (mass w q (d + 1) (2 * label + 1) : ℝ) := by
    exact_mod_cast hs
  have hDn : (mass w q d label : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  have hcomp : 1 - (mass w q (d + 1) (2 * label) : ℝ) / (mass w q d label : ℝ) =
      (mass w q (d + 1) (2 * label + 1) : ℝ) / (mass w q d label : ℝ) := by
    field_simp [hDn]
    linarith
  rw [hcomp]
  exact sqrt_nat_transport _ _ _ hB hM

/-- A skipped zero-total prefix contributes neither a parent amplitude nor a
child amplitude. This uses natural nonnegativity, not division at zero. -/
theorem mass_children_zero (w : List ℕ) (q d label : ℕ) (hd : d < q)
    (hz : mass w q d label = 0) :
    mass w q (d + 1) (2 * label) = 0 ∧ mass w q (d + 1) (2 * label + 1) = 0 := by
  have hs := mass_children w q d label hd
  omega

end QuantumAlgorithmResearch.DenseHistory.TaylorTreeLayers
