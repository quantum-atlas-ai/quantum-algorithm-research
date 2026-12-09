import QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-! Canonical prefix basis states and their actual physical children.
No output-state law is supplied by the caller. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPrefixBasis

open TaylorTreeAddresses TaylorPrefixNode

theorem initial_pattern (q label : ℕ) : desiredPattern q 0 label = fun _ => false := by
  funext j
  have hn : ¬ (j.val < q ∧ q ≤ j.val) := by omega
  simp only [desiredPattern, Nat.sub_zero, if_neg hn]

/-- Equality of bounded prefix labels is read by the actual high control wires. -/
theorem prefixMatches_patterns (q d label other : ℕ) (hd : d < q)
    (hl : label < 2^d) (ho : other < 2^d) :
    prefixMatches (controls q d hd) (desiredPattern q d label)
      (desiredPattern q d other) = true ↔ other = label := by
  rw [prefixMatches_iff, prefix_match_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < d
    · let i : Fin d := ⟨d-1-k, by omega⟩
      have he : d-1-i.val = k := by dsimp only [i]; omega
      have hh := h i
      rw [desiredPattern_control, he] at hh
      exact hh
    · have hp : 2^d ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (ho.trans_le hp),
        Nat.testBit_eq_false_of_lt (hl.trans_le hp)]
  · intro he i
    rw [desiredPattern_control, he]

/-- Appending one MSB-tree branch bit changes exactly the next physical target.
This equality includes all output spectators and shared work wires. -/
theorem child_pattern (q d label : ℕ) (hd : d < q) (bit : Bool) :
    desiredPattern q (d+1) (Nat.bit bit label) =
      Function.update (desiredPattern q d label) (targetWire q d hd) bit := by
  funext j
  by_cases hj : j = targetWire q d hd
  · subst j
    rw [Function.update_self]
    have hp : (targetWire q d hd).val < q ∧
        q-(d+1) ≤ (targetWire q d hd).val := by dsimp only [targetWire]; omega
    have he : (targetWire q d hd).val - (q-(d+1)) = 0 := by
      dsimp only [targetWire]
      omega
    simp only [desiredPattern, if_pos hp, he, Nat.testBit_bit_zero]
  · rw [Function.update_of_ne hj]
    have hne : j.val ≠ q-1-d := by
      intro he
      apply hj
      apply Fin.ext
      exact he
    by_cases hp : j.val < q ∧ q-d ≤ j.val
    · have hp' : j.val < q ∧ q-(d+1) ≤ j.val := by omega
      have he : j.val-(q-(d+1)) = (j.val-(q-d))+1 := by omega
      simp only [desiredPattern, if_pos hp, if_pos hp', he, Nat.testBit_bit_succ]
    · have hp' : ¬ (j.val < q ∧ q-(d+1) ≤ j.val) := by
        intro h
        apply hp
        constructor
        · exact h.1
        · omega
      simp only [desiredPattern, if_neg hp, if_neg hp']

theorem parent_target_zero (q d label : ℕ) (hd : d < q) :
    desiredPattern q d label (targetWire q d hd) = false :=
  desiredPattern_target q d label hd

theorem prefix_work_clean (q d label : ℕ) :
    ∀ w ∈ works q, desiredPattern q d label w = false := by
  intro w hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
  exact desiredPattern_work q d label j

/-- The existing physical reference prefix word acts on the actual canonical
parent basis; it does not assume a prepared coherent tree as an input law. -/
theorem reference_parent_action (q d label A D : ℕ) (hd : d < q) (hpos : 0 < d)
    (hD : 0 < D) (hAD : A ≤ D) :
    Run 1 (reflectionCompile (referencePrefixSteps (controls q d hd)
      (desiredPattern q d label) (works q) (targetWire q d hd) A D))
      (Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d label)) =
        multiWireState (targetWire q d hd) (desiredPattern q d label)
          (ApplyGate (TaylorControlledNode.idealRotation A D) (Qatlib.Foundations.PureStateMath.Ket false)) := by
  have hmatch : prefixMatches (controls q d hd) (desiredPattern q d label)
      (desiredPattern q d label) = true := by
    apply (prefixMatches_iff _ _ _).mpr
    intro j _
    rfl
  have h := referencePrefixSteps_action (controls q d hd) (desiredPattern q d label)
    (works q) (targetWire q d hd) (address_frame q d hd)
    (controls_nonempty q d hd hpos) A D hD hAD (desiredPattern q d label) (Qatlib.Foundations.PureStateMath.Ket false)
    (prefix_work_clean q d label)
  have hb := multiWireState_ket (targetWire q d hd) (desiredPattern q d label)
  rw [parent_target_zero] at hb
  simpa only [hb, hmatch, Bool.true_eq, if_true] using h

/-- Every single target-basis fiber is the literal updated background. -/
theorem fiber_basis {N : ℕ} (t : Fin N) (x : Reg N) (bit : Bool) :
    multiWireState t x (Qatlib.Foundations.PureStateMath.Ket bit) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t bit) := by
  cases bit <;> simp [multiWireState, Qatlib.Foundations.PureStateMath.Ket]

/-- A later node fixes another prefix even after that prefix has split its
target coherently; only the controls participate in matching. -/
theorem reference_other_fiber (q d label other A D : ℕ) (hd : d < q) (hpos : 0 < d)
    (hl : label < 2^d) (ho : other < 2^d) (hne : other ≠ label)
    (hD : 0 < D) (hAD : A ≤ D) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (reflectionCompile (referencePrefixSteps (controls q d hd)
      (desiredPattern q d label) (works q) (targetWire q d hd) A D))
      (multiWireState (targetWire q d hd) (desiredPattern q d other) φ) =
        multiWireState (targetWire q d hd) (desiredPattern q d other) φ := by
  have hm : prefixMatches (controls q d hd) (desiredPattern q d label)
      (desiredPattern q d other) = false := by
    cases hh : prefixMatches (controls q d hd) (desiredPattern q d label)
        (desiredPattern q d other) with
    | false => rfl
    | true => exact False.elim (hne ((prefixMatches_patterns q d label other hd hl ho).mp hh))
  have h := referencePrefixSteps_action (controls q d hd) (desiredPattern q d label)
    (works q) (targetWire q d hd) (address_frame q d hd)
    (controls_nonempty q d hd hpos) A D hD hAD (desiredPattern q d other) φ
    (prefix_work_clean q d other)
  simpa only [hm, Bool.false_eq_true, if_false, ApplyGate, Matrix.one_mulVec] using h

theorem reference_other_parent (q d label other A D : ℕ) (hd : d < q) (hpos : 0 < d)
    (hl : label < 2^d) (ho : other < 2^d) (hne : other ≠ label)
    (hD : 0 < D) (hAD : A ≤ D) :
    Run 1 (reflectionCompile (referencePrefixSteps (controls q d hd)
      (desiredPattern q d label) (works q) (targetWire q d hd) A D))
      (Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d other)) = Qatlib.Foundations.PureStateMath.Ket (desiredPattern q d other) := by
  have h := reference_other_fiber q d label other A D hd hpos hl ho hne hD hAD (Qatlib.Foundations.PureStateMath.Ket false)
  have hb := multiWireState_ket (targetWire q d hd) (desiredPattern q d other)
  rw [parent_target_zero] at hb
  simpa only [hb] using h

theorem reference_other_child (q d label other A D : ℕ) (hd : d < q) (hpos : 0 < d)
    (hl : label < 2^d) (ho : other < 2^d) (hne : other ≠ label)
    (hD : 0 < D) (hAD : A ≤ D) (bit : Bool) :
    Run 1 (reflectionCompile (referencePrefixSteps (controls q d hd)
      (desiredPattern q d label) (works q) (targetWire q d hd) A D))
      (Qatlib.Foundations.PureStateMath.Ket (desiredPattern q (d+1) (Nat.bit bit other))) =
        Qatlib.Foundations.PureStateMath.Ket (desiredPattern q (d+1) (Nat.bit bit other)) := by
  have h := reference_other_fiber q d label other A D hd hpos hl ho hne hD hAD (Qatlib.Foundations.PureStateMath.Ket bit)
  simpa only [fiber_basis, ← child_pattern] using h

end QuantumAlgorithmResearch.DenseHistory.TaylorPrefixBasis
