import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFair
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Numeric coordinates of the actual clean label fiber

`labelFill` is a proof-side coordinate embedding, not a preparation gate.
Its amplitudes are supplied by the actual per-wire Hadamard theorem.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

/-- Replace the physical little-endian label, keeping every outside wire. -/
noncomputable def labelFill {q N : ℕ} (label : Fin q → Fin N) (x : Reg N)
    (j : Fin (2 ^ q)) : Reg N :=
  Function.extend label (fun i => j.val.testBit i.val) x

theorem labelFill_on {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) (j : Fin (2 ^ q)) (i : Fin q) :
    labelFill label x j (label i) = j.val.testBit i.val :=
  hinj.extend_apply _ _ i

theorem labelFill_off {q N : ℕ} (label : Fin q → Fin N) (x : Reg N)
    (j : Fin (2 ^ q)) (w : Fin N) (hw : w ∉ (List.finRange q).map label) :
    labelFill label x j w = x w := by
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  exact hw (List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩)

theorem labelFill_value {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) (j : Fin (2 ^ q)) :
    labelValue label (labelFill label x j) = j.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < q
  · exact ((labelValue_coordinates label (labelFill label x j)).2 ⟨i, hi⟩).symm.trans
      (labelFill_on label hinj x j ⟨i, hi⟩)
  · have hq : q ≤ i := Nat.le_of_not_gt hi
    rw [Nat.testBit_lt_two_pow ((labelValue_coordinates label _).1.trans_le
      (Nat.pow_le_pow_right (by decide) hq)),
      Nat.testBit_lt_two_pow (j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hq))]

theorem labelFill_injective {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) : Function.Injective (labelFill label x) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg (labelValue label) hij
  simpa only [labelFill_value label hinj] using h

/-- Every state in the unchanged outside-wire fiber has its actual numeric label. -/
theorem labelFill_reconstruct {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x y : Reg N)
    (hf : ∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w) :
    labelFill label x ⟨labelValue label y, (labelValue_coordinates label y).1⟩ = y := by
  funext w
  by_cases hw : w ∈ (List.finRange q).map label
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact (labelFill_on label hinj x _ i).trans ((labelValue_coordinates label y).2 i).symm
  · exact (labelFill_off label x _ w hw).trans (hf w hw).symm

theorem labelFill_zero {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) (hx : ∀ i, x (label i) = false) :
    labelFill label x ⟨0, by positivity⟩ = x := by
  funext w
  by_cases hw : w ∈ (List.finRange q).map label
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [labelFill_on label hinj, hx, Nat.zero_testBit]
  · exact labelFill_off label x _ w hw

theorem labelFill_cleared {q N : ℕ} (label : Fin q → Fin N)
    (x : Reg N) (hx : ∀ i, x (label i) = false) (j : Fin (2 ^ q)) :
    labelCleared ((List.finRange q).map label) (labelFill label x j) = x := by
  funext w
  by_cases hw : w ∈ (List.finRange q).map label
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    simp only [labelCleared, if_pos (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)]
    exact (hx i).symm
  · simp only [labelCleared, if_neg hw]
    exact labelFill_off label x j w hw

def labelNumberHistory (q : ℕ) (j : Fin (2 ^ q)) : List (ℕ × ℕ) :=
  (List.finRange q).map (fun i => (2, if j.val.testBit i.val then 1 else 0))

theorem labelFill_history {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) (j : Fin (2 ^ q)) :
    labelBitHistory ((List.finRange q).map label) (labelFill label x j) =
      labelNumberHistory q j := by
  simp only [labelBitHistory, labelNumberHistory, List.map_map, Function.comp_def,
    labelReadWire, labelFill_on label hinj]
  apply List.map_congr_left
  intro i _
  cases j.val.testBit i.val <;> rfl

theorem labelNumberHistory_injective (q : ℕ) : Function.Injective (labelNumberHistory q) := by
  intro j k hjk
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < q
  · have hb := List.map_inj_left.mp hjk ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
    have hval := congrArg Prod.snd hb
    change (if j.val.testBit i then (1 : ℕ) else 0) =
      (if k.val.testBit i then 1 else 0) at hval
    cases hj : j.val.testBit i <;> cases hk : k.val.testBit i <;> simp_all
  · have hq := Nat.le_of_not_gt hi
    rw [Nat.testBit_lt_two_pow (j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hq)),
      Nat.testBit_lt_two_pow (k.isLt.trans_le (Nat.pow_le_pow_right (by decide) hq))]

/-- This is the complete actual H output vector, including its phase and spectators. -/
theorem labelFairWord_vector {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) (hx : ∀ i, x (label i) = false) :
    Run 1 (finiteCodeCircuit N (labelFairWord label)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ q • ∑ j : Fin (2 ^ q), Qatlib.Foundations.PureStateMath.Ket (labelFill label x j) := by
  funext y
  rw [labelFairWord_amplitude label hinj x hx y]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  by_cases hf : ∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w
  · rw [if_pos hf]
    let j : Fin (2 ^ q) := ⟨labelValue label y, (labelValue_coordinates label y).1⟩
    have hj : labelFill label x j = y := labelFill_reconstruct label hinj x y hf
    rw [Finset.sum_eq_single j]
    · simp [hj, Qatlib.Foundations.PureStateMath.Ket]
    · intro i _ hij
      have hi : labelFill label x i ≠ y := fun h => hij (labelFill_injective label hinj x (h.trans hj.symm))
      simp [Qatlib.Foundations.PureStateMath.Ket, Ne.symm hi]
    · simp
  · rw [if_neg hf]
    have hz : ∀ j : Fin (2 ^ q), Qatlib.Foundations.PureStateMath.Ket (labelFill label x j) y = 0 := by
      intro j
      have hj : y ≠ labelFill label x j := by
        intro h
        apply hf
        intro w hw
        rw [h, labelFill_off label x j w hw]
      simp [Qatlib.Foundations.PureStateMath.Ket, hj]
    simp [hz]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
