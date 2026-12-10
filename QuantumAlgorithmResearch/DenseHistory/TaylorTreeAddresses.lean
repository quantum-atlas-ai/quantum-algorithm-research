import Qatlib.Concepts.RiskEstimation.PolyRotation.PolyControlledRotationCorrected
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
Actual binary-tree wire addresses with a derived physical frame.

Physical wires 0,...,q-1 are the q output bits in LSB order. At depth d<q,
the target is q-1-d and control i<d is q-1-i, so the prefix is visited MSB
first. Shared AND work occupies q,...,q+(q-2)-1; natural subtraction gives
no work wires for q=0,1,2. Every constructor below is finite and computable.

The desired prefix on control i is label.testBit(d-1-i). An unrestricted
natural label contributes its low d bits; the later tree enumerator must
derive label<2^d from membership to obtain a unique prefix label.

No mass tree, preparation correctness, or supplied frame oracle appears here.
The q=0 boundary has an empty program and no inhabitant of its target type.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses


def physicalWidth (q : ℕ) : ℕ := q + (q - 2)

def outputWire (q : ℕ) (j : Fin q) : Fin (physicalWidth q) :=
  ⟨j.val, by have hj := j.isLt; dsimp only [physicalWidth]; omega⟩

def targetWire (q d : ℕ) (hd : d < q) : Fin (physicalWidth q) :=
  ⟨q - 1 - d, by dsimp only [physicalWidth]; omega⟩

def controlWire (q d : ℕ) (hd : d < q) (i : Fin d) : Fin (physicalWidth q) :=
  ⟨q - 1 - i.val, by have hi := i.isLt; dsimp only [physicalWidth]; omega⟩

def controls (q d : ℕ) (hd : d < q) : List (Fin (physicalWidth q)) :=
  List.ofFn (controlWire q d hd)

def workWire (q : ℕ) (j : Fin (q - 2)) : Fin (physicalWidth q) :=
  ⟨q + j.val, by have hj := j.isLt; dsimp only [physicalWidth]; omega⟩

def works (q : ℕ) : List (Fin (physicalWidth q)) := List.ofFn (workWire q)

theorem controls_length (q d : ℕ) (hd : d < q) : (controls q d hd).length = d := by
  simp only [controls, List.length_ofFn]

theorem works_length (q : ℕ) : (works q).length = q - 2 := by
  simp only [works, List.length_ofFn]

theorem targetWire_lt_outputWidth (q d : ℕ) (hd : d < q) : (targetWire q d hd).val < q := by
  dsimp only [targetWire]
  omega

theorem controlWire_lt_outputWidth (q d : ℕ) (hd : d < q) (i : Fin d) :
    (controlWire q d hd i).val < q := by
  have hi := i.isLt
  dsimp only [controlWire]
  omega

theorem workWire_ge_outputWidth (q : ℕ) (j : Fin (q - 2)) : q ≤ (workWire q j).val := by
  dsimp only [workWire]
  omega

theorem targetWire_lt_controlWire (q d : ℕ) (hd : d < q) (i : Fin d) :
    (targetWire q d hd).val < (controlWire q d hd i).val := by
  have hi := i.isLt
  dsimp only [targetWire, controlWire]
  omega

theorem controlWire_injective (q d : ℕ) (hd : d < q) :
    Function.Injective (controlWire q d hd) := by
  intro i j hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have he := congrArg (fun w : Fin (physicalWidth q) => w.val) hij
  change q - 1 - i.val = q - 1 - j.val at he
  omega

theorem workWire_injective (q : ℕ) : Function.Injective (workWire q) := by
  intro i j hij
  apply Fin.ext
  have he := congrArg (fun w : Fin (physicalWidth q) => w.val) hij
  change q + i.val = q + j.val at he
  omega

theorem controls_nodup (q d : ℕ) (hd : d < q) : (controls q d hd).Nodup :=
  List.nodup_ofFn.mpr (controlWire_injective q d hd)

theorem works_nodup (q : ℕ) : (works q).Nodup :=
  List.nodup_ofFn.mpr (workWire_injective q)

theorem controls_nonempty (q d : ℕ) (hd : d < q) (hpos : 0 < d) : controls q d hd ≠ [] := by
  intro h
  have he := congrArg List.length h
  rw [controls_length] at he
  simp only [List.length_nil] at he
  omega

/-- Exactly the high d output-wire positions; the target lies immediately below. -/
theorem mem_controls_iff (q d : ℕ) (hd : d < q) (j : Fin (physicalWidth q)) :
    j ∈ controls q d hd ↔ q - d ≤ j.val ∧ j.val < q := by
  constructor
  · intro hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    have hi := i.isLt
    dsimp only [controlWire]
    omega
  · rintro ⟨hlo, hhi⟩
    let i : Fin d := ⟨q - 1 - j.val, by omega⟩
    apply List.mem_ofFn.mpr
    refine ⟨i, ?_⟩
    apply Fin.ext
    dsimp only [controlWire, i]
    omega

/-- The frame is derived from concrete addresses for every valid depth. The
nonempty-prefix consumer adds only d>0; no geometric facts are supplied. -/
theorem address_frame (q d : ℕ) (hd : d < q) :
    subsetRotationFrameCorrected (controls q d hd) (targetWire q d hd) (works q) := by
  refine ⟨controls_nodup q d hd, works_nodup q, ?_, ?_, ?_, ?_⟩
  · rw [controls_length, works_length]
    omega
  · intro w hw heq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    have hlt := targetWire_lt_controlWire q d hd i
    rw [heq] at hlt
    exact (Nat.lt_irrefl _) hlt
  · intro w hw heq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    have hlo := workWire_ge_outputWidth q j
    have hhi := targetWire_lt_outputWidth q d hd
    have he := congrArg (fun w : Fin (physicalWidth q) => w.val) heq
    omega
  · intro c hc w hw heq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    have hlo := workWire_ge_outputWidth q j
    have hhi := controlWire_lt_outputWidth q d hd i
    have he := congrArg (fun w : Fin (physicalWidth q) => w.val) heq
    omega

/-- Direct input consumer for a retained nonroot node. -/
theorem positive_node_layout (q d : ℕ) (hd : d < q) (hpos : 0 < d) :
    subsetRotationFrameCorrected (controls q d hd) (targetWire q d hd) (works q) ∧
    controls q d hd ≠ [] ∧ (controls q d hd).length = d ∧ (works q).length = q - 2 :=
  ⟨address_frame q d hd, controls_nonempty q d hd hpos,
    controls_length q d hd, works_length q⟩

/-- Physical LSB wire k gets the corresponding low-d bit of the prefix label.
Only high output wires q-d,...,q-1 are prescribed; other positions are false. -/
def desiredPattern (q d label : ℕ) : Reg (physicalWidth q) := fun j =>
  if j.val < q ∧ q - d ≤ j.val then label.testBit (j.val - (q - d)) else false

/-- Literal MSB-prefix / LSB-physical-wire correspondence. -/
theorem desiredPattern_control (q d label : ℕ) (hd : d < q) (i : Fin d) :
    desiredPattern q d label (controlWire q d hd i) = label.testBit (d - 1 - i.val) := by
  have hi := i.isLt
  change (if q - 1 - i.val < q ∧ q - d ≤ q - 1 - i.val
    then label.testBit ((q - 1 - i.val) - (q - d)) else false) = _
  rw [if_pos (by omega)]
  congr 1
  omega

theorem desiredPattern_target (q d label : ℕ) (hd : d < q) :
    desiredPattern q d label (targetWire q d hd) = false := by
  change (if q - 1 - d < q ∧ q - d ≤ q - 1 - d then _ else false) = false
  rw [if_neg (by omega)]

theorem desiredPattern_work (q d label : ℕ) (j : Fin (q - 2)) :
    desiredPattern q d label (workWire q j) = false := by
  change (if q + j.val < q ∧ q - d ≤ q + j.val then _ else false) = false
  rw [if_neg (by omega)]

theorem desiredPattern_outside (q d label : ℕ) (hd : d < q)
    (j : Fin (physicalWidth q)) (hj : j ∉ controls q d hd) :
    desiredPattern q d label j = false := by
  have hn : ¬ (j.val < q ∧ q - d ≤ j.val) := by
    rintro ⟨hhi, hlo⟩
    exact hj ((mem_controls_iff q d hd j).mpr ⟨hlo, hhi⟩)
  simp only [desiredPattern, if_neg hn]

/-- Prefix matching can be consumed directly by the signed-mask semantics. -/
theorem prefix_match_iff (q d label : ℕ) (hd : d < q) (x : Reg (physicalWidth q)) :
    (∀ w ∈ controls q d hd, x w = desiredPattern q d label w) ↔
      ∀ i : Fin d, x (controlWire q d hd i) = label.testBit (d - 1 - i.val) := by
  constructor
  · intro h i
    have hi := h (controlWire q d hd i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [desiredPattern_control] using hi
  · intro h w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    rw [desiredPattern_control]
    exact h i

/-- Reading the high d physical bits is exactly reading the low d bits after
right-shifting an LSB-encoded integer by q-d. No wire permutation is performed. -/
theorem shifted_prefix_bit (q d value : ℕ) (hd : d < q) (i : Fin d) :
    value.testBit (controlWire q d hd i).val =
      (value >>> (q - d)).testBit (d - 1 - i.val) := by
  rw [Nat.testBit_shiftRight]
  congr 1
  have hi := i.isLt
  dsimp only [controlWire]
  omega

theorem physicalWidth_zero : physicalWidth 0 = 0 := rfl

theorem zero_has_no_target : ¬ Nonempty (Fin (physicalWidth 0)) := by
  rintro ⟨t⟩
  have ht := t.isLt
  norm_num [physicalWidth] at ht

theorem zero_has_no_depth (d : ℕ) : ¬ d < 0 := Nat.not_lt_zero d

/-- The zero-output boundary needs no fabricated target wire. -/
def zeroOutputProgram : List (ReflectionGate (physicalWidth 0)) := []

theorem zeroOutputProgram_length : zeroOutputProgram.length = 0 := rfl

theorem works_empty_of_small (q : ℕ) (hq : q ≤ 2) : works q = [] := by
  have h : q - 2 = 0 := by omega
  apply List.length_eq_zero_iff.mp
  rw [works_length, h]

end QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses
