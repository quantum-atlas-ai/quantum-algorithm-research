import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelComparator
import Mathlib.Data.Nat.Size
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual growing-graph compiler's label/register layout -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

/-- Matches Python `(n-1).bit_length()`, including the one-site empty label. -/
def labelBits (n : ℕ) : ℕ := (n - 1).size

def compilerWorkCount (q degree : ℕ) : ℕ := max 3 (max (degree - 1) (q - 1))
def compilerQubits (n q degree : ℕ) : ℕ := 2 * n + 4 + compilerWorkCount q degree + q

def compilerFlag (n q degree : ℕ) : Fin (compilerQubits n q degree) :=
  ⟨2 * n + 3, by unfold compilerQubits; omega⟩

def compilerWorkWire (n q degree : ℕ) (i : Fin (compilerWorkCount q degree)) :
    Fin (compilerQubits n q degree) :=
  ⟨2 * n + 4 + i.val, by unfold compilerQubits; omega⟩

def compilerLabelWire (n q degree : ℕ) (i : Fin q) : Fin (compilerQubits n q degree) :=
  ⟨2 * n + 4 + compilerWorkCount q degree + i.val, by unfold compilerQubits; omega⟩

def compilerWork (n q degree : ℕ) : List (Fin (compilerQubits n q degree)) :=
  (List.finRange (compilerWorkCount q degree)).map (compilerWorkWire n q degree)

private theorem compilerLabelWire_injective (n q degree : ℕ) :
    Function.Injective (compilerLabelWire n q degree) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  dsimp [compilerLabelWire] at hval
  omega

private theorem compilerWorkWire_injective (n q degree : ℕ) :
    Function.Injective (compilerWorkWire n q degree) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  dsimp [compilerWorkWire] at hval
  omega

private theorem compiler_layout (n q degree : ℕ) :
    (compilerFlag n q degree :: ((List.finRange q).map (compilerLabelWire n q degree) ++
      compilerWork n q degree)).Nodup := by
  have hl := (List.nodup_finRange q).map (compilerLabelWire_injective n q degree)
  have hw := (List.nodup_finRange (compilerWorkCount q degree)).map
    (compilerWorkWire_injective n q degree)
  have hd : List.Disjoint ((List.finRange q).map (compilerLabelWire n q degree))
      (compilerWork n q degree) := by
    apply List.disjoint_left.mpr
    intro w hlmem hwmem
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hlmem
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hwmem
    have heq := congrArg Fin.val (hi.trans hj.symm)
    dsimp [compilerLabelWire, compilerWorkWire] at heq
    omega
  apply List.nodup_cons.mpr
  refine ⟨?_, hl.append hw hd⟩
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    have heq := congrArg Fin.val hi
    dsimp [compilerLabelWire, compilerFlag] at heq
    omega
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    have heq := congrArg Fin.val hi
    dsimp [compilerWorkWire, compilerFlag] at heq
    omega

private theorem compiler_work_size (n q degree : ℕ) : q - 1 ≤ (compilerWork n q degree).length := by
  simp only [compilerWork, List.length_map, List.length_finRange]
  unfold compilerWorkCount
  omega

/-- Layout evidence shared by the comparator and its actual measured/reset continuation. -/
theorem compiler_label_layout (n q degree : ℕ) :
    (compilerFlag n q degree :: ((List.finRange q).map (compilerLabelWire n q degree) ++
      compilerWork n q degree)).Nodup ∧
    q - 1 ≤ (compilerWork n q degree).length :=
  ⟨compiler_layout n q degree, compiler_work_size n q degree⟩

/-- This exact low-bit-first physical word is emitted for the compiler's threshold. -/
def compilerComparator (n degree : ℕ) : List FiniteGateCode :=
  labelComparator (compilerLabelWire n (labelBits n) degree) (compilerFlag n (labelBits n) degree)
    (compilerWork n (labelBits n) degree) n

/-- Actual compiler positions, not an assumed clean-control or comparison oracle. -/
theorem compiler_label_comparator_endpoint (n degree : ℕ) (hn : 0 < n) :
    let q := labelBits n
    let label := compilerLabelWire n q degree
    let flag := compilerFlag n q degree
    let work := compilerWork n q degree
    finiteWordLegal (compilerQubits n q degree) (compilerComparator n degree) = true ∧
      QueryCount (finiteCodeCircuit (compilerQubits n q degree) (compilerComparator n degree)) = 0 ∧
      GateCount (finiteCodeCircuit (compilerQubits n q degree) (compilerComparator n degree)) =
        labelComparatorCost label n ∧
      ∀ x : Reg (compilerQubits n q degree), (∀ w ∈ work, x w = false) →
        Run 1 (finiteCodeCircuit (compilerQubits n q degree) (compilerComparator n degree)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ decide (labelValue label x < n))) := by
  have hnq : n ≤ 2 ^ labelBits n := by
    have h := Nat.lt_size_self (n - 1)
    change n ≤ 2 ^ (n - 1).size
    omega
  exact label_comparator_endpoint _ (compilerLabelWire_injective n (labelBits n) degree)
    _ _ (compiler_layout n (labelBits n) degree) (compiler_work_size n (labelBits n) degree) n hnq

theorem compilerComparator_gate_bound (n degree : ℕ) :
    GateCount (finiteCodeCircuit (compilerQubits n (labelBits n) degree)
      (compilerComparator n degree)) ≤ 1 + labelBits n * (32 * labelBits n + 1) := by
  rw [(finiteCodeCircuit_counts _ _).2]
  unfold compilerComparator
  rw [labelComparator_length _ _ _ (compiler_work_size n (labelBits n) degree)]
  exact labelComparatorCost_le _ n

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
