module

public import QuantumAlgorithmResearch.QlsParallelDepth.ControlHadamard
public import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!

Exact coherent control of the entire fixed gate alphabet, with one
reusable clean wire for controlling the phase gates.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ControlWord

open FixedGates

/-- Compute the conjunction of the enable bit and the phase wire,
apply the phase to the temporary wire, then uncompute. -/
def phase {n : ℕ} (c t a : Fin n) (rev : Bool) : List (Gate n) :=
  toffoli c t a ++ [if rev then .tInv a else .t a] ++ toffoli c t a

/-- Every controlled instruction uses the same fixed alphabet.
The phase scratch is never touched by the other cases. -/
def gate {n : ℕ} (c a : Fin n) : Gate n → List (Gate n)
  | .h t => ControlHadamard.word c t
  | .x t => [.cx c t]
  | .t t => phase c t a false
  | .tInv t => phase c t a true
  | .cx i t => toffoli c i t

/-- Exact emitted length for each controlled instruction. -/
def gateCost {n : ℕ} : Gate n → ℕ
  | .h _ | .cx _ _ => 15
  | .x _ => 1
  | .t _ | .tInv _ => 31

theorem gate_length {n : ℕ} (c a : Fin n) (g : Gate n) :
    (gate c a g).length = gateCost g := by
  cases g <;> rfl

/-- Emit actual gate words and keep their application order. -/
def compile {n : ℕ} (c a : Fin n) (word : List (Gate n)) : List (Gate n) :=
  word.flatMap (gate c a)

theorem compile_length {n : ℕ} (c a : Fin n) (word : List (Gate n)) :
    (compile c a word).length = (word.map gateCost).sum := by
  simp [compile, List.length_flatMap, gate_length]

theorem compile_bound {n : ℕ} (c a : Fin n) (word : List (Gate n)) :
    (compile c a word).length ≤ 31 * word.length := by
  rw [compile_length]
  induction word with
  | nil => simp
  | cons g gs ih =>
    have h : gateCost g ≤ 31 := by cases g <;> norm_num [gateCost]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem run_toffoli {n : ℕ} (c t a : Fin n) (hct : c ≠ t) (hca : c ≠ a)
    (hta : t ≠ a) (x : Reg n) :
    run (toffoli c t a) (Ket x) = Ket (Function.update x a (x a ^^ (x c && x t))) := by
  unfold run
  rw [toffoli_denote]
  exact (local_toffoli_fifteen_exact n c t a hct hca hta).2.2 x

private theorem phase_single {n : ℕ} (t : Fin n) (rev : Bool) (x : Reg n) :
    run [if rev then .tInv t else .t t] (Ket x) =
      (if rev then tGateAdj (x t) (x t) else tGate (x t) (x t)) • Ket x := by
  have upd (b : Bool) (hb : x t = b) : Function.update x t b = x := by
    rw [← hb, Function.update_eq_self]
  cases rev <;>
    change ApplyGate (wireGate n t _) (Ket x) = _ <;>
    rw [applyGate_wireGate_ket] <;>
    cases ht : x t <;>
    simp [tGate, tGateAdj, Rz, upd _ ht]

/-- Exact control of T and T† without an arbitrary controlled phase
opcode. The physical scratch ends in zero on every supported input. -/
theorem phase_correct {n : ℕ} (c t a : Fin n) (hct : c ≠ t) (hca : c ≠ a)
    (hta : t ≠ a) (rev : Bool) (x : Reg n) (hz : x a = false) :
    run (phase c t a rev) (Ket x) =
      if x c then run [if rev then .tInv t else .t t] (Ket x) else Ket x := by
  let y := Function.update x a (x c && x t)
  have hy : Function.update y a (y a ^^ (y c && y t)) = x := by
    change Function.update (Function.update x a (x c && x t)) a
      (y a ^^ (y c && y t)) = x
    have hc : y c = x c := Function.update_of_ne hca _ _
    have ht : y t = x t := Function.update_of_ne hta _ _
    have ha : y a = (x c && x t) := Function.update_self a _ _
    rw [hc, ht, ha, Bool.xor_self, Function.update_idem, ← hz, Function.update_eq_self]
  have hfirst : Function.update x a (x a ^^ (x c && x t)) = y := by simp [hz, y]
  rw [phase, FixedGates.run_append, FixedGates.run_append, run_toffoli c t a hct hca hta,
    hfirst, phase_single]
  have hsmul (z : ℂ) :
      run (toffoli c t a) (z • Ket y) = z • run (toffoli c t a) (Ket y) :=
    run_reflectionCompile_smul _ _ _
  rw [hsmul, run_toffoli c t a hct hca hta, hy, phase_single]
  cases hc : x c <;> cases ht : x t <;> cases rev <;>
    simp [y, hc, ht, tGate, tGateAdj, Rz]

/-- The internal scope checks which physical wires must be distinct
for the emitted controlled word. -/
def Legal {n : ℕ} (c a : Fin n) : Gate n → Prop
  | .h t | .x t => c ≠ t
  | .t t | .tInv t => c ≠ t ∧ c ≠ a ∧ t ≠ a
  | .cx i t => c ≠ i ∧ c ≠ t ∧ i ≠ t

/-- Every gate in the fixed alphabet is emitted with a correct basis
column on a clean scratch input, including on an inactive branch with
arbitrary caller data. -/
theorem gate_correct {n : ℕ} (c a : Fin n) (g : Gate n) (h : Legal c a g)
    (x : Reg n) (hz : x a = false) :
    run (gate c a g) (Ket x) = if x c then run [g] (Ket x) else Ket x := by
  cases g with
  | h t =>
    rw [gate, ControlHadamard.run_word c t h]
    cases x c <;> simp [wireGate_one]
    rfl
  | x t =>
    rw [gate, show run [.cx c t] (Ket x) = Ket (Function.update x t (x t ^^ x c))
      from applyGate_cnotGate_ket n c t h x]
    have hx : run [.x t] (Ket x) = Ket (Function.update x t (!x t)) := by
      change ApplyGate (wireGate n t PauliX) (Ket x) = _
      rw [applyGate_wireGate_ket]
      cases ht : x t <;> simp [PauliX, permMatrix]
    rw [hx]
    cases x c <;> simp
  | t t => exact phase_correct c t a h.1 h.2.1 h.2.2 false x hz
  | tInv t => exact phase_correct c t a h.1 h.2.1 h.2.2 true x hz
  | cx i t =>
    rw [gate, run_toffoli c i t h.1 h.2.1 h.2.2]
    rw [show run [.cx i t] (Ket x) = Ket (Function.update x t (x t ^^ x i))
      from applyGate_cnotGate_ket n i t h.2.2 x]
    cases x c <;> simp

end QuantumAlgorithmResearch.QlsParallelDepth.ControlWord
