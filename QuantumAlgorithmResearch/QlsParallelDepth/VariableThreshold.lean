module

public import QuantumAlgorithmResearch.QlsParallelDepth.ThresholdWord

/-!

Compare the tick word to a threshold read into qubits. The threshold
is a quantum register, so the tape is emitted without knowing its value.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.VariableThreshold

open FixedGates ThresholdWord

/-- Borrow from a variable second operand. The first operand is
temporarily negated to compute the Boolean majority. -/
def cell {n : ℕ} (x y c t : Fin n) : List (Gate n) :=
  [.x x] ++ toffoli x y t ++ toffoli x c t ++ [.x x] ++ toffoli y c t

private theorem x_ket {n : ℕ} (i : Fin n) (z : Reg n) :
    run [.x i] (Ket z) = Ket (Function.update z i (!z i)) := by
  change ApplyGate (wireGate n i PauliX) (Ket z) = _
  rw [applyGate_wireGate_ket]
  cases z i <;> simp [PauliX, permMatrix]

private theorem toffoli_ket {n : ℕ} (i j t : Fin n)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (z : Reg n) :
    run (toffoli i j t) (Ket z) = Ket (Function.update z t (z t ^^ (z i && z j))) := by
  unfold run
  rw [toffoli_denote]
  exact (local_toffoli_fifteen_exact _ _ _ _ hij hit hjt).2.2 z

/-- The emitted gates XOR the borrow into an arbitrary caller bit and
restore both operand wires. -/
theorem cell_correct {n : ℕ} (x y c t : Fin n)
    (hxy : x ≠ y) (hxc : x ≠ c) (hxt : x ≠ t)
    (hyc : y ≠ c) (hyt : y ≠ t) (hct : c ≠ t) (z : Reg n) :
    run (cell x y c t) (Ket z) = Ket (Function.update z t (z t ^^ borrow (z x) (z c) (z y))) := by
  unfold cell
  simp only [FixedGates.run_append]
  rw [x_ket, toffoli_ket x y t hxy hxt hyt, toffoli_ket x c t hxc hxt hct,
    x_ket, toffoli_ket y c t hyc hyt hct]
  congr 1
  funext i
  by_cases hit : i = t
  · subst i
    simp only [Function.update_self, Function.update_of_ne hxt, Function.update_of_ne hxt.symm,
      Function.update_of_ne hxy.symm, Function.update_of_ne hxc.symm,
      Function.update_of_ne hyt, Function.update_of_ne hct]
    cases z x <;> cases z y <;> cases z c <;> cases z t <;> rfl
  · by_cases hix : i = x
    · subst i
      simp only [Function.update_self, Function.update_of_ne hxt, Bool.not_not]
    · simp only [Function.update_of_ne hit, Function.update_of_ne hix]

theorem cell_legal {n : ℕ} (x y c t : Fin n)
    (hxy : x ≠ y) (hxc : x ≠ c) (hxt : x ≠ t)
    (hyc : y ≠ c) (hyt : y ≠ t) (hct : c ≠ t) :
    reflectionLegal ((cell x y c t).map denote) := by
  have hx : reflectionLegal ([Gate.x x].map denote) := by
    simp [reflectionLegal, reflectionGateLegal, denote, pauliX_unitary]
  simp only [cell, List.map_append, reflectionLegal_append, toffoli_denote]
  exact ⟨⟨⟨⟨hx, toffoliLocalSteps_legal _ _ _ hxy hxt hyt⟩,
    toffoliLocalSteps_legal _ _ _ hxc hxt hct⟩, hx⟩, toffoliLocalSteps_legal _ _ _ hyc hyt hct⟩

abbrev Wires (w : ℕ) := 3 * w + 2

def minuend {w : ℕ} (k : ℕ) (h : k < w) : Fin (Wires w) := ⟨k, by unfold Wires; omega⟩

def subtrahend {w : ℕ} (k : ℕ) (h : k < w) : Fin (Wires w) := ⟨w + k, by unfold Wires; omega⟩

def carry {w : ℕ} (k : ℕ) (h : k ≤ w) : Fin (Wires w) := ⟨2 * w + k, by unfold Wires; omega⟩

def flag (w : ℕ) : Fin (Wires w) := ⟨3 * w + 1, by unfold Wires; omega⟩

/-- Bit layout with the two original operands, the first k established
borrow wires, and an arbitrary answer. -/
def basis {w : ℕ} (x y : BitVec w) (k : ℕ) (out : Bool) : Reg (Wires w) :=
  fun i =>
    if i.val < w then x.getLsbD i.val
    else if i.val < 2 * w then y.getLsbD (i.val - w)
    else if i = flag w then out
    else if i.val ≤ 2 * w + k then lowLT x y (i.val - 2 * w) else false

/-- Emit one cell per operand bit. This forward pass only traverses
the public width. -/
def forward {w : ℕ} (start : ℕ) : ℕ → List (Gate (Wires w))
  | 0 => []
  | count + 1 =>
    if h : start < w then
      cell (minuend start h) (subtrahend start h) (carry start h.le) (carry (start + 1) h) ++
        forward (start + 1) count
    else []

/-- Copy the comparison bit out and restore all carry qubits. -/
def word (w : ℕ) : List (Gate (Wires w)) :=
  let f := forward (w := w) 0 w
  f ++ [Gate.cx (carry w le_rfl) (flag w)] ++ adjoint f

private theorem atX {w k : ℕ} (x y : BitVec w) (hk : k < w) (l : ℕ) (out : Bool) :
    basis x y l out (minuend k hk) = x.getLsbD k := by simp [basis, minuend, hk]

private theorem atY {w k : ℕ} (x y : BitVec w) (hk : k < w) (l : ℕ) (out : Bool) :
    basis x y l out (subtrahend k hk) = y.getLsbD k := by
  have h₁ : ¬ w + k < w := by omega
  have h₂ : w + k < 2 * w := by omega
  simp [basis, subtrahend, h₁, h₂]

private theorem atCarry {w k : ℕ} (x y : BitVec w) (hk : k ≤ w) (l : ℕ) (out : Bool) :
    basis x y l out (carry k hk) = if k ≤ l then lowLT x y k else false := by
  have h₁ : ¬ (carry k hk).val < w := by change ¬ 2 * w + k < w; omega
  have h₂ : ¬ (carry k hk).val < 2 * w := by change ¬ 2 * w + k < 2 * w; omega
  have h₃ : carry k hk ≠ flag w := by
    intro he
    have hp := congrArg Fin.val he
    change 2 * w + k = 3 * w + 1 at hp
    omega
  unfold basis
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
  simp [carry]

private theorem nextBasis {w k : ℕ} (x y : BitVec w) (hk : k < w) (out : Bool) :
    Function.update (basis x y k out) (carry (k + 1) hk)
      (borrow (x.getLsbD k) (lowLT x y k) (y.getLsbD k)) = basis x y (k + 1) out := by
  rw [borrow_step]
  funext i
  by_cases hi : i = carry (k + 1) hk
  · subst i
    simp [Function.update_self, atCarry]
  · rw [Function.update_of_ne hi]
    have hval : i.val ≠ 2 * w + (k + 1) := fun h => hi (Fin.ext h)
    have hle : i.val ≤ 2 * w + (k + 1) ↔ i.val ≤ 2 * w + k := by omega
    simp only [basis, hle]

/-- The compiler establishes the borrow prefix with exactly 47 gates
per bit. -/
theorem forward_correct {w : ℕ} (x y : BitVec w) (start count : ℕ) (h : start + count ≤ w)
    (out : Bool) :
    let f := forward (w := w) start count
    reflectionLegal (f.map denote) ∧ f.length = 47 * count ∧
      run f (Ket (basis x y start out)) = Ket (basis x y (start + count) out) := by
  induction count generalizing start with
  | zero => simp [forward, run, reflectionCompile, reflectionLegal]
  | succ count ih =>
    have hs : start < w := by omega
    let a := minuend start hs
    let b := subtrahend start hs
    let c := carry start hs.le
    let t := carry (start + 1) hs
    have hne {i j : Fin (Wires w)} (h : i.val < j.val) : i ≠ j := fun e =>
      (Nat.ne_of_lt h) (congrArg Fin.val e)
    have hab : a ≠ b := hne (by dsimp [a, b, minuend, subtrahend]; omega)
    have hac : a ≠ c := hne (by dsimp [a, c, minuend, carry]; omega)
    have hat : a ≠ t := hne (by dsimp [a, t, minuend, carry]; omega)
    have hbc : b ≠ c := hne (by dsimp [b, c, subtrahend, carry]; omega)
    have hbt : b ≠ t := hne (by dsimp [b, t, subtrahend, carry]; omega)
    have hct : c ≠ t := hne (by dsimp [c, t, carry]; omega)
    obtain ⟨hl, hlen, hrun⟩ := ih (start + 1) (by omega)
    simp only [forward, dite_eq_left hs, List.map_append, reflectionLegal_append, List.length_append]
    change (reflectionLegal ((cell a b c t).map denote) ∧ reflectionLegal ((forward (w := w)
      (start + 1) count).map denote)) ∧ (cell a b c t).length + _ = _ ∧
      run (cell a b c t ++ _) (Ket (basis x y start out)) = _
    refine ⟨⟨cell_legal a b c t hab hac hat hbc hbt hct, hl⟩, ?_, ?_⟩
    · rw [hlen, show (cell a b c t).length = 47 from rfl, Nat.mul_succ, Nat.add_comm]
    · rw [FixedGates.run_append, cell_correct a b c t hab hac hat hbc hbt hct,
        atX, atY, atCarry, atCarry]
      simp only [le_rfl, ite_true, Nat.not_succ_le_self, ite_false, Bool.false_xor]
      rw [nextBasis, hrun, show start + 1 + count = start + (count + 1) by omega]

/-- The two operands can be in superposition. This basis-column identity
compares their exact unsigned values and clears the entire work bank. -/
theorem word_correct {w : ℕ} (x y : BitVec w) (out : Bool) :
    run (word w) (Ket (basis x y 0 out)) =
      Ket (basis x y 0 (out ^^ decide (x.toNat < y.toNat))) := by
  let f := forward (w := w) 0 w
  let next := out ^^ decide (x.toNat < y.toNat)
  have hne : carry w le_rfl ≠ flag w := by
    intro he
    have hp := congrArg Fin.val he
    change 2 * w + w = 3 * w + 1 at hp
    omega
  have hflip : run [Gate.cx (carry w le_rfl) (flag w)] (Ket (basis x y w out)) =
      Ket (basis x y w next) := by
    change ApplyGate (cnotGate _ _ _) (Ket (basis x y w out)) = _
    rw [applyGate_cnotGate_ket _ _ _ hne, atCarry]
    congr 1
    funext i
    by_cases hi : i = flag w
    · subst i
      simp [basis, flag, next, lowLT, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt,
        show ¬ 3 * w + 1 < w by omega, show ¬ 3 * w + 1 < 2 * w by omega]
    · simp only [Function.update_of_ne hi, basis, ite_eq_right hi]
  obtain ⟨hl, _, hf⟩ := forward_correct x y 0 w (Nat.zero_add w).le out
  have hf' := (forward_correct x y 0 w (Nat.zero_add w).le next).2.2
  change run (f ++ [Gate.cx (carry w le_rfl) (flag w)] ++ adjoint f) (Ket (basis x y 0 out)) = _
  simp only [Nat.zero_add] at hf hf'
  rw [FixedGates.run_append, FixedGates.run_append, hf, hflip, ← hf', run_adjoint _ hl]

/-- The exact physical gate count includes forward and reverse borrows
and the one copy to the answer. -/
theorem word_length (w : ℕ) : (word w).length = 94 * w + 1 := by
  let f := forward (w := w) 0 w
  have hf : f.length = 47 * w := (forward_correct (0 : BitVec w) 0 0 w (by omega) false).2.1
  change (f ++ [Gate.cx (carry w le_rfl) (flag w)] ++ adjoint f).length = _
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, adjoint,
    List.length_map, List.length_reverse, hf]
  omega

end QuantumAlgorithmResearch.QlsParallelDepth.VariableThreshold
