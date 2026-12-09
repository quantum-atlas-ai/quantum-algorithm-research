module

public import QuantumAlgorithmResearch.QlsParallelDepth.FixedGates

/-!

Compare a binary input with a public threshold by an actual reversible
carry word, copy the result, and uncompute every carry bit.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ThresholdWord

open FixedGates

/-- The physical register has input bits, clean carry wires and a
caller-supplied answer bit. -/
abbrev Wires (w : ℕ) := 2 * w + 2

def input {w : ℕ} (k : ℕ) (h : k < w) : Fin (Wires w) :=
  ⟨k, by unfold Wires; omega⟩

def carry {w : ℕ} (k : ℕ) (h : k ≤ w) : Fin (Wires w) :=
  ⟨w + k, by unfold Wires; omega⟩

def flag (w : ℕ) : Fin (Wires w) := ⟨2 * w + 1, by unfold Wires; omega⟩

/-- Emit one fixed borrow cell for each remaining input position.
The natural recursion does not inspect the length of generated words. -/
def forward {w : ℕ} (y : BitVec w) (start : ℕ) : ℕ → List (Gate (Wires w))
  | 0 => []
  | count + 1 =>
      if h : start < w then
        borrowWord (input start h) (carry start h.le) (carry (start + 1) h)
            (y.getLsbD start) ++ forward y (start + 1) count
      else []

/-- Compare, flip the caller's result, and return the carries to zero. -/
def word {w : ℕ} (y : BitVec w) : List (Gate (Wires w)) :=
  let f := forward y 0 w
  f ++ [.cx (carry w le_rfl) (flag w)] ++ adjoint f

def lowLT {w : ℕ} (x y : BitVec w) (k : ℕ) : Bool :=
  decide (x.toNat % 2 ^ k < y.toNat % 2 ^ k)

theorem borrow_step {w : ℕ} (x y : BitVec w) (k : ℕ) :
    borrow (x.getLsbD k) (lowLT x y k) (y.getLsbD k) = lowLT x y (k + 1) := by
  have hx := Nat.mod_lt x.toNat (Nat.two_pow_pos k)
  have hy := Nat.mod_lt y.toNat (Nat.two_pow_pos k)
  simp only [lowLT, ← BitVec.testBit_toNat, Nat.mod_pow_succ, ← Nat.toNat_testBit]
  cases x.toNat.testBit k <;> cases y.toNat.testBit k <;>
    simp [borrow] <;> omega

/-- With the first k carries computed, the higher carry bits are still
zero. The input and caller's answer are never moved. -/
def basis {w : ℕ} (x y : BitVec w) (k : ℕ) (out : Bool) : Reg (Wires w) :=
  fun j =>
    if j.val < w then x.getLsbD j.val
    else if j = flag w then out
    else if j.val ≤ w + k then lowLT x y (j.val - w) else false

private theorem update_basis {w : ℕ} (x y : BitVec w) (k : ℕ) (hk : k < w) (out : Bool) :
    Function.update (basis x y k out) (carry (k + 1) hk)
      ((basis x y k out) (carry (k + 1) hk) ^^ borrow ((basis x y k out) (input k hk))
        ((basis x y k out) (carry k hk.le)) (y.getLsbD k)) = basis x y (k + 1) out := by
  have hread : basis x y k out (input k hk) = x.getLsbD k := by simp [basis, input, hk]
  have hc : basis x y k out (carry k hk.le) = lowLT x y k := by
    have hnf : carry k hk.le ≠ flag w := by
      intro h
      have hh := congrArg Fin.val h
      change w + k = 2 * w + 1 at hh
      omega
    unfold basis
    rw [ite_eq_right (by dsimp [carry]; omega), ite_eq_right hnf]
    simp [carry]
  have hn : carry (k + 1) hk ≠ flag w := by
    intro h
    have hh := congrArg Fin.val h
    change w + (k + 1) = 2 * w + 1 at hh
    omega
  have hzero : basis x y k out (carry (k + 1) hk) = false := by
    unfold basis
    rw [ite_eq_right (by dsimp [carry]; omega), ite_eq_right hn]
    simp [carry]
  rw [hread, hc, hzero, Bool.false_xor, borrow_step]
  funext j
  by_cases he : j = carry (k + 1) hk
  · subst j
    unfold basis
    rw [ite_eq_right (by dsimp [carry]; omega), ite_eq_right hn]
    simp [carry]
  · rw [Function.update_of_ne he]
    have hv : j.val ≠ w + (k + 1) := fun h => he (Fin.ext h)
    have hle : j.val ≤ w + (k + 1) ↔ j.val ≤ w + k := by omega
    simp only [basis, hle]

/-- The emitted prefix writes exactly the requested carries. Its
ordinary-gate count is linear in the number of physical stages. -/
theorem forward_correct {w : ℕ} (x y : BitVec w) (start count : ℕ) (h : start + count ≤ w)
    (out : Bool) :
    let f := forward y start count
    reflectionLegal (f.map denote) ∧ f.length ≤ 17 * count ∧
      run f (Ket (basis x y start out)) = Ket (basis x y (start + count) out) := by
  induction count generalizing start with
  | zero => simp [forward, run, reflectionCompile, reflectionLegal]
  | succ count ih =>
    have hw : start < w := by omega
    have hn : start + 1 + count ≤ w := by omega
    obtain ⟨hl, hlen, hb⟩ := ih (start + 1) hn
    have hxc : input start hw ≠ carry start hw.le := by
      intro he
      have hv := congrArg Fin.val he
      change start = w + start at hv
      omega
    have hxt : input start hw ≠ carry (start + 1) hw := by
      intro he
      have hv := congrArg Fin.val he
      change start = w + (start + 1) at hv
      omega
    have hct : carry start hw.le ≠ carry (start + 1) hw := by
      intro he
      have hv := congrArg Fin.val he
      change w + start = w + (start + 1) at hv
      omega
    obtain ⟨hl1, hn1, _, hrun⟩ := borrow_correct _ _ _ hxc hxt hct (y.getLsbD start)
      (basis x y start out)
    simp only [forward, dite_eq_left hw, List.map_append, List.length_append, FixedGates.run_append]
    refine ⟨(reflectionLegal_append _ _).2 ⟨hl1, hl⟩, ?_, ?_⟩
    · rw [gateCount_reflectionCompile, List.length_map] at hn1
      split at hn1 <;> omega
    · change run (forward y (start + 1) count)
        (Run (1 : Matrix _ _ ℂ) (reflectionCompile
          ((borrowWord (input start hw) (carry start hw.le) (carry (start + 1) hw)
            (y.getLsbD start)).map denote)) (Ket (basis x y start out))) = _
      rw [hrun, update_basis, hb, show start + 1 + count = start + (count + 1) by omega]

/-- The complete comparison returns a clean workspace and XORs the
unsigned less-than result into the physical output wire. -/
theorem word_correct {w : ℕ} (x y : BitVec w) (out : Bool) :
    run (word y) (Ket (basis x y 0 out)) =
      Ket (basis x y 0 (out ^^ decide (x.toNat < y.toNat))) := by
  let f := forward y 0 w
  let next := out ^^ decide (x.toNat < y.toNat)
  have hne : carry w le_rfl ≠ flag w := by
    intro he
    have hv := congrArg Fin.val he
    change w + w = 2 * w + 1 at hv
    omega
  have hlt : ¬ (flag w).val < w := by dsimp [flag]; omega
  have hflag : basis x y w out (flag w) = out := by simp [basis, hlt]
  have hcarry : basis x y w out (carry w le_rfl) = decide (x.toNat < y.toNat) := by
    unfold basis
    rw [ite_eq_right (by dsimp [carry]; omega), ite_eq_right hne]
    simp [carry, lowLT, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
  have hc : run [.cx (carry w le_rfl) (flag w)] (Ket (basis x y w out)) =
      Ket (basis x y w next) := by
    unfold run
    change ApplyGate (cnotGate _ (carry w le_rfl) (flag w)) (Ket (basis x y w out)) = _
    rw [applyGate_cnotGate_ket _ _ _ hne, hflag, hcarry]
    congr 1
    funext j
    by_cases hj : j = flag w
    · subst j
      simp [basis, hlt, next]
    · rw [Function.update_of_ne hj]
      simp [basis, hj]
  have h1 := forward_correct x y 0 w (by simp) out
  have h2 := forward_correct x y 0 w (by simp) next
  simp only [Nat.zero_add] at h1 h2
  unfold word
  rw [FixedGates.run_append, FixedGates.run_append, h1.2.2, hc, ← h2.2.2]
  exact run_adjoint f h2.1 _

/-- The actual comparison tape is legal, makes no queries, and has at
most 34 gates per bit plus the result copy. Its serial depth is its
actual length. -/
theorem word_resources {w : ℕ} (y : BitVec w) :
    reflectionLegal ((word y).map denote) ∧
      GateCount (reflectionCompile ((word y).map denote)) ≤ 34 * w + 1 ∧
      QueryCount (reflectionCompile ((word y).map denote)) = 0 := by
  have h := forward_correct y y 0 w (by simp) false
  have hne : carry w le_rfl ≠ flag w := by
    intro he
    have hv := congrArg Fin.val he
    change w + w = 2 * w + 1 at hv
    omega
  refine ⟨?_, ?_, queryCount_reflectionCompile _⟩
  · simp only [word, List.map_append, List.map_cons, List.map_nil, adjoint_denote,
      reflectionLegal_append]
    exact ⟨⟨h.1, by simp [denote, reflectionLegal, reflectionGateLegal, hne]⟩,
      reflectionAdjoint_legal _ h.1⟩
  · rw [gateCount_reflectionCompile, List.length_map]
    simp only [word, adjoint, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_reverse]
    omega

/-- A scheduled SELECT slot is active exactly when the signed-power
magnitude exceeds its public step index. An unreachably large step
has an empty control word. -/
def selectGuard (w step : ℕ) : List (Gate (Wires w)) :=
  if step + 1 < 2 ^ w then word (BitVec.ofNat w (step + 1)) ++ [.x (flag w)] else []

private theorem blank_basis {w : ℕ} (x y z : BitVec w) (out : Bool) :
    basis x y 0 out = basis x z 0 out := by
  funext j
  by_cases hj : j.val ≤ w
  · have hd : j.val - w = 0 := by omega
    simp [basis, hd, lowLT, Nat.mod_one]
  · simp [basis, hj]

private theorem flip_basis {w : ℕ} (x y : BitVec w) (out : Bool) :
    run [.x (flag w)] (Ket (basis x y 0 out)) = Ket (basis x y 0 (!out)) := by
  unfold run
  change ApplyGate (wireGate _ (flag w) PauliX) (Ket (basis x y 0 out)) = _
  rw [applyGate_wireGate_ket]
  have hlt : ¬ (flag w).val < w := by dsimp [flag]; omega
  have hv : basis x y 0 out (flag w) = out := by simp [basis, hlt]
  have hf (b : Bool) : Function.update (basis x y 0 out) (flag w) b = basis x y 0 b := by
    funext j
    by_cases h : j = flag w
    · subst j
      simp [basis, hlt]
    · rw [Function.update_of_ne h]
      simp [basis, h]
  rw [hv, hf, hf]
  cases out <;> simp [PauliX, permMatrix]

/-- The actual fixed-basis guard implements the test used by the
scheduled forward/inverse walk while leaving its scratch clean. -/
theorem selectGuard_correct {w : ℕ} (step : ℕ) (x : BitVec w) (out : Bool) :
    let y := (0 : BitVec w)
    run (selectGuard w step) (Ket (basis x y 0 out)) =
      Ket (basis x y 0 (out ^^ decide (step < x.toNat))) := by
  by_cases hs : step + 1 < 2 ^ w
  · let y := BitVec.ofNat w (step + 1)
    have hy : y.toNat = step + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    simp only [selectGuard, ite_eq_left hs]
    rw [FixedGates.run_append, blank_basis x 0 y, word_correct, flip_basis, blank_basis x y 0, hy]
    have hd : decide (x.toNat < step + 1) = !decide (step < x.toNat) := by
      by_cases hx : step < x.toNat
      · simp [hx, show ¬ x.toNat < step + 1 by omega]
      · simp [hx, show x.toNat < step + 1 by omega]
    rw [hd]
    cases out <;> cases decide (step < x.toNat) <;> rfl
  · have he : ¬ step < x.toNat := by have ht := x.isLt; omega
    simp [selectGuard, hs, he, run, reflectionCompile]

/-- The guard emits no uncharged walk or local subroutine. Its serial
depth and gate count are bounded by its actual fixed-gate list. -/
theorem selectGuard_resources (w step : ℕ) :
    reflectionLegal ((selectGuard w step).map denote) ∧
      (selectGuard w step).length ≤ 34 * w + 2 ∧
      QueryCount (reflectionCompile ((selectGuard w step).map denote)) = 0 := by
  have h := word_resources (BitVec.ofNat w (step + 1))
  rw [gateCount_reflectionCompile, List.length_map] at h
  refine ⟨?_, ?_, queryCount_reflectionCompile _⟩
  · unfold selectGuard
    split
    · rw [List.map_append, reflectionLegal_append]
      exact ⟨h.1, by simp [denote, reflectionLegal, reflectionGateLegal, pauliX_unitary]⟩
    · simp [reflectionLegal]
  · unfold selectGuard
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp

end QuantumAlgorithmResearch.QlsParallelDepth.ThresholdWord
