module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.LCUWalk

/-!

Each scratch-word exchange in the transport is implemented by three
local CNOTs per wire. The queried XOR operations are left as raw queries.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.XorNative

open DeviceXor

/-- Raw forward and inverse queries, and two directions of a single CNOT. -/
inductive Gate (w : ℕ)
  | queryForward
  | queryInverse
  | leftToRight (wire : Fin w)
  | rightToLeft (wire : Fin w)

abbrev Pair (w : ℕ) := Register w × Register w

def applyGate {w : ℕ} (p : Equiv.Perm (Register w)) (s : Pair w) : Gate w → Pair w
  | .queryForward => DeviceXor.applyGate p s .xorForward
  | .queryInverse => DeviceXor.applyGate p s .xorInverse
  | .leftToRight i => (s.1,Function.update s.2 i (s.2 i ^^ s.1 i))
  | .rightToLeft i => (Function.update s.1 i (s.1 i ^^ s.2 i),s.2)

def bitSwap {w : ℕ} (i : Fin w) : List (Gate w) :=
  [.leftToRight i,.rightToLeft i,.leftToRight i]

def lower {w : ℕ} : DeviceXor.Gate → List (Gate w)
  | .xorForward => [.queryForward]
  | .xorInverse => [.queryInverse]
  | .swapWords => (List.finRange w).flatMap bitSwap

def compile (w : ℕ) (word : List DeviceXor.Gate) : List (Gate w) :=
  word.flatMap lower

def execute {w : ℕ} (p : Equiv.Perm (Register w)) (l : List (Gate w)) (s : Pair w) : Pair w :=
  l.foldl (applyGate p) s

def isCnot {w : ℕ} : Gate w → Bool
  | .leftToRight _ | .rightToLeft _ => true
  | _ => false

def queryDirection {w : ℕ} : Gate w → Option DeviceXor.Gate
  | .queryForward => some .xorForward
  | .queryInverse => some .xorInverse
  | _ => none

private theorem bitSwap_apply {w : ℕ} (p : Equiv.Perm (Register w)) (i : Fin w) (s : Pair w) :
    execute p (bitSwap i) s = (Function.update s.1 i (s.2 i), Function.update s.2 i (s.1 i)) := by
  obtain ⟨x,y⟩ := s
  apply Prod.ext <;> funext j <;> by_cases h : j = i
  · subst j
    cases hx : x i <;> cases hy : y i <;> simp [execute, bitSwap, applyGate, hx, hy]
  · simp [execute, bitSwap, applyGate, h]
  · subst j
    cases hx : x i <;> cases hy : y i <;> simp [execute, bitSwap, applyGate, hx, hy]
  · simp [execute, bitSwap, applyGate, h]

private theorem swaps_apply {w : ℕ} (p : Equiv.Perm (Register w))
    (l : List (Fin w)) (hn : l.Nodup) (s : Pair w) (j : Fin w) :
    let t := execute p (l.flatMap bitSwap) s
    t.1 j = (if j ∈ l then s.2 j else s.1 j) ∧
    t.2 j = (if j ∈ l then s.1 j else s.2 j) := by
  induction l generalizing s with
  | nil => simp [execute]
  | cons i l ih =>
    have h : execute p ((i::l).flatMap bitSwap) s =
        execute p (l.flatMap bitSwap) (execute p (bitSwap i) s) := by
      simp [execute, List.foldl_append]
    simp only [h]
    rw [bitSwap_apply]
    obtain ⟨hfirst,hsecond⟩ := ih (List.nodup_cons.mp hn).2
      (Function.update s.1 i (s.2 i), Function.update s.2 i (s.1 i))
    refine ⟨hfirst.trans ?_,hsecond.trans ?_⟩ <;> by_cases hh : j = i
    all_goals first | subst j; simp [(List.nodup_cons.mp hn).1] | simp [hh]

theorem lower_execute {w : ℕ} (p : Equiv.Perm (Register w))
    (g : DeviceXor.Gate) (s : Pair w) :
    execute p (lower g) s = DeviceXor.applyGate p s g := by
  cases g with
  | xorForward => rfl
  | xorInverse => rfl
  | swapWords =>
    apply Prod.ext <;> funext j
    · simpa [lower, DeviceXor.applyGate] using
        (swaps_apply p (List.finRange w) (List.nodup_finRange w) s j).1
    · simpa [lower, DeviceXor.applyGate] using
        (swaps_apply p (List.finRange w) (List.nodup_finRange w) s j).2

/-- The native word implements the original XOR tape on every scratch
    input, including the clean inputs used by the detector. -/
theorem compile_execute {w : ℕ} (p : Equiv.Perm (Register w)) (l : List DeviceXor.Gate)
    (s : Pair w) : execute p (compile w l) s = DeviceXor.execute p l s := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    change execute p (lower g ++ compile w l) s = DeviceXor.execute p l (DeviceXor.applyGate p s g)
    rw [← lower_execute p g s, ← ih]
    exact List.foldl_append

private theorem swap_cnot_count {w : ℕ} (l : List (Fin w)) :
    (l.flatMap bitSwap).countP isCnot = 3*l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.flatMap_cons, List.countP_append, ih, List.length_cons]
    change 3 + 3*l.length = 3*(l.length+1)
    omega

/-- Every exchange in the very word that executes is paid in local CNOTs. -/
theorem compile_cnot_count (w : ℕ) (l : List DeviceXor.Gate) :
    (compile w l).countP isCnot = 3*w*l.count .swapWords := by
  induction l with
  | nil => simp [compile]
  | cons g l ih =>
    simp only [compile, List.flatMap_cons, List.countP_append] at *
    rw [ih]
    cases g <;> simp [lower, isCnot, swap_cnot_count, Nat.mul_add, Nat.add_comm]

/-- Expanding swaps inserts only local operations and preserves the
    directions and order of the actual device calls. -/
theorem compile_queries (w : ℕ) (l : List DeviceXor.Gate) :
    ((compile w l).filterMap queryDirection) =
      l.filter (fun g => g != .swapWords) := by
  have h (l' : List (Fin w)) : (l'.flatMap bitSwap).filterMap queryDirection = [] := by
    induction l' with
    | nil => rfl
    | cons i l' ih => simpa [bitSwap, queryDirection] using ih
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [compile, List.flatMap_cons, List.filterMap_append] at *
    rw [ih]
    cases g <;> simp [lower, queryDirection, h]

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.XorNative
