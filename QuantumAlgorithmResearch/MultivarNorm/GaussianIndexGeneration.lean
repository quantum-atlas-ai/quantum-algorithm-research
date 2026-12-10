module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceIndices
/-! # The actual descending loop underlying the saved index lists

The counters observe branch checks, list cons and recursive tail calls.
Their own arithmetic and concrete machine costs are not priced here.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.GaussianIndexGeneration

structure IndexRun (n : ℕ) where
  value : List (Fin n)
  checks : ℕ
  cons : ℕ
  tailCalls : ℕ

def loop (n : ℕ) :
    (i : ℕ) → i ≤ n → List (Fin n) → ℕ → ℕ → ℕ → IndexRun n
  | 0, _, acc, checks, cons, calls => ⟨acc,checks+1,cons,calls⟩
  | i+1, h, acc, checks, cons, calls =>
    loop n i (Nat.le_of_lt h) (⟨i,h⟩::acc) (checks+1) (cons+1) (calls+1)
termination_by structural i => i

theorem loop_spec (n i : ℕ) (h : i ≤ n) (acc : List (Fin n))
    (checks cons calls : ℕ) :
    loop n i h acc checks cons calls =
      ⟨Fin.foldr.loop n (fun j xs => j::xs) i h acc,
        checks+i+1,cons+i,calls+i⟩ := by
  revert h
  induction i generalizing acc checks cons calls with
  | zero => intro h; rfl
  | succ i ih =>
    intro h
    change loop n i (Nat.le_of_lt h) (⟨i,h⟩::acc)
        (checks+1) (cons+1) (calls+1) =
      ⟨Fin.foldr.loop n (fun j xs => j::xs) i (Nat.le_of_lt h) (⟨i,h⟩::acc),
        checks+(i+1)+1,cons+(i+1),calls+(i+1)⟩
    have hrec := ih (acc := (⟨i,h⟩::acc)) (checks := checks+1)
      (cons := cons+1) (calls := calls+1) (Nat.le_of_lt h)
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hrec

def generate (n : ℕ) : IndexRun n :=
  loop n n (Nat.le_refl n) [] 0 0 0

theorem generate_spec (n : ℕ) :
    generate n = ⟨List.finRange n,n+1,n,n⟩ := by
  simpa only [generate,List.finRange,List.ofFn,Fin.foldr,Nat.zero_add] using
    loop_spec n n (Nat.le_refl n) [] 0 0 0

theorem generate_value (n : ℕ) :
    (generate n).value = List.finRange n :=
  congrArg IndexRun.value (generate_spec n)

theorem generate_counts (n : ℕ) :
    (generate n).checks = n+1 ∧ (generate n).cons = n ∧
      (generate n).tailCalls = n := by
  rw [generate_spec]
  exact ⟨rfl,rfl,rfl⟩

def IndexRun.events {n : ℕ} (out : IndexRun n) : ℕ :=
  out.checks+out.cons+out.tailCalls

theorem generate_events (n : ℕ) :
    (generate n).events = 3*n+1 := by
  rw [generate_spec]
  simp only [IndexRun.events]
  omega

end QuantumAlgorithmResearch.MultivarNorm.GaussianIndexGeneration
