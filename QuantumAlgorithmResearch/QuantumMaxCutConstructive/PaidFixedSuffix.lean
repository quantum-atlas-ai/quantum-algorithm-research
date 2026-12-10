import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! A fixed finite program appends a fixed word to its actual raw input.
The fixed suffix is pushed physically; the runtime input is never replaced
by a host-supplied concatenation. Both raw I/O passes are charged.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix

def program (word : Bits) (_ : Fin 1) : TM2.Stmt (fun _ : Fin 1 => Bool) (Fin 1) Unit :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits 0 word .halt

theorem source_clock (word input : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program word) 1 (TM2.init 0 input.reverse) =
      1 + word.length * (2 * input.length + word.length + 2) := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, TM2.step, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, TM2.init]

theorem source_exec (word input : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program word) (TM2.init 0 input.reverse)
      ⟨none, default, Function.update (fun _ => []) 0 (input ++ word).reverse⟩
      (1 + word.length * (2 * input.length + word.length + 2)) := by
  refine ⟨1, ?_, (source_clock word input).le⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    simp only [TM2.step, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, TM2.stepAux, TM2.init]
    congr 2
    funext k
    fin_cases k
    simp [List.reverse_append]

theorem io_cost_bound (m n : ℕ) :
    (1 + n) ^ 2 + (1 + m * (2 * n + m + 2)) + (1 + (n + m)) ^ 2 ≤
      4 * (1 + m) ^ 2 * (1 + n) ^ 2 := by
  nlinarith only [Nat.zero_le (m ^ 2 * n ^ 2), Nat.zero_le (m ^ 2 * n),
    Nat.zero_le (m * n ^ 2), Nat.zero_le (m * n), Nat.zero_le (m ^ 2), Nat.zero_le (n ^ 2)]

/-- The machine and its coefficient are fixed before the runtime input word.
The coefficient absorbs the fixed suffix length and all compiler constants. -/
theorem raw_append (word : Bits) :
    ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ input : Bits, Runs M input (input ++ word)
        (coef * (1 + input.length) ^ 2) (coef * (1 + input.length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program word) 0 0
  refine ⟨q, 4 * C * (1 + word.length) ^ 2, M,
    Nat.mul_pos (Nat.mul_pos (by decide) hC) (pow_pos (by omega) _), ?_⟩
  intro input
  obtain ⟨ticks, hr, hc⟩ := source_exec word input
  have hh := hM input (input ++ word) ticks default hr
  have hb : C * ((1 + input.length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program word) ticks (TM2.init 0 input.reverse) +
      (1 + (input ++ word).length) ^ 2) ≤
        (4 * C * (1 + word.length) ^ 2) * (1 + input.length) ^ 2 := by
    have hcost : (1 + input.length) ^ 2 +
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program word) ticks (TM2.init 0 input.reverse) +
        (1 + (input ++ word).length) ^ 2 ≤
          4 * (1 + word.length) ^ 2 * (1 + input.length) ^ 2 := by
      simp only [List.length_append]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hc _) _).trans
        (io_cost_bound word.length input.length)
    calc
      _ ≤ C * (4 * (1 + word.length) ^ 2 * (1 + input.length) ^ 2) := Nat.mul_le_mul_left C hcost
      _ = _ := by ring
  exact runs_mono hh hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
