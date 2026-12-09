import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace PaidResidualCompilerRegression

-- The original source really leaves the arbitrary input on bank 0 and a
-- nondefault Bool in local state. The wrapper must remove both physically.
def body (_ : Fin 1) : TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 1) Bool :=
  .push 1 (fun _ => true) (.push 1 (fun _ => false) (.load (fun _ => true) .halt))
def residual (input : Bits) : Fin 2 → Bits :=
  Function.update (Function.update (fun _ => []) 0 input.reverse) 1 [false, true]

theorem body_exec (input : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution body (TM2.init 0 input.reverse) ⟨none, true, residual input⟩ 9 := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, TM2.step, body, TM2.stepAux, TM2.init, residual]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, TM2.step, body, TM2.stepAux, TM2.init, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

example (input : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidResidualCompiler.program body 1)
      (TM2.init (.body 0) input.reverse)
      ⟨none, default, Function.update (fun _ => []) .output [false, true]⟩
      (PaidResidualCompiler.sourceBudget (K := Fin 2) input [true, false] 9) := by
  exact PaidResidualCompiler.source_exec body 0 1 input [true, false] 9 true (residual input)
    (body_exec input) (by simp [residual])

-- One fixed raw machine precedes the arbitrary input word, despite the
-- original source leaving that whole word as scratch.
example : ∃ (q : ℕ) (N : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
    ∀ input : Bits, Runs N input [true, false]
      (C * PaidResidualCompiler.rawBudget (K := Fin 2) input [true, false] 9)
      (C * PaidResidualCompiler.rawBudget (K := Fin 2) input [true, false] 9) := by
  obtain ⟨q, N, C, hC, hN⟩ := PaidResidualCompiler.raw_residual_compiler body 0 1
  exact ⟨q, N, C, hC, fun input =>
    hN input [true, false] 9 true (residual input) (body_exec input) (by simp [residual])⟩

end PaidResidualCompilerRegression
