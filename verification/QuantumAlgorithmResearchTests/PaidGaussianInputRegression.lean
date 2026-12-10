import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The original unframed eight-field word is the only input.
example (z : RedundantCayley.Gaussian) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidGaussianInput.program
      (TM2.init PaidGaussianInput.rawSlot
        (RedundantGridTable.encode z.1 ++ RedundantGridTable.encode z.2).reverse)
      ⟨none, default,
        Function.update (Function.update (fun _ => []) PaidGaussianInput.realSlot
          (RedundantGridTable.encode z.1).reverse)
          PaidGaussianInput.imagSlot (RedundantGridTable.encode z.2).reverse⟩
      (PaidGaussianInput.budget z) := by
  simpa only [PaidGaussianInput.initial, PaidGaussianInput.input,
    PaidGaussianInput.finalState_eq_updates, GaussianCodec.encode] using PaidGaussianInput.source_exec z

example (z : RedundantCayley.Gaussian) : PaidGaussianInput.budget z ≤
    10000 * (1 + (RedundantGridTable.encode z.1 ++ RedundantGridTable.encode z.2).length) ^ 2 :=
  PaidGaussianInput.budget_bound z

example (z : RedundantCayley.Gaussian) : (PaidGaussianInput.initial z).stk =
    Function.update (fun _ => []) PaidGaussianInput.rawSlot (GaussianCodec.encode z).reverse :=
  PaidGaussianInput.initial_state z

example (z : RedundantCayley.Gaussian) :
    PaidGaussianInput.finalState z PaidGaussianInput.realSlot = (RedundantGridTable.encode z.1).reverse ∧
    PaidGaussianInput.finalState z PaidGaussianInput.imagSlot = (RedundantGridTable.encode z.2).reverse :=
  ⟨PaidGaussianInput.real_output z, PaidGaussianInput.imag_output z⟩

-- All zero natural fields are handled by the same actual parser.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidGaussianInput.program
    (TM2.init PaidGaussianInput.rawSlot (List.replicate 8 false))
    ⟨none, default, PaidGaussianInput.state [] [] [] (List.replicate 4 false) (List.replicate 4 false)⟩
    810000 := PaidGaussianInput.source_exec_fields 0 0 0 0 0 0 0 0

-- The paid transition after field four resets finite local storage and starts
-- the first imaginary field, preserving both physical output banks.
example (v : PaidGaussianInput.Local) (real imag : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidGaussianInput.program 1
      ⟨some (.reset 3), v, PaidGaussianInput.state [] [] [] real imag⟩ =
    some ⟨some (.read 4 (.read .unary)), default, PaidGaussianInput.state [] [] [] real imag⟩ := rfl

example : Fintype PaidGaussianInput.Slot := inferInstance
example : Fintype PaidGaussianInput.Label := inferInstance
example : Fintype PaidGaussianInput.Local := inferInstance
