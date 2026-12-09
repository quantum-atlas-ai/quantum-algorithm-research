import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Only the original threshold is present; the runtime seed/header are outputs.
example (T : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellSearchInput.program
    (TM2.init PaidPellSearchInput.rawSlot (natBits T).reverse)
    ⟨none, default, Function.update (fun _ => []) PaidPellSearchInput.outputSlot
      (natBits T ++ framed (PellSearchData.encode (PellSearchData.seed T))).reverse⟩
    (PaidPellSearchInput.budget T) := PaidPellSearchInput.source_exec T

example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ T : ℕ,
    Runs M (natBits T) (natBits T ++ framed
      (natBits T ++ (natBits 0 ++ (natBits 1 ++ natBits 1))))
      (coef * (1 + (natBits T).length) ^ 3) (coef * (1 + (natBits T).length) ^ 3) :=
  PaidPellSearchInput.raw_prepare

example (T : ℕ) : PaidPellSearchInput.budget T ≤ 10000000 * (1 + (natBits T).length) ^ 3 :=
  PaidPellSearchInput.budget_bound T
example (T : ℕ) : (PaidPellSearchInput.outputWord T).length ≤ 4 * (natBits T).length + 22 :=
  PaidPellSearchInput.output_length_bound T
example (T : ℕ) : (PaidPellSearchInput.seedWord T).length = (natBits T).length + 7 :=
  PaidPellSearchInput.seedWord_length T
example : PaidPellSearchInput.seedSuffix.length = 7 := rfl
example : PaidPellSearchInput.seedWord 0 = natBits 0 ++ (natBits 0 ++ (natBits 1 ++ natBits 1)) := rfl
example (T : ℕ) : PaidPellSearchInput.finalState T PaidPellSearchInput.rawSlot = [] := by
  simp [PaidPellSearchInput.finalState, PaidPellSearchInput.rawSlot, PaidPellSearchInput.outputSlot]
example : Fintype PaidPellSearchInput.Slot := inferInstance
example : Fintype PaidPellSearchInput.Label := inferInstance
example : Fintype PaidPellSearchInput.Local := inferInstance
