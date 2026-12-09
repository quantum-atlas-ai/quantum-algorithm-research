import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidatePhaseInputs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Sole original five fields. No sum, duplicate field, phase word or header is
-- supplied; the terminal state honestly contains the original field banks.
example (q r s t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCandidatePhaseInputs.program
      (TM2.init PaidCandidatePhaseInputs.rawSlot
        (natBits q ++ (natBits r ++ (natBits s ++ (natBits t ++ natBits d)))).reverse)
      ⟨none, default, PaidCandidatePhaseInputs.finalState q r s t d⟩
      (PaidCandidatePhaseInputs.budget q r s t d) :=
  PaidCandidatePhaseInputs.source_exec q r s t d

example (q r s t d : ℕ) :
    PaidCandidatePhaseInputs.finalState q r s t d (PaidCandidatePhaseInputs.outputSlot 0) =
      (natBits q ++ (natBits s ++ (natBits 0 ++ natBits d))).reverse ∧
    PaidCandidatePhaseInputs.finalState q r s t d (PaidCandidatePhaseInputs.outputSlot 1) =
      (natBits q ++ (natBits (r + t) ++ (natBits 0 ++ natBits d))).reverse ∧
    PaidCandidatePhaseInputs.finalState q r s t d (PaidCandidatePhaseInputs.outputSlot 2) =
      (natBits q ++ (natBits r ++ (natBits t ++ natBits d))).reverse :=
  ⟨PaidCandidatePhaseInputs.output q r s t d 0,
    PaidCandidatePhaseInputs.output q r s t d 1, PaidCandidatePhaseInputs.output q r s t d 2⟩

example (q r s t d : ℕ) : PaidCandidatePhaseInputs.budget q r s t d ≤
    1000000 * (1 + (natBits q ++ (natBits r ++ (natBits s ++ (natBits t ++ natBits d)))).length) ^ 2 :=
  PaidCandidatePhaseInputs.budget_bound q r s t d

example (q r s t d : ℕ) :
    PaidCandidatePhaseInputs.finalState q r s t d (.field 4) = (natBits d).reverse ∧
    PaidCandidatePhaseInputs.finalState q r s t d (.addition .output) = (natBits (r + t)).reverse ∧
    PaidCandidatePhaseInputs.finalState q r s t d .zero = (natBits 0).reverse :=
  ⟨PaidCandidatePhaseInputs.fields_preserved q r s t d 4,
    PaidCandidatePhaseInputs.sum_output q r s t d, PaidCandidatePhaseInputs.zero_output q r s t d⟩

example (q r s t d : ℕ) :
    PaidCandidatePhaseInputs.finalState q r s t d .reader = [] ∧
    PaidCandidatePhaseInputs.finalState q r s t d .value = [] ∧
    PaidCandidatePhaseInputs.finalState q r s t d .wordForward = [] ∧
    PaidCandidatePhaseInputs.finalState q r s t d .sumForward = [] := ⟨rfl, rfl, rfl, rfl⟩

example (j : Fin 3) : PaidCandidatePhaseInputs.finalState 0 0 0 0 0
    (PaidCandidatePhaseInputs.outputSlot j) = [false, false, false, false] := by
  fin_cases j <;> rfl

-- A real readonly copy prepends the original t word and retains its source.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidCandidatePhaseInputs.program 5
      ⟨some (.sumCopy 0 .emit), default,
        PaidCandidatePhaseInputs.tape [] {PaidCandidatePhaseInputs.empty with
          fields := fun i => if i = 3 then [true] else [], sumForward := [false]}⟩).map
      (fun c => (c.l, c.stk (.field 3), c.stk .sumForward, c.stk .copyTemp)) =
      some (some (.sumCopy 1 .emit), [true], [true, false], []) := rfl

example : Fintype PaidCandidatePhaseInputs.Slot := inferInstance
example : Fintype PaidCandidatePhaseInputs.Label := inferInstance
example : Fintype PaidCandidatePhaseInputs.Local := inferInstance
