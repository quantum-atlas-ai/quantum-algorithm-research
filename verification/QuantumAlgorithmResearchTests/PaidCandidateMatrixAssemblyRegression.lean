import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixAssembly
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Four original fraction codecs are the sole physical inputs.
example (f : Fin 4 → Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCandidateMatrixAssembly.program
      ⟨some default, default, fun k => match k with
        | .part i => (RedundantGridTable.encode (f i)).reverse | _ => []⟩
      ⟨none, default, PaidCandidateMatrixAssembly.finalState f⟩
      (PaidCandidateMatrixAssembly.budget f) := by
  have hs : PaidCandidateMatrixAssembly.initialStack f = (fun k => match k with
      | .part i => (RedundantGridTable.encode (f i)).reverse | _ => []) := by
    funext k
    cases k with
    | negAi k => cases k <;> rfl
    | negBr k => cases k <;> rfl
    | _ => rfl
  simpa only [PaidCandidateMatrixAssembly.initial, hs] using PaidCandidateMatrixAssembly.source_exec f

-- Row-major a,b,-conj(b),conj(a): repeated ar and bi are physical copies.
example (f : Fin 4 → Frac) :
    PaidCandidateMatrixAssembly.finalState f PaidCandidateMatrixAssembly.outputSlot =
      (RedundantGridTable.encode (f 0) ++ RedundantGridTable.encode (f 1) ++
        RedundantGridTable.encode (f 2) ++ RedundantGridTable.encode (f 3) ++
        RedundantGridTable.encode (neg (f 2)) ++ RedundantGridTable.encode (f 3) ++
        RedundantGridTable.encode (f 0) ++ RedundantGridTable.encode (neg (f 1))).reverse :=
  PaidCandidateMatrixAssembly.output f

example (f : Fin 4 → Frac) (i : Fin 4) :
    PaidCandidateMatrixAssembly.finalState f (PaidCandidateMatrixAssembly.inputSlot i) =
      (RedundantGridTable.encode (f i)).reverse := PaidCandidateMatrixAssembly.part_preserved f i

-- Both actual negation results remain for the parent's paid erasure.
example (f : Fin 4 → Frac) :
    PaidCandidateMatrixAssembly.finalState f (.negAi .output) =
      (RedundantGridTable.encode (neg (f 1))).reverse ∧
    PaidCandidateMatrixAssembly.finalState f (.negBr .output) =
      (RedundantGridTable.encode (neg (f 2))).reverse := ⟨rfl, rfl⟩

example {b : ℕ} {f : Fin 4 → Frac} (h : ∀ i, Bound b (f i)) :
    PaidCandidateMatrixAssembly.budget f ≤ 20000 * (8 * b + 13) ^ 2 +
      200 * (1 + 9 * (8 * b + 12)) ^ 2 + 20 * (1 + 8 * (8 * b + 12)) ^ 2 + 1 :=
  PaidCandidateMatrixAssembly.budget_bound h

example {b : ℕ} {f : Fin 4 → Frac} (h : ∀ i, Bound b (f i)) :
    (PaidCandidateMatrixAssembly.buffer f 8).length ≤ 8 * (8 * b + 12) :=
  PaidCandidateMatrixAssembly.buffer_length_bound h 8

-- The two bi and two ar copy stages read the same preserved source bank.
example : PaidCandidateMatrixAssembly.sourceSlot 2 = PaidCandidateMatrixAssembly.sourceSlot 4 ∧
    PaidCandidateMatrixAssembly.sourceSlot 1 = PaidCandidateMatrixAssembly.sourceSlot 7 := ⟨rfl, rfl⟩

-- Double negation cancels exact stored fields, including redundant zero.
example (x : Frac) : neg (neg x) = x := rfl
example : (neg (neg (ofInt 0))).num = (0, 0) := rfl
example : Fintype PaidCandidateMatrixAssembly.Slot := inferInstance
example : Fintype PaidCandidateMatrixAssembly.Label := inferInstance
example : Fintype PaidCandidateMatrixAssembly.Local := inferInstance
