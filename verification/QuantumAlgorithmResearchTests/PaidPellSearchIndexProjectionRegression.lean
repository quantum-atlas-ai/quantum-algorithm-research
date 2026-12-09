import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchIndexProjection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (x : PellSearchData.State) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellSearchIndexProjection.program
      (TM2.init PaidPellSearchIndexProjection.rawSlot
        (natBits x.threshold ++ (natBits x.index ++ (natBits x.first ++ natBits x.second))).reverse)
      ⟨none, default, Function.update (fun _ => []) PaidPellSearchIndexProjection.outputSlot (natBits x.index).reverse⟩
      (PaidPellSearchIndexProjection.budget x) := PaidPellSearchIndexProjection.source_exec x

example (x : PellSearchData.State) : PaidPellSearchIndexProjection.budget x ≤
    2000 * (1 + (PellSearchData.encode x).length) ^ 2 := PaidPellSearchIndexProjection.budget_bound x

-- The fixed machine reads four original fields, without supplied payloads,
-- tail words, index values or machine-execution premises.
example : ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ T i a b : ℕ, Runs M (natBits T ++ (natBits i ++ (natBits a ++ natBits b))) (natBits i)
      (coef * (1 + (natBits T ++ (natBits i ++ (natBits a ++ natBits b))).length) ^ 4)
      (coef * (1 + (natBits T ++ (natBits i ++ (natBits a ++ natBits b))).length) ^ 4) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidPellSearchIndexProjection.raw_index
  exact ⟨q, coef, M, hc, fun T i a b => hM ⟨T, i, a, b⟩⟩

example : ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ x : PellSearchData.State, Runs M (PellSearchData.encode x) (natBits x.index)
      (coef * (1 + (PellSearchData.encode x).length) ^ 2)
      (coef * (1 + (PellSearchData.encode x).length) ^ 2) := PaidPellSearchIndexProjection.raw_index_quadratic

-- The same actual projection consumes the real final search-state codec.
example : ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧ ∀ T : ℕ,
    Runs M (PellSearchData.encode ((PellSearchData.step^[T]) (PellSearchData.seed T)))
      (natBits (PellGateParameters.firstIndex T))
      (coef * (1 + (PellSearchData.encode ((PellSearchData.step^[T]) (PellSearchData.seed T))).length) ^ 4)
      (coef * (1 + (PellSearchData.encode ((PellSearchData.step^[T]) (PellSearchData.seed T))).length) ^ 4) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidPellSearchIndexProjection.raw_index
  refine ⟨q, coef, M, hc, ?_⟩
  intro T
  have h := hM ((PellSearchData.step^[T]) (PellSearchData.seed T))
  rw [PellSearchData.final_index] at h
  exact h

-- The unparsed a/b remainder is really drained, while output remains untouched.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidPellSearchIndexProjection.program 4
      ⟨some (.clear 3 0), default,
        PaidPellSearchIndexProjection.state [] [true, false, false] [] [] [false, true]⟩).map
      (fun c => (c.l, c.stk .reader, c.stk PaidPellSearchIndexProjection.outputSlot)) =
      some (some (.reset true), [], [false, true]) := rfl

example : PaidPellSearchIndexProjection.input ⟨0, 0, 0, 0⟩ = [false, false, false, false] := rfl
example : PaidPellSearchIndexProjection.finalState ⟨0, 0, 0, 0⟩ PaidPellSearchIndexProjection.outputSlot = [false] := rfl
example : Fintype PaidPellSearchIndexProjection.Slot := inferInstance
example : Fintype PaidPellSearchIndexProjection.Label := inferInstance
example : Fintype PaidPellSearchIndexProjection.Local := inferInstance
