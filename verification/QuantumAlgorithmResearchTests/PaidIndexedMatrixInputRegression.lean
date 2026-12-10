import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedMatrixInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Actual parameter generation is internal; only the original four words enter.
example : ∃ (states H c Cpar coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
    0<H ∧ 0<c ∧ 0<Cpar ∧ 0<coef ∧ ∀ k r s t : ℕ,
      Runs M (natBits k ++ (natBits r ++ (natBits s ++ natBits t)))
        (natBits (PellGateParameters.denominator k) ++
          (natBits r ++ (natBits s ++ (natBits t ++ natBits (PellGridTable.tablePrecision k)))))
        (coef*PaidIndexedMatrixInput.sizeBudget H c Cpar k r s t)
        (coef*PaidIndexedMatrixInput.sizeBudget H c Cpar k r s t) :=
  PaidIndexedMatrixInput.raw_input

-- The source starts with one raw bank; q, d and all work banks are absent.
example {q : ℕ} (k r s t : ℕ) : (PaidIndexedMatrixInput.initial (q:=q) k r s t).stk =
    Function.update (fun _ => []) PaidIndexedMatrixInput.rawSlot
      (natBits k ++ (natBits r ++ (natBits s ++ natBits t))).reverse := rfl

-- The retained original suffix and two actual parameter fields remain honest
-- source residues. The raw compiler performs their physical cleanup.
example (k r s t : ℕ) : PaidIndexedMatrixInput.finalState k r s t .tail =
    (natBits r ++ (natBits s ++ natBits t)).reverse := rfl
example (k r s t : ℕ) : PaidIndexedMatrixInput.finalState k r s t .quotient =
    (natBits (PellGateParameters.denominator k)).reverse := rfl
example (k r s t : ℕ) : PaidIndexedMatrixInput.finalState k r s t .precision =
    (natBits (PellGridTable.tablePrecision k)).reverse := rfl
example (k r s t : ℕ) : PaidIndexedMatrixInput.finalState k r s t .index = [] := rfl
example (k r s t : ℕ) : PaidIndexedMatrixInput.finalState k r s t PaidIndexedMatrixInput.outputSlot =
    (natBits (PellGateParameters.denominator k) ++
      (natBits r ++ (natBits s ++ (natBits t ++ natBits (PellGridTable.tablePrecision k))))).reverse := rfl

example (H c Cpar k r s t : ℕ) :
    PaidResidualCompiler.rawBudget (K:=PaidIndexedMatrixInput.Slot)
      (PaidIndexedMatrixInput.input k r s t) (PaidIndexedMatrixInput.prepared k r s t)
      (PaidIndexedMatrixInput.budget H c Cpar k r s t) ≤
    PaidIndexedMatrixInput.sizeBudget H c Cpar k r s t :=
  PaidIndexedMatrixInput.rawBudget_bound H c Cpar k r s t

example : PellGridTable.tablePrecision 0 = 15 := by decide
example : PaidIndexedMatrixInput.prepared 0 0 0 0 =
    natBits 1 ++ (natBits 0 ++ (natBits 0 ++ (natBits 0 ++ natBits 15))) := rfl
example : Fintype PaidIndexedMatrixInput.Slot := inferInstance
example (q : ℕ) : Fintype (PaidIndexedMatrixInput.Label q) := inferInstance
example : Fintype PaidIndexedMatrixInput.Local := inferInstance
