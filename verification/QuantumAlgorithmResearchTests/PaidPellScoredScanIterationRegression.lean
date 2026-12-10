import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanIteration
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One fixed actual loop machine, rather than a target-dependent family of
-- loop machines; runtime count and prepared state remain explicit here.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB coef : ℕ)
    (L : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<CB ∧ 0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) (m : ℕ),
    Runs L (natBits m++framed (PellScoredScanState.encode k A s))
      (PellScoredScanState.encode k A (((PellScoredScanState.step k A)^[m]) s))
      (coef*PaidPellScoredScanIteration.sizeBudget P CU CB (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k) m)
      (coef*PaidPellScoredScanIteration.sizeBudget P CU CB (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k) m) := PaidPellScoredScanIteration.raw_loop

-- The original full enumeration and strict earlier-index ties are consumed by
-- the actual counted loop, returning the original selected record.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB coef : ℕ)
    (L : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<CB ∧ 0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix),
    Runs L (natBits (2*(PellGateParameters.denominator k)^3)++
        framed (PellScoredScanState.encode k A (PellScoredScanState.initial k)))
      (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
      (coef*PaidPellScoredScanIteration.sizeBudget P CU CB
        (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length
        (PellGateParameters.denominator k) (2*(PellGateParameters.denominator k)^3))
      (coef*PaidPellScoredScanIteration.sizeBudget P CU CB
        (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length
        (PellGateParameters.denominator k) (2*(PellGateParameters.denominator k)^3)) :=
  PaidPellScoredScanIteration.raw_initial_scan

example (P : PaidScoredRecordUpdate.Constants) (CU CB : ℕ) (k : ℕ) (A : MatrixCodec.Matrix)
    (s : PellScoredScanState.State k) (m : ℕ) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PaidPellScoredScanIteration.encode PaidPellScoredScanIteration.step
      (PaidPellScoredScanIteration.work P CU CB) m (PaidPellScoredScanIteration.item k A s) ≤
      PaidPellScoredScanIteration.budgetBase P CU CB (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k) m :=
  PaidPellScoredScanIteration.budgetBase_bound P CU CB k A s m
