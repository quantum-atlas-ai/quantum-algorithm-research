module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeCachedDataInput

/-! # A one-wire measurement reset followed by a paid gate -/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepMeasuredInput

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open QuantumAlgorithmResearch.LCHSNormalizedPreparation

/-- At outcome one, the real single-wire branch preserves the incoming
diagonal weight and pays for one reset X and one preparation gate. -/
theorem observed_one_pays_two_gates (U : Matrix (Reg 1) (Reg 1) ℂ) (X : Operator (2 ^ 1)) :
    let x : Reg 1 := fun _ => true
    let gates := (basisResetXWord (List.finRange 1) x ++ [U]).map Step.gate
    finiteWireResetPrepareBranch [U] x X =
      X (bitVecEquiv 1 x) (bitVecEquiv 1 x) • outerProduct (finitePreparedInput [U]) ∧
      GateCount gates = 2 ∧ QueryCount gates = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [finiteWireResetPrepare_eq]
    exact finiteBasisResetPrepare_branch _ _ _
  · exact finiteBasisResetPrepare_counts [U] (fun _ => true)

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepMeasuredInput
