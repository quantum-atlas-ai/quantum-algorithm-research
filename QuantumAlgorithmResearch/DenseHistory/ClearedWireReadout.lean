import QuantumAlgorithmResearch.DenseHistory.IntegerAccumulation
import QuantumAlgorithmResearch.DenseHistory.WireSequentialReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! One consumer combines tight budgets, the actual wire-reset execution,
integer accumulation/selection, and the original physical integral. Input record
storage and the full online controller remain separate space obligations. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def clearedTightChainEstimate {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℚ)
    (J : Fin (m+2)→ℚ) (T τ ε η : ℚ)
    (ω : Fin (tightGroupCount η) →
      Fin (tightGroupSize T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
      CachedRecord) : ℚ :=
  let h0 := h (centerSite q)
  let l := J q.castSucc
  let r := J q.succ
  let Δ := localFieldGap h0 l r
  clearedLocalEstimate h0 l r T Δ τ (tightGroupSize T Δ τ ε) (tightMedianRadius η) ω

theorem cleared_tight_chain_eq {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℚ)
    (J : Fin (m+2)→ℚ) (T τ ε η : ℚ)
    (ω : Fin (tightGroupCount η) →
      Fin (tightGroupSize T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
      CachedRecord) :
    clearedTightChainEstimate q h J T τ ε η ω=tightChainEstimate q h J T τ ε η ω := by
  exact cleared_local_estimate_eq _ _ _ _ _ _ _ _ ω
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

theorem cleared_wire_chain_epsilon {m : ℕ} (q : Fin (m+1))
    (h : Fin (m+3)→ℚ) (J : Fin (m+2)→ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (B : Operator (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket (chainWireZero q))=trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)=true)
    (hε : 0<ε) (hη : 0<η)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ (ε:ℝ)/(16*(min |(T:ℝ)|
      (1/(localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ):ℝ))+(ε:ℝ)/4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ (ε/8) ε) → CachedRecord =>
        (ε:ℝ) < |(clearedTightChainEstimate q h J T (ε/8) ε η ω:ℝ)-
          chainIntegral q (fun i=>(h i:ℝ)) (fun e=>(J e:ℝ)) ψ (T:ℝ)|),
      chainWirePauliMass q B (tightGroupSize T Δ (ε/8) ε) (tightGroupCount η) ω A) ≤ (η:ℝ) := by
  simpa only [cleared_tight_chain_eq] using
    wire_chain_sequential_epsilon q h J ψ φ hψ hφ B hB hprepare A hA T ε η hcheck hε hη hfidelity

/-- The same actual L/M and table used by the epsilon consumer pay every
wire reset, preparation, observation, integer score and accumulator addition.
This combines operation/operand bounds; it is not a primitive bit-time or a
whole-controller input-storage bound. -/
theorem cleared_wire_chain_resources {m : ℕ} (q : Fin (m+1))
    (h : Fin (m+3)→ℚ) (J : Fin (m+2)→ℚ) (T τ ε η : ℚ)
    (ω : Fin (tightGroupCount η) →
      Fin (tightGroupSize T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) → CachedRecord)
    (κ : Fin (tightGroupCount η * tightGroupSize T
        (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
      Fin (observedLeafCount (wireResetProgram (m+4)))) :
    let h0 := h (centerSite q)
    let l := J q.castSucc
    let r := J q.succ
    let Δ := localFieldGap h0 l r
    let L := tightGroupSize T Δ τ ε
    let M := tightGroupCount η
    let t := buildClearedLocalTable h0 l r T Δ τ
    wireResetHiddenMeasurements (m+4) (M*L) κ=M*L*(m+4) ∧
    wireResetHiddenGates (m+4) (M*L) κ≤M*L*(m+4) ∧
    wireResetHiddenQueries (m+4) (M*L) κ=0 ∧
    (sequentialTrialProgram (M*L)).count .prepare=M*L ∧
    (sequentialTrialProgram (M*L)).count .observe=M*L ∧
    (integerGroups t L M ω).reads=M*L ∧
    (integerGroups t L M ω).scoreAdds=M*L ∧
    (integerGroups t L M ω).accumulatorAdds=M*L ∧
    (integerGroupSelection t L (tightMedianRadius η) ω).2≤10000*M ∧
    (clearedTightChainEstimate q h J T τ ε η ω).den.size≤L.size+coefficientOutputBits τ+1 ∧
    (clearedTightChainEstimate q h J T τ ε η ω).num.natAbs.size≤(clearedMagnitude t).size+L.size+2 := by
  let h0 := h (centerSite q)
  let l := J q.castSucc
  let r := J q.succ
  let Δ := localFieldGap h0 l r
  let L := tightGroupSize T Δ τ ε
  let M := tightGroupCount η
  let t := buildClearedLocalTable h0 l r T Δ τ
  have hL : 0<L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨hm,hg,hq,hb,ho⟩ := wire_sequential_reset_counts (m+4) (M*L) κ
  have hi := integer_groups_spec t L M ω
  exact ⟨hm,hg,hq,hb,ho,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,
    integer_selection_comparisons t L (tightMedianRadius η) ω,
    cleared_estimate_den_size h0 l r T Δ τ L (tightMedianRadius η) ω hL,
    cleared_estimate_num_size h0 l r T Δ τ L (tightMedianRadius η) ω hL⟩

end QuantumAlgorithmResearch.DenseHistory
