import QuantumAlgorithmResearch.DenseHistory.ClearedWireReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open QuantumAlgorithmResearch.DenseHistory
open scoped Matrix ComplexOrder

example {O : Type*} [Fintype O] [DecidableEq O] (n : ℕ) (B : Operator (2^n))
    (I : Instrument O (2^n) (2^n)) (program : List SequentialTrialInstruction) (records : List O) :
    executeWireSequentialTrial n B I program records =
      executeSequentialTrial (wireResetZero n) B I program records :=
  execute_wire_sequential_eq n B I program records
example {O : Type*} [Fintype O] [DecidableEq O] (n : ℕ) (B : Operator (2^n))
    (hB : B∈Matrix.unitaryGroup (Fin (2^n)) ℂ) (I : Instrument O (2^n) (2^n))
    (N : ℕ) (ω : Fin N→O) (A : Operator (2^n)) (hA : IsDensityOperator A) :
    (Matrix.trace (wireSequentialBranch n B I N ω A)).re =
      ∏i,instrumentProb I (preparedDensity (wireResetZero n) B) (ω i) :=
  wire_sequential_probability_product n B hB I N ω A hA
example {m : ℕ} (q : Fin (m+1)) (i : Fin (2^(m+4))) :
    (chainWireDimEquiv q i).val=i.val := chain_wire_dim_value q i
example {m : ℕ} (q : Fin (m+1)) (R : ℕ)
    (σ : Matrix (Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))×Fin R)
      (Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))×Fin R) ℂ) :
    tensorLeft (chainWireResetMap q) σ =
      TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket (chainWireZero q))) (Matrix.traceLeft σ) :=
  chain_wire_reset_reference q R σ

example {m : ℕ} (q : Fin (m + 1))
    (h : Fin (m + 3) → ℚ) (J : Fin (m + 2) → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m + 3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket (chainWireZero q)) = trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) = true)
    (hε : 0 < ε) (hη : 0 < η)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤ (ε : ℝ) /
      (16 * (min |(T : ℝ)|
        (1 / (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) : ℝ)) + (ε : ℝ) / 4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ (ε / 8) ε) →
          Bool × (Bool × (Bool × Bool)) =>
        (ε : ℝ) < |(tightChainEstimate q h J T (ε / 8) ε η ω : ℝ) -
          chainIntegral q (fun i => (h i : ℝ)) (fun e => (J e : ℝ)) ψ (T : ℝ)|),
      chainWirePauliMass q B (tightGroupSize T Δ (ε / 8) ε) (tightGroupCount η) ω A) ≤ (η : ℝ) :=
  wire_chain_sequential_epsilon q h J ψ φ hψ hφ B hB hprepare A hA T ε η hcheck hε hη hfidelity

example {m : ℕ} (q : Fin (m+1))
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
      chainWirePauliMass q B (tightGroupSize T Δ (ε/8) ε) (tightGroupCount η) ω A) ≤ (η:ℝ) :=
  cleared_wire_chain_epsilon q h J ψ φ hψ hφ B hB hprepare A hA T ε η hcheck hε hη hfidelity

example {m : ℕ} (q : Fin (m+1))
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
    (clearedTightChainEstimate q h J T τ ε η ω).num.natAbs.size≤(clearedMagnitude t).size+L.size+2 :=
  cleared_wire_chain_resources q h J T τ ε η ω κ
