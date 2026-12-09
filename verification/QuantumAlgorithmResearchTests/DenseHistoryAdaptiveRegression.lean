import QuantumAlgorithmResearch.DenseHistory.TightBudgets
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open QuantumAlgorithmResearch.DenseHistory
open scoped ComplexOrder

example : tightGroupCount (99/100)=17 := by decide +kernel
example : readoutGroupCount (99/100)=65 := by decide +kernel
example : tightGroupCount (((2:ℚ)^32-1)/(2:ℚ)^32)=25 := by decide +kernel
example : tightGroupSize 0 1 (1/8) 1=2 := by decide +kernel
example : tightGroupSize (-1/8) 1 (1/8) 1=5 := by decide +kernel
example : readoutGroupSize 1 (1/8) 1=50 := by decide +kernel

example (η : ℚ) (hη : 0<η) : 1/(2:ℚ)^(failureBits η)≤η := failure_bits_valid η hη
example (η : ℚ) (hη : 0<η) (k : ℕ) (hk : 1/(2:ℚ)^k≤η) :
    tightGroupCount η≤8*k+17 := by
  have h := failure_bits_of_dyadic_lower η hη k hk
  simp only [tightGroupCount,tightMedianRadius]
  omega
example (T Δ τ ε : ℚ) :
    (tightGroupSize T Δ τ ε:ℚ)≤1+32*(min |T| (1/Δ)+2*τ)^2/ε^2 :=
  tight_group_size_upper T Δ τ ε
example (T Δ τ ε : ℚ) (hΔ : 0<Δ) (hτ : 0≤τ) (hε : 0<ε) :
    0<tightGroupSize T Δ τ ε ∧
    8*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2≤
      (tightGroupSize T Δ τ ε:ℝ)*((ε:ℝ)/2)^2 :=
  tight_group_size_valid T Δ τ ε hΔ hτ hε
example (η : ℚ) (hη : 0<η) :
    0<tightGroupCount η ∧
    (3:ℝ)^(tightGroupCount η/2)/(2:ℝ)^(tightGroupCount η)≤(η:ℝ) :=
  tight_group_count_valid η hη

example {m : ℕ} (q : Fin (m+1))
    (h : Fin (m+3)→ℚ) (J : Fin (m+2)→ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q))))
    (B : Operator (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero)=trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)=true)
    (hε : 0<ε) (hη : 0<η)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ (ε:ℝ)/(16*(min |(T:ℝ)|
      (1/(localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ):ℝ))+(ε:ℝ)/4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ (ε/8) ε) → Bool×(Bool×(Bool×Bool)) =>
        (ε:ℝ) < |(tightChainEstimate q h J T (ε/8) ε η ω:ℝ)-
          chainIntegral q (fun i=>(h i:ℝ)) (fun e=>(J e:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (tightGroupSize T Δ (ε/8) ε) (tightGroupCount η) ω A) ≤ (η:ℝ) :=
  tight_sequential_chain_epsilon q h J ψ φ hψ hφ zero B hB hprepare A hA T ε η hcheck hε hη hfidelity
