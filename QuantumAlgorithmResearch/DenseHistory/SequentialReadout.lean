import QuantumAlgorithmResearch.DenseHistory.ObservedPauliTrial
import QuantumAlgorithmResearch.DenseHistory.SequentialTrials
import QuantumAlgorithmResearch.DenseHistory.ExecutableReadout
import QuantumAlgorithmResearch.DenseHistory.ChainReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The actual sequential reset/prepare/local-observation program estimates
the original integral using computed rational coefficients and sample budgets.
Its weights are derived from physical branch maps, rather than defined to be
an independent product law. Preparation B is a separately charged call in every
trial. Elementary reset implementation and all primitive bit costs remain
separate obligations. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped ComplexOrder

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

def groupedTrialRecords {O : Type*} (L M : ℕ) (ω : Fin M → Fin L → O)
    (i : Fin (M*L)) : O :=
  let p : Fin M × Fin L := finProdFinEquiv.symm i
  ω p.1 p.2

noncomputable def sequentialPauliMass
    (zero : Fin (Fintype.card (TrialSpace S E)))
    (B : Operator (Fintype.card (TrialSpace S E))) (L M : ℕ)
    (ω : Fin M → Fin L → Bool × (Bool × S))
    (A : Operator (Fintype.card (TrialSpace S E))) : ℝ :=
  (Matrix.trace (sequentialTrialBranch zero B localPauliTrialInstrument (M*L)
    (groupedTrialRecords L M ω) A)).re

omit [DecidableEq S] [DecidableEq E] in
/-- The real preparation invocation produces the coin-zero data frame. -/
private theorem readout_prepared_density
    (zero : Fin (Fintype.card (TrialSpace S E)))
    (B : Operator (Fintype.card (TrialSpace S E))) (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E))
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput φ) :
    preparedDensity zero B = outerProduct (trialInput φ) := by
  unfold preparedDensity
  rw [conjBranch_outerProduct]
  exact congrArg outerProduct hprepare

theorem sequential_pauli_grouped_mass
    (zero : Fin (Fintype.card (TrialSpace S E)))
    (B : Operator (Fintype.card (TrialSpace S E)))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace S E))) ℂ)
    (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput φ)
    (L M : ℕ) (ω : Fin M → Fin L → Bool × (Bool × S))
    (A : Operator (Fintype.card (TrialSpace S E))) (hA : IsDensityOperator A) :
    sequentialPauliMass zero B L M ω A = ∏ i, (localPauliLaw φ hφ).probOf (ω i) := by
  unfold sequentialPauliMass
  rw [sequential_trial_probability_product zero B hB _ _ _ A hA,
    readout_prepared_density zero B φ hprepare]
  simp_rw [local_pauli_trial_probability φ hφ]
  unfold groupedTrialRecords Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf
  rw [finProdFinEquiv.symm.prod_comp
    (fun p : Fin M × Fin L => (localPauliLaw φ hφ).prob (ω p.1 p.2)),
    Fintype.prod_prod_type]

/-- The failure weights are the actual sequential physical execution; all
coefficient and sample parameters are computed from rational inputs. -/
theorem sequential_computed_ising_readout_error (base : S × E → ℝ) (field : S → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace S E)))
    (B : Operator (Fintype.card (TrialSpace S E)))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace S E))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput φ)
    (A : Operator (Fintype.card (TrialSpace S E))) (hA : IsDensityOperator A)
    (T Δ τ ε η : ℚ) (δ : ℝ) (hΔ : 0 < Δ) (hτ : 0 < τ) (hε : 0 < ε) (hη : 0 < η)
    (hgap : ∀ s, Δ ≤ |field s|) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool × (Bool × S) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s => automaticIsingCoeff (field s) T Δ τ)
              (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω).1:ℝ) -
            isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ τ ε) (readoutGroupCount η) ω A) ≤ (η:ℝ) := by
  simp_rw [sequential_pauli_grouped_mass zero B hB φ hφ hprepare _ _ _ A hA]
  exact computed_ising_readout_error base field ψ φ hψ hφ T Δ τ ε η δ
    hΔ hτ hε hη hgap hδ hfidelity

/-- The actual sequential program estimates the integral of the original
full-chain evolution at any internal site. Its four-field gap is checked from
the input rationals; the far-away energy and entangled environment are retained
in the physical target, and are not evaluated by the estimator. -/
theorem sequential_checked_chain_readout_error {m : ℕ} (q : Fin (m+1))
    (h : Fin (m+3) → ℚ) (J : Fin (m+2) → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T τ ε η : ℚ) (δ : ℝ)
    (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) = true)
    (hτ : 0 < τ) (hε : 0 < ε) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ) :
    let h0 := h (centerSite q)
    let l := J q.castSucc
    let r := J q.succ
    let Δ := localFieldGap h0 l r
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool × (Bool × (Bool × Bool)) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s => automaticIsingCoeff (rationalNeighborField h0 l r s)
                T Δ τ) (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω).1:ℝ) -
            chainIntegral q (fun i => (h i:ℝ)) (fun e => (J e:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ τ ε) (readoutGroupCount η) ω A) ≤ (η:ℝ) := by
  dsimp only
  rw [chain_readout_integral]
  have hΔ : 0 < localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) :=
    of_decide_eq_true hcheck
  have hf : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner (relabelState (chainRegroup q) ψ)
      (relabelState (chainRegroup q) φ)‖^2) ≤ δ := by
    simpa only [inner_relabelState] using hfidelity
  simpa only [rational_neighbor_field_cast] using
    sequential_computed_ising_readout_error
      (chainBase q (fun i => (h i:ℝ)) (fun e => (J e:ℝ)))
      (rationalNeighborField (h (centerSite q)) (J q.castSucc) (J q.succ))
      (relabelState (chainRegroup q) ψ) (relabelState (chainRegroup q) φ)
      (normalized_relabelState (chainRegroup q) hψ) (normalized_relabelState (chainRegroup q) hφ)
      zero B hB hprepare A hA T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ))
      τ ε η δ hΔ hτ hε hη
      (local_field_gap_bound (h (centerSite q)) (J q.castSucc) (J q.succ)) hδ hf

end QuantumAlgorithmResearch.DenseHistory
