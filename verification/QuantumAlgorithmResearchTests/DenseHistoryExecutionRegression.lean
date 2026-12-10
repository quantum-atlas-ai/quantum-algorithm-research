import QuantumAlgorithmResearch.DenseHistory.ExecutableReadout
import QuantumAlgorithmResearch.DenseHistory.SequentialReadout
import QuantumAlgorithmResearch.DenseHistory.IntegerPhase
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
import QuantumAlgorithmResearch.DenseHistory.IntegerReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false

open QuantumAlgorithmResearch.DenseHistory
open scoped ComplexOrder

example : checkLocalFieldGap 3 1 1 = true := by decide +kernel
example : localFieldGap 3 1 1 = 1 := by decide +kernel
example : checkLocalFieldGap 2 1 1 = false := by decide +kernel
example : readoutGroupCount (1/10) = 41 := by decide +kernel

example : integerTaylor 1 8 4 = (127/128, 383/3072) := by decide +kernel
example : integerTaylor (-1) 8 4 = (127/128, -383/3072) := by decide +kernel
example : integerTaylor 7 0 0 = (0,0) := by decide +kernel
example : integerDyadicSquare 2 (0,1) = (-1,0) := by decide +kernel
example : integerPhase 7 4 0 = (0,0) := by decide +kernel
example : integerPhase 0 0 2 = (4,0) := by decide +kernel
example : integerAutomaticPhase (1/8) 4 = (507/512,121/1024) := by decide +kernel
example : integerAutomaticIsingCoeff 0 (-1/3) 1 1 = (-3/8,0) := by decide +kernel
example : integerAutomaticIsingCoeff 1 (1/8) 1 (1/8) = (7/64,1/64) := by decide +kernel
example : integerAutomaticIsingCoeff (-1) (1/8) 1 1 = (1/8,-1/8) := by decide +kernel
example : readIntegerLocalTable (buildIntegerLocalTable 3 1 1 (1/8) 1 (1/8)) (true,true) =
    (7/64,1/64) := by
  have hc : integerAutomaticIsingCoeff 1 (1/8) 1 (1/8) = (7/64,1/64) := by decide +kernel
  norm_num [readIntegerLocalTable,buildIntegerLocalTable]
  exact hc

example (F : ℕ) (z : ℤ×ℤ) (n : ℕ) :
    let t := integerDyadicSquaresCounted F z n
    t.value=integerDyadicSquares F z n ∧ t.steps=n ∧ t.multiplies=3*n ∧
    t.adds=n ∧ t.subtracts=n ∧ t.divides=2*n :=
  integer_dyadic_squares_counted F z n

example (θ : ℚ) (r n : ℕ) (hn : n≤phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p) (integerHornerRound (2^p)
      (integerTaylorRecord θ.num (θ.den*2^(phaseScale θ)) p)) n
    z.1.natAbs.size≤p+2 ∧ z.2.natAbs.size≤p+2 :=
  integer_phase_prefix_size_bound θ r n hn

example (θ : ℚ) (r n : ℕ) (hn : n≤phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p) (integerHornerRound (2^p)
      (integerTaylorRecord θ.num (θ.den*2^(phaseScale θ)) p)) n
    (z.1*z.1).natAbs.size≤2*p+4 ∧ (z.2*z.2).natAbs.size≤2*p+4 ∧
    (z.1*z.2).natAbs.size≤2*p+4 ∧ (z.1*z.1-z.2*z.2).natAbs.size≤2*p+4 ∧
    (z.1*z.2+z.1*z.2).natAbs.size≤2*p+4 :=
  integer_phase_square_size_bound θ r n hn

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (z : Bool) (s : S) :
    relabelGate (Equiv.prodAssoc Bool S E).symm (Projector (trialDataEvent z s)) =
      TensorGate (Projector {(z,s)}) (1 : Matrix E E ℂ) :=
  trial_data_projector_environment z s

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) (o : Bool×(Bool×S)) :
    instrumentProb localPauliTrialInstrument (outerProduct (trialInput φ)) o =
      (localPauliLaw φ hφ).prob o := local_pauli_trial_probability φ hφ o

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (o : Bool×(Bool×S)) :
    ((observedLeaf 1 localPauliTrial (trialOutcomeEquiv (E:=E) o)).toTrace (trialInput φ)).state =
      trialBranchState φ o := local_pauli_trial_leaf_state φ o

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (o : Bool×(Bool×S)) :
    let l := observedLeaf 1 (localPauliTrial (S:=S) (E:=E)) (trialOutcomeEquiv o)
    l.accepted=true ∧ l.queries=0 ∧ l.gates=2+(if o.1 then 1 else 0) ∧ l.measurements=2 ∧
    l.outcomes=[(2,(boolEquivFin2 o.1).val),(Fintype.card (Bool×S),(trialLocalEquiv o.2).val)] :=
  local_pauli_trial_leaf_counts o

example (N : ℕ) :
    (sequentialTrialProgram N).count .reset=N ∧ (sequentialTrialProgram N).count .prepare=N ∧
    (sequentialTrialProgram N).count .observe=N ∧ (sequentialTrialProgram N).length=3*N :=
  sequential_program_counts N

example {S : Type*} [Fintype S] [DecidableEq S] (p : FinDist (Bool×(Bool×S)))
    (table : S→GaussianRat) (L r : ℕ) (ω : Fin (2*r+1)→Fin L→Bool×(Bool×S)) :
    ((rationalPauliMedian table L r ω).1:ℝ) =
        p.medianOfMeans (pauliScore (fun s=>((table s).1:ℝ)) (fun s=>((table s).2:ℝ))) ω ∧
    (rationalPauliMedian table L r ω).2≤10000*(2*r+1) :=
  ⟨rational_pauli_median_eq_real p table L r ω,rational_pauli_median_comparisons table L r ω⟩

example (T Δ τ ε : ℚ) (hΔ : 0<Δ) (hτ : 0≤τ) (hε : 0<ε) :
    0<readoutGroupSize Δ τ ε ∧
    8*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2 ≤
      (readoutGroupSize Δ τ ε:ℝ)*((ε:ℝ)/2)^2 :=
  readout_group_size_valid T Δ τ ε hΔ hτ hε

example (h l r : ℚ) :
    checkLocalFieldGap h l r=true ↔ ∀s,rationalNeighborField h l r s≠0 :=
  check_local_field_gap_spec h l r

example : integerPhase (1/8) (phaseScale (1/8)) (phasePrecision (1/8) 4) = (1014,121) := by
  decide +kernel

example (θ : ℚ) (k p : ℕ) :
    integerDyadicValue p (integerPhase θ k p) = rationalPhaseApprox θ k p :=
  integer_phase_eq θ k p

example (θ : ℚ) (r : ℕ) :
    ‖gaussianRatComplex (integerDyadicValue (phasePrecision θ r)
        (integerPhase θ (phaseScale θ) (phasePrecision θ r))) -
      Complex.exp (Complex.I*(θ:ℂ))‖ ≤ 1/(2:ℝ)^r :=
  integer_phase_automatic_error θ r

example (N : ℤ) (D d m : ℕ) (hD : 0<D) (hd : 0<d) (hscale : 2*N.natAbs ≤ D) :
    let z := integerHornerTail N D d m
    let W := (m+1)*(D.size+(d+m).size)+2
    z.den = D^m*d.ascFactorial m ∧ z.steps=m ∧ z.natMultiplies=2*m ∧
    z.intMultiplies=2*m ∧ z.intSubtracts=m ∧ z.re.natAbs.size ≤ W ∧
    z.im.natAbs.size ≤ W ∧ z.den.size ≤ W := by
  exact ⟨integer_horner_den N D d m, (integer_horner_counts N D d m).1,
    (integer_horner_counts N D d m).2.1, (integer_horner_counts N D d m).2.2.1,
    (integer_horner_counts N D d m).2.2.2,
    integer_horner_size_bound N D d m hD hd hscale⟩

example (N : ℤ) (D p : ℕ) (hD : 0<D) :
    integerTaylor N D p = rationalPhaseTaylor ((N:ℚ)/(D:ℚ)) p :=
  integer_taylor_eq N D p hD

example (η : ℚ) (hη : 0<η) :
    0<readoutGroupCount η ∧
    (3:ℝ)^(readoutGroupCount η/2)/(2:ℝ)^(readoutGroupCount η) ≤ (η:ℝ) :=
  readout_group_count_valid η hη

example {D R : ℕ} (zero : Fin D)
    (σ : Matrix (Fin D×Fin R) (Fin D×Fin R) ℂ) :
    tensorLeft (resetMap zero) σ =
      TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)) (Matrix.traceLeft σ) :=
  reset_reference_eq zero σ

example {D : ℕ} {O : Type*} [Fintype O] [DecidableEq O]
    (zero : Fin D) (B : Operator D) (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (I : Instrument O D D) (N : ℕ) (ω : Fin N→O) (A : Operator D)
    (hA : IsDensityOperator A) :
    (Matrix.trace (sequentialTrialBranch zero B I N ω A)).re =
      ∏ i, instrumentProb I (preparedDensity zero B) (ω i) :=
  sequential_trial_probability_product zero B hB I N ω A hA

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S×E→ℝ) (field : S→ℚ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace S E)))
    (B : Operator (Fintype.card (TrialSpace S E)))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace S E))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero)=trialInput φ)
    (A : Operator (Fintype.card (TrialSpace S E))) (hA : IsDensityOperator A)
    (T Δ τ ε η : ℚ) (δ : ℝ) (hΔ : 0<Δ) (hτ : 0<τ) (hε : 0<ε) (hη : 0<η)
    (hgap : ∀s,Δ≤|field s|) (hδ : 0≤δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2)≤δ) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool×(Bool×S) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s => automaticIsingCoeff (field s) T Δ τ)
              (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω).1:ℝ)-
            isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ τ ε) (readoutGroupCount η) ω A)≤(η:ℝ) :=
  sequential_computed_ising_readout_error base field ψ φ hψ hφ zero B hB hprepare A hA
    T Δ τ ε η δ hΔ hτ hε hη hgap hδ hfidelity

example {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℚ) (J : Fin (m+2)→ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q))))
    (B : Operator (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero)=trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T τ ε η : ℚ) (δ : ℝ)
    (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)=true)
    (hτ : 0<τ) (hε : 0<ε) (hη : 0<η) (hδ : 0≤δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2)≤δ) :
    let h0 := h (centerSite q)
    let l := J q.castSucc
    let r := J q.succ
    let Δ := localFieldGap h0 l r
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool×(Bool×(Bool×Bool)) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s => automaticIsingCoeff (rationalNeighborField h0 l r s)
                T Δ τ) (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω).1:ℝ)-
            chainIntegral q (fun i => (h i:ℝ)) (fun e => (J e:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ τ ε) (readoutGroupCount η) ω A)≤(η:ℝ) :=
  sequential_checked_chain_readout_error q h J ψ φ hψ hφ zero B hB hprepare A hA
    T τ ε η δ hcheck hτ hε hη hδ hfidelity

example {m : ℕ} (q : Fin (m+1))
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
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool × (Bool × (Bool × Bool)) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |(integerChainEstimate q h J T τ ε η ω:ℝ) -
            chainIntegral q (fun i => (h i:ℝ)) (fun e => (J e:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ τ ε) (readoutGroupCount η) ω A) ≤ (η:ℝ) :=
  integer_sequential_chain_readout_error q h J ψ φ hψ hφ zero B hB hprepare A hA
    T τ ε η δ hcheck hτ hε hη hδ hfidelity

example {m : ℕ} (q : Fin (m+1)) :
    Fintype.card (TrialSpace (Bool×Bool) (ChainEnv q))=2^(m+4) := chain_trial_dimension q

example {m : ℕ} (q : Fin (m+1))
    (h : Fin (m+3) → ℚ) (J : Fin (m+2) → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) = true)
    (hε : 0 < ε) (hη : 0 < η)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤
      (ε:ℝ)/(16*(min |(T:ℝ)|
        (1/(localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ):ℝ))+(ε:ℝ)/4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ (ε/8) ε) →
          Bool × (Bool × (Bool × Bool)) =>
        (ε:ℝ) < |(integerChainEstimate q h J T (ε/8) ε η ω:ℝ) -
          chainIntegral q (fun i => (h i:ℝ)) (fun e => (J e:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ (ε/8) ε) (readoutGroupCount η) ω A) ≤ (η:ℝ) :=
  integer_sequential_chain_epsilon q h J ψ φ hψ hφ zero B hB hprepare A hA
    T ε η hcheck hε hη hfidelity
