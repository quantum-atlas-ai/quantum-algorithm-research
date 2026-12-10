import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
import QuantumAlgorithmResearch.DenseHistory.SequentialReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Integer Horner and dyadic squaring actually generate the coefficient table.
The four values are stored before processing records; lookup performs no phase
generation. The physical execution weights are the existing sequential program.
Final rational division, accumulation and primitive bit costs remain separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def integerAutomaticPhase (θ : ℚ) (r : ℕ) : GaussianRat :=
  integerDyadicValue (phasePrecision θ r) (integerPhase θ (phaseScale θ) (phasePrecision θ r))

theorem integer_automatic_phase_eq (θ : ℚ) (r : ℕ) :
    integerAutomaticPhase θ r = automaticPhase θ r := integer_phase_eq θ _ _

def integerAutomaticIsingCoeff (b T Δ τ : ℚ) : GaussianRat :=
  let r := coefficientPhaseBits Δ τ
  let q := coefficientOutputBits τ
  if b=0 then (dyadicFloor q T,0) else
    let z := integerAutomaticPhase (2*b*T) r
    (dyadicFloor q (z.2/(2*b)),dyadicFloor q ((1-z.1)/(2*b)))

theorem integer_automatic_ising_coeff_eq (b T Δ τ : ℚ) :
    integerAutomaticIsingCoeff b T Δ τ = automaticIsingCoeff b T Δ τ := by
  simp only [integerAutomaticIsingCoeff, automaticIsingCoeff, digitalIsingCoeff,
    integer_automatic_phase_eq]

structure IntegerLocalTable where
  ff : GaussianRat
  ft : GaussianRat
  tf : GaussianRat
  tt : GaussianRat
  deriving Repr

/-- Four generated values are materialized, rather than recomputed in lookup. -/
def buildIntegerLocalTable (h l r T Δ τ : ℚ) : IntegerLocalTable :=
  let ff := integerAutomaticIsingCoeff (h+l+r) T Δ τ
  let ft := integerAutomaticIsingCoeff (h+l-r) T Δ τ
  let tf := integerAutomaticIsingCoeff (h-l+r) T Δ τ
  let tt := integerAutomaticIsingCoeff (h-l-r) T Δ τ
  ⟨ff,ft,tf,tt⟩

def readIntegerLocalTable (table : IntegerLocalTable) : Bool × Bool → GaussianRat
  | (false,false) => table.ff
  | (false,true) => table.ft
  | (true,false) => table.tf
  | (true,true) => table.tt

theorem integer_local_table_eq (h l r T Δ τ : ℚ) (s : Bool × Bool) :
    readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ) s =
      automaticIsingCoeff (rationalNeighborField h l r s) T Δ τ := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [readIntegerLocalTable,buildIntegerLocalTable,rationalNeighborField,
      integer_automatic_ising_coeff_eq,sub_eq_add_neg]

def integerChainTable {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3) → ℚ)
    (J : Fin (m+2) → ℚ) (T τ : ℚ) : IntegerLocalTable :=
  let h0 := h (centerSite q)
  let l := J q.castSucc
  let r := J q.succ
  buildIntegerLocalTable h0 l r T (localFieldGap h0 l r) τ

def integerChainEstimate {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3) → ℚ)
    (J : Fin (m+2) → ℚ) (T τ ε η : ℚ)
    (ω : Fin (readoutGroupCount η) →
      Fin (readoutGroupSize (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
      Bool × (Bool × (Bool × Bool))) : ℚ :=
  let table := integerChainTable q h J T τ
  (rationalPauliMedian (readIntegerLocalTable table)
    (readoutGroupSize (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε)
    (readoutMedianRadius η) ω).1

/-- Computed cached integer coefficients, rational output, physical sequential
branch probabilities, and the original chain integral are the same consumer. -/
theorem integer_sequential_chain_readout_error {m : ℕ} (q : Fin (m+1))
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
      sequentialPauliMass zero B (readoutGroupSize Δ τ ε) (readoutGroupCount η) ω A) ≤ (η:ℝ) := by
  dsimp only
  have ht : readIntegerLocalTable (integerChainTable q h J T τ) =
      (fun s => automaticIsingCoeff
        (rationalNeighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s)
        T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ) := by
    funext s
    exact integer_local_table_eq _ _ _ _ _ _ s
  simpa only [integerChainEstimate,ht] using
    sequential_checked_chain_readout_error q h J ψ φ hψ hφ zero B hB hprepare A hA
      T τ ε η δ hcheck hτ hε hη hδ hfidelity

/-- The working register has the original chain plus one coin; this dimension
does not depend on the number of samples or groups. Preparation workspace is
outside this carrier and must still be accounted for by the B access model. -/
theorem chain_trial_dimension {m : ℕ} (q : Fin (m+1)) :
    Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)) = 2^(m+4) := by
  have hc := Fintype.card_congr (chainRegroup q)
  have hr : Fintype.card (Reg (m+3)) = 2^(m+3) := by
    simp [Reg]
  change Fintype.card (Bool × (Bool × ((Bool × Bool) × ChainEnv q))) = _
  rw [Fintype.card_prod,Fintype.card_bool,← hc,hr]
  rw [show m+4 = (m+3)+1 from by omega,pow_succ 2 (m+3)]
  omega

/-- The table tolerance and fidelity budget are fixed from the requested
total epsilon. The same actual sequential output now has failure mass at most
eta for additive error epsilon on the original physical integral. -/
theorem integer_sequential_chain_epsilon {m : ℕ} (q : Fin (m+1))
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
      sequentialPauliMass zero B (readoutGroupSize Δ (ε/8) ε) (readoutGroupCount η) ω A) ≤ (η:ℝ) := by
  let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
  have hΔ : 0 < (Δ:ℝ) := by exact_mod_cast (of_decide_eq_true hcheck : 0 < Δ)
  have hεr : 0 < (ε:ℝ) := by exact_mod_cast hε
  let Ae := min |(T:ℝ)| (1/(Δ:ℝ))+(ε:ℝ)/4
  have hAe : 0 < Ae := by
    have hm : 0 ≤ min |(T:ℝ)| (1/(Δ:ℝ)) := le_min (abs_nonneg _) (by positivity)
    dsimp only [Ae]
    linarith
  have he : (ε:ℝ)/2+2*((ε/8:ℚ):ℝ)+
      4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*((ε/8:ℚ):ℝ))*((ε:ℝ)/(16*Ae)) = (ε:ℝ) := by
    push_cast
    have hhalf : min |(T:ℝ)| (1/(Δ:ℝ))+2*((ε:ℝ)/8) = Ae := by dsimp [Ae]; ring
    rw [hhalf]
    field_simp [ne_of_gt hAe]
    ring
  have hh := integer_sequential_chain_readout_error q h J ψ φ hψ hφ zero B hB hprepare A hA
    T (ε/8) ε η ((ε:ℝ)/(16*Ae)) hcheck (div_pos hε (by norm_num)) hε hη
    (by positivity) hfidelity
  change _ ≤ (η:ℝ) at hh ⊢
  rw [he] at hh
  exact hh

end QuantumAlgorithmResearch.DenseHistory
