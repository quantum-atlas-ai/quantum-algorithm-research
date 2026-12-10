import QuantumAlgorithmResearch.DenseHistory.IntegerReadout
import Mathlib.Algebra.Order.Floor.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Numerical failure budgets use numerator/denominator bit-length differences;
short-time group sizes use the actual rational integral radius. These are
computed choices with exact probability and call bounds, rather than bit-time
claims about parameter processing. Existing conservative choices are preserved. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def failureBits (η : ℚ) : ℕ := η.den.size-η.num.natAbs.size+2
def tightMedianRadius (η : ℚ) : ℕ := 4*failureBits η
def tightGroupCount (η : ℚ) : ℕ := 2*tightMedianRadius η+1
def tightGroupSize (T Δ τ ε : ℚ) : ℕ :=
  max 1 (Nat.ceil (32*(min |T| (1/Δ)+2*τ)^2/ε^2))

private theorem positive_rat_numerator (η : ℚ) (hη : 0<η) :
    0<η.num.natAbs ∧ η=(η.num.natAbs:ℚ)/(η.den:ℚ) := by
  have hn : 0<η.num := Rat.num_pos.mpr hη
  have he : (η.num.natAbs:ℚ)=(η.num:ℚ) := by
    have h := congrArg (fun x : ℤ => (x:ℚ)) (Int.natAbs_of_nonneg hn.le)
    simpa only [Int.cast_natCast] using h
  refine ⟨Int.natAbs_pos.mpr (ne_of_gt hn),?_⟩
  rw [he]
  exact (Rat.num_div_den η).symm

theorem failure_bits_valid (η : ℚ) (hη : 0<η) :
    1/(2:ℚ)^(failureBits η) ≤ η := by
  obtain ⟨hn,heη⟩ := positive_rat_numerator η hη
  let N := η.num.natAbs
  let D := η.den
  have hns : 0<N.size := Nat.size_pos.mpr hn
  have hraw : D ≤ N*2^(failureBits η) := by
    by_cases hsize : N.size≤D.size
    · have hlo : 2^(N.size-1)≤N := Nat.lt_size.mp (by omega)
      have hpow : 2^(D.size+1) = 2^(N.size-1)*2^(failureBits η) := by
        rw [← pow_add]
        congr 1
        change D.size+1=N.size-1+(D.size-N.size+2)
        omega
      calc
        D ≤ 2^(D.size+1) := (Nat.lt_size_self D).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2^(N.size-1)*2^(failureBits η) := hpow
        _ ≤ N*2^(failureBits η) := Nat.mul_le_mul_right _ hlo
    · have hdn : D≤N := (Nat.lt_size_self D).le.trans (Nat.lt_size.mp (by omega))
      exact hdn.trans (Nat.le_mul_of_pos_right _ (by positivity))
  conv_rhs => rw [heη]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast η.den_pos)).mpr
  simpa only [one_mul] using (by exact_mod_cast hraw :
    (η.den:ℚ) ≤ (η.num.natAbs:ℚ)*(2:ℚ)^(failureBits η))

theorem failure_bits_of_dyadic_lower (η : ℚ) (hη : 0<η) (k : ℕ)
    (hbound : 1/(2:ℚ)^k ≤ η) : failureBits η ≤ k+2 := by
  obtain ⟨hn,heη⟩ := positive_rat_numerator η hη
  rw [heη] at hbound
  have hr : (η.den:ℚ) ≤ (η.num.natAbs:ℚ)*(2:ℚ)^k := by
    simpa only [one_mul] using (div_le_div_iff₀ (by positivity : (0:ℚ)<2^k)
      (by exact_mod_cast η.den_pos : (0:ℚ)<η.den)).mp hbound
  have hd : η.den ≤ η.num.natAbs*2^k := by exact_mod_cast hr
  have hs : η.den.size ≤ η.num.natAbs.size+k := by
    have hh := Nat.size_le_size hd
    rw [← Nat.shiftLeft_eq_mul_pow, Nat.size_shiftLeft (ne_of_gt hn)] at hh
    exact hh
  unfold failureBits
  omega

theorem tight_group_size_valid (T Δ τ ε : ℚ) (hΔ : 0<Δ)
    (hτ : 0≤τ) (hε : 0<ε) :
    0<tightGroupSize T Δ τ ε ∧
    8*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2 ≤
      (tightGroupSize T Δ τ ε:ℝ)*((ε:ℝ)/2)^2 := by
  have hc : (32*(min |T| (1/Δ)+2*τ)^2/ε^2:ℚ) ≤ (tightGroupSize T Δ τ ε:ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil _)))
  have hr : (32*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2/(ε:ℝ)^2) ≤
      (tightGroupSize T Δ τ ε:ℝ) := by exact_mod_cast hc
  have hεr : 0<(ε:ℝ) := by exact_mod_cast hε
  have hm := (div_le_iff₀ (pow_pos hεr 2)).mp hr
  exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),by nlinarith⟩

theorem tight_group_size_upper (T Δ τ ε : ℚ) :
    (tightGroupSize T Δ τ ε:ℚ) ≤ 1+32*(min |T| (1/Δ)+2*τ)^2/ε^2 := by
  let x : ℚ := 32*(min |T| (1/Δ)+2*τ)^2/ε^2
  have hx : 0≤x := by dsimp [x]; positivity
  have hc := (Nat.ceil_lt_add_one hx).le
  change ((max 1 (Nat.ceil x):ℕ):ℚ) ≤ 1+x
  rw [Nat.cast_max]
  exact max_le (by norm_num; exact hx) (by linarith)

theorem tight_group_count_valid (η : ℚ) (hη : 0<η) :
    0<tightGroupCount η ∧
    (3:ℝ)^(tightGroupCount η/2)/(2:ℝ)^(tightGroupCount η) ≤ (η:ℝ) := by
  let k := failureBits η
  have hb : (1:ℝ)/(2:ℝ)^k ≤ (η:ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr (failure_bits_valid η hη)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,k] using hh
  have hp : ((3:ℝ)^4/(2:ℝ)^8)^k ≤ ((1:ℝ)/2)^k :=
    pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hn : tightGroupCount η=8*k+1 := by
    simp only [tightGroupCount,tightMedianRadius,k]
    omega
  constructor
  · rw [hn]; omega
  · rw [hn,show (8*k+1)/2=4*k from by omega]
    have he : (3:ℝ)^(4*k)/(2:ℝ)^(8*k+1) = (((3:ℝ)^4/(2:ℝ)^8)^k)/2 := by
      simp only [pow_add,pow_mul,pow_one,div_pow,div_div]
    rw [he]
    have he2 : ((1:ℝ)/2)^k=1/(2:ℝ)^k := by simp
    rw [he2] at hp
    have hp0 : 0≤((3:ℝ)^4/(2:ℝ)^8)^k := by positivity
    linarith

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

theorem tight_computed_ising_error (base : S×E→ℝ) (field : S→ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (T Δ τ ε η : ℚ) (δ : ℝ) (hΔ : 0<Δ) (hτ : 0<τ) (hε : 0<ε) (hη : 0<η)
    (hgap : ∀s,Δ≤|field s|) (hδ : 0≤δ) (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2)≤δ) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ τ ε) → Bool×(Bool×S) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s=>automaticIsingCoeff (field s) T Δ τ)
              (tightGroupSize T Δ τ ε) (tightMedianRadius η) ω).1:ℝ)-
            isingIntegral base (fun j=>(field j.1:ℝ)) ψ (T:ℝ)|),
      ∏i,(localPauliLaw φ hφ).probOf (ω i)) ≤ (η:ℝ) := by
  obtain ⟨hL,hsamples⟩ := tight_group_size_valid T Δ τ ε hΔ hτ.le hε
  obtain ⟨hM,hfailure⟩ := tight_group_count_valid η hη
  have hεr : 0<(ε:ℝ)/2 := by exact_mod_cast (div_pos hε (by norm_num : (0:ℚ)<2))
  have hp := automatic_ising_prepared_integral_median_error base field ψ φ hψ hφ
    T Δ τ ((ε:ℝ)/2) δ (tightGroupSize T Δ τ ε) (tightGroupCount η)
    hΔ hτ hgap hL hM hεr hδ hfidelity hsamples
  have hn (ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ τ ε) → Bool×(Bool×S)) :=
    rational_pauli_median_eq_real (localPauliLaw φ hφ) (fun s=>automaticIsingCoeff (field s) T Δ τ)
      (tightGroupSize T Δ τ ε) (tightMedianRadius η) ω
  simp_rw [hn]
  exact hp.trans hfailure

def tightChainEstimate {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℚ)
    (J : Fin (m+2)→ℚ) (T τ ε η : ℚ)
    (ω : Fin (tightGroupCount η) →
      Fin (tightGroupSize T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
      Bool×(Bool×(Bool×Bool))) : ℚ :=
  let table := integerChainTable q h J T τ
  (rationalPauliMedian (readIntegerLocalTable table)
    (tightGroupSize T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε)
    (tightMedianRadius η) ω).1

theorem tight_sequential_chain_error {m : ℕ} (q : Fin (m+1))
    (h : Fin (m+3)→ℚ) (J : Fin (m+2)→ℚ)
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
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ τ ε) → Bool×(Bool×(Bool×Bool)) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |(tightChainEstimate q h J T τ ε η ω:ℝ)-
            chainIntegral q (fun i=>(h i:ℝ)) (fun e=>(J e:ℝ)) ψ (T:ℝ)|),
      sequentialPauliMass zero B (tightGroupSize T Δ τ ε) (tightGroupCount η) ω A) ≤ (η:ℝ) := by
  dsimp only
  simp_rw [sequential_pauli_grouped_mass zero B hB _
    (normalized_relabelState (chainRegroup q) hφ) hprepare _ _ _ A hA]
  rw [chain_readout_integral]
  have ht : readIntegerLocalTable (integerChainTable q h J T τ) =
      (fun s=>automaticIsingCoeff
        (rationalNeighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s)
        T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ) := by
    funext s
    exact integer_local_table_eq _ _ _ _ _ _ s
  have hΔ : 0<localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) := of_decide_eq_true hcheck
  have hf : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner (relabelState (chainRegroup q) ψ)
      (relabelState (chainRegroup q) φ)‖^2)≤δ := by simpa only [inner_relabelState] using hfidelity
  simpa only [tightChainEstimate,ht,rational_neighbor_field_cast] using
    tight_computed_ising_error (chainBase q (fun i=>(h i:ℝ)) (fun e=>(J e:ℝ)))
      (rationalNeighborField (h (centerSite q)) (J q.castSucc) (J q.succ))
      (relabelState (chainRegroup q) ψ) (relabelState (chainRegroup q) φ)
      (normalized_relabelState (chainRegroup q) hψ) (normalized_relabelState (chainRegroup q) hφ)
      T (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε η δ
      hΔ hτ hε hη (local_field_gap_bound _ _ _) hδ hf

theorem tight_sequential_chain_epsilon {m : ℕ} (q : Fin (m+1))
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
      sequentialPauliMass zero B (tightGroupSize T Δ (ε/8) ε) (tightGroupCount η) ω A) ≤ (η:ℝ) := by
  let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
  have hΔ : 0<(Δ:ℝ) := by exact_mod_cast (of_decide_eq_true hcheck : 0<Δ)
  have hεr : 0<(ε:ℝ) := by exact_mod_cast hε
  let Ae := min |(T:ℝ)| (1/(Δ:ℝ))+(ε:ℝ)/4
  have hAe : 0<Ae := by
    have hm : 0 ≤ min |(T:ℝ)| (1/(Δ:ℝ)) := le_min (abs_nonneg _) (by positivity)
    dsimp only [Ae]
    linarith
  have he : (ε:ℝ)/2+2*((ε/8:ℚ):ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*((ε/8:ℚ):ℝ))*
      ((ε:ℝ)/(16*Ae))=(ε:ℝ) := by
    push_cast
    have hhalf : min |(T:ℝ)| (1/(Δ:ℝ))+2*((ε:ℝ)/8)=Ae := by dsimp [Ae]; ring
    rw [hhalf]
    field_simp [ne_of_gt hAe]
    ring
  have hp := tight_sequential_chain_error q h J ψ φ hψ hφ zero B hB hprepare A hA
    T (ε/8) ε η ((ε:ℝ)/(16*Ae)) hcheck (div_pos hε (by norm_num)) hε hη (by positivity) hfidelity
  change _ ≤ (η:ℝ) at hp ⊢
  rw [he] at hp
  exact hp

end QuantumAlgorithmResearch.DenseHistory
