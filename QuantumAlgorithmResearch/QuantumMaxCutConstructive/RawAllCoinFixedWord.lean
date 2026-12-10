import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ExecutableUPM
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFixedWordHybridEnergy
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Raw-data gate emission on the original complete tape

The runtime emitter accepts finite stage data and both matching lists. The
same-tape proof wrapper retains the original noncomputable singlet selector;
it is not a graph-input matching algorithm. Local words, phases, coordinate
and operator-error certificates are no longer caller inputs.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RawAllCoinFixedWord
open FixedGateExecution FixedBasisPreparation FixedSingletPreparation
open ActualPureHybridTarget ActualBasisPreparation ExecutableUPM
open ActualHybridOuterMixture ActualSingletonHybridEnergy
open ActualGaussianProjection ActualProjectionIntervals GeneralGraphStateRounding
open EndToEndQuantumApproximation FiniteAlgorithmContract PhysicalGlobalState
open RationalDirectionIntervals ConservativeMatchingRounding WholeGraphMatchingEnergy

/-- Computable emission from finite stage data; selector implementation is separate. -/
def emit {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M singletM : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) (basis : Reg n)
    (fallback outer : Bool) : List (LocalGate n) :=
  if fallback then basisWord basis else
    if outer then ExecutableUPM.word X ζ ρ M d single else singletWord basis singletM

def emitOutput {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M singletM : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) (basis : Reg n)
    (fallback outer : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (emit X ζ ρ M singletM d single basis fallback outer)

noncomputable section
/-- A static gate-size estimate, separate from all classical machine costs. -/
theorem four_n_le_budget (n : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    (4 * n : ℚ) ≤ 864 * n / ζ := by
  apply (le_div_iff₀ hζ).2
  have h := mul_le_mul_of_nonneg_left hζ1 (show (0 : ℚ) ≤ 4 * n by positivity)
  nlinarith

theorem emit_length_bound {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M singletM : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) (basis : Reg n)
    (fallback outer : Bool) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hM : IsValidMatching M) (hS : IsValidMatching singletM)
    (hlo : fallback = false → ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (hg : fallback = false → ∀ p ∈ M,
      0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2)))) :
    ((emit X ζ ρ M singletM d single basis fallback outer).length : ℚ) ≤ 864 * n / ζ := by
  cases hf : fallback with
  | true =>
    simp only [emit, ↓reduceIte]
    have h : ((basisWord basis).length : ℚ) ≤ n := by exact_mod_cast basisWord_length basis
    exact h.trans ((by linarith : (n : ℚ) ≤ 4 * n).trans (four_n_le_budget n ζ hζ hζ1))
  | false =>
    cases ho : outer with
    | true =>
      simp only [emit, Bool.false_eq_true, ↓reduceIte]
      have h := (word_gate_bound X ζ ρ hζ hζ1 hρ (hlo hf) M hM (hg hf) d single).2
      simpa only [(fixedCircuit_counts _).2.1] using h
    | false =>
      simp only [emit, Bool.false_eq_true, ↓reduceIte]
      have h : ((singletWord basis singletM).length : ℚ) ≤ 4 * n := by
        exact_mod_cast singletWord_length basis singletM hS
      exact h.trans (four_n_le_budget n ζ hζ hζ1)

section Source
variable {n m : ℕ} (src dst : Fin m → Fin n)
variable (T ρ ξ ω ζ : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
variable (Bhat : Matrix (Fin n) (Fin n) ℚ)
variable (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)

/-- Same original selector and tape. Its noncomputable matching selection is
explicitly retained as a stage specification, not charged runtime code. -/
def allCoinWord (bits : Reg (3 * n * b + a + n * d + n)) : List (LocalGate n) :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  let upper := fun e => (projectionInterval T N K hN b Bhat seeds.1 ξ s (src e) (dst e)).2
  let j := positiveIntegerMatching src dst upper ω (jSolver seeds.1)
  emit (rationalProjection T N K hN b Bhat seeds.1) ζ ρ (canonicalMatching src dst j)
    (graphMatchingCandidate src dst (selectMaxSingletIndex (fun _ : Fin m => 1) src dst
      (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst))) d seeds.2.2 tapes.2
    (fallbackNeeded T N K hN b Bhat seeds.1 ρ) (DyadicHybridMixture.mixCounted a seeds.2.1).1

/-- All numerical premises are derived from actual intervals and the original
nonfallback branch. No local or global approximation certificate is supplied. -/
theorem allCoin_word_error (hne : ∀ e, src e ≠ dst e) (hn : 1 ≤ n)
    (hT : 0 < T) (hρ : 0 < ρ) (hξ : 0 < ξ) (hω : 0 < ω) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ ξ * ρ / 8)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits) -
        c • allCoinVector src dst T ρ ξ ω N K hN b s Bhat jSolver a d bits)‖ ≤ 3 * (n : ℝ) * (ζ : ℝ) := by
  have hzero : 0 ≤ 3 * (n : ℝ) * (ζ : ℝ) := by positivity
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  by_cases hf : fallbackNeeded T N K hN b Bhat seeds.1 ρ = true
  · dsimp only [seeds, tapes] at hf
    refine ⟨1, norm_one, ?_⟩
    simp only [allCoinWord, emit, allCoinVector, hf, ↓reduceIte, one_smul]
    rw [executeState_basisWord]
    have hk : Qatlib.Foundations.PureStateMath.Ket (labelEquiv n tapes.2) = Pi.single (labelEquiv n tapes.2) 1 := by
      funext x
      simp [Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]
    rw [hk, sub_self]
    simpa only [show toEuclidean_fromVec (0 : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) = 0 from rfl, norm_zero] using hzero
  · dsimp only [seeds, tapes] at hf
    have hfalse := Bool.eq_false_iff.mpr hf
    by_cases ho : (DyadicHybridMixture.mixCounted a seeds.2.1).1 = true
    · dsimp only [seeds, tapes] at ho
      have hu (e : Fin m) := (projectionInterval_sound T ρ ξ hT hρ hξ N K hN b hn Bhat hcol
        seeds.1 s hprecision hfalse (src e) (dst e)).2.1
      have h := selected_word_state_error T ρ ζ ω hρ hζ hζ1 hω N K hN b src dst hne Bhat seeds.1 hfalse
        (fun e => (projectionInterval T N K hN b Bhat seeds.1 ξ s (src e) (dst e)).2)
        (jSolver seeds.1) hu d seeds.2.2
      simpa only [allCoinWord, emit, allCoinVector, seeds, tapes, hfalse, ho, Bool.false_eq_true, ↓reduceIte] using h
    · dsimp only [seeds, tapes] at ho
      refine ⟨1, norm_one, ?_⟩
      simp only [allCoinWord, emit, allCoinVector, hfalse, ho, Bool.false_eq_true, ↓reduceIte, one_smul]
      rw [executeState_singletWord _ _ (graphMatchingCandidate_isValid src dst hne _), sub_self]
      simpa only [show toEuclidean_fromVec (0 : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) = 0 from rfl, norm_zero] using hzero

theorem allCoinWord_length (hne : ∀ e, src e ≠ dst e) (hn : 1 ≤ n)
    (hT : 0 < T) (hρ : 0 < ρ) (hξ : 0 < ξ) (hω : 0 < ω) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ ξ * ρ / 8)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    ((allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits).length : ℚ) ≤ 864 * n / ζ := by
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  apply emit_length_bound _ _ _ _ _ _ _ _ _ _ hζ hζ1 hρ
    (canonicalMatching_valid src dst hne _) (graphMatchingCandidate_isValid src dst hne _) ?_ ?_
  · intro hf v
    exact le_of_not_gt (fun h => (decide_eq_false_iff_not.mp hf) ⟨v, h⟩)
  · intro hf p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    have he' : e ∈ (positiveIntegerMatching src dst
        (fun e => (projectionInterval T N K hN b Bhat seeds.1 ξ s (src e) (dst e)).2)
        ω (jSolver seeds.1)).val := by simpa using he
    have hw := (Finset.mem_filter.mp he').2
    have hu := (projectionInterval_sound T ρ ξ hT hρ hξ N K hN b hn Bhat hcol
      seeds.1 s hprecision hf (src e) (dst e)).2.1
    exact (conservativeGainWeight_pos_excess _ _ _ hω hu hw).le

/-- Canonical encoding; its actual machine costs are not yet proved. -/
def allCoinOutput (bits : Reg (3 * n * b + a + n * d + n)) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits)

theorem decode_allCoinOutput (bits : Reg (3 * n * b + a + n * d + n)) :
    decodeWord n (allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits) =
      some (allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits) := decodeWord_wordBits _

theorem decoded_allCoinOutput (bits : Reg (3 * n * b + a + n * d + n)) :
    decodedWord n (allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits) =
      allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits := by
  simp only [decodedWord, decode_allCoinOutput, Option.getD_some]

theorem allCoinOutput_length (bits : Reg (3 * n * b + a + n * d + n)) :
    (allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits).length ≤
      (4 * n + 19) * (allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits).length + 1 :=
  wordBits_length_le _

theorem allCoinOutput_size (hne : ∀ e, src e ≠ dst e) (hn : 1 ≤ n)
    (hT : 0 < T) (hρ : 0 < ρ) (hξ : 0 < ξ) (hω : 0 < ω) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ ξ * ρ / 8)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    ((allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits).length : ℚ) ≤
      (4 * n + 19) * (864 * n / ζ) + 1 := by
  have hb : ((allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits).length : ℚ) ≤
      (4 * n + 19) * (allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits).length + 1 := by
    exact_mod_cast allCoinOutput_length src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits
  have hw := allCoinWord_length src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d
    hne hn hT hρ hξ hω hζ hζ1 hcol hprecision bits
  have hnonneg : (0 : ℚ) ≤ 4 * n + 19 := by positivity
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left hw hnonneg) le_rfl)

end Source
open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

open FixedGateExecution UPMDensityError ActualPureHybridTarget


theorem fair_bits_r05_raw_word_energy
    {n m : ℕ} (hn : 2 ≤ n)
    (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (Cq : Matrix (Fin n) (Fin n) ℚ) (x : Fin m → ℝ)
    (hfeasible : MatchingRelaxationFeasible src dst (Cq.map (algebraMap ℚ ℝ)) x)
    (beta kappa T delta : ℚ) (N K b L k s : ℕ) (hN : 0 < N)
    (hbeta : 0 < beta) (hbeta_max : beta ≤ 1 / 10000)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
    (hT : 2 ≤ T) (hTlarge : 10 * (n : ℝ) / (beta : ℝ) ≤ (T : ℝ))
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hdelta : (1 / 2 : ℚ) ^ K ≤ delta)
    (hwidth : uniformWidth T N ≤ (beta : ℝ) / (100 * (n : ℝ) * (T : ℝ)))
    (hdelta_upper : (delta : ℝ) ≤ (beta : ℝ) / (1000 * (n : ℝ) * (T : ℝ)))
    (hbits : (N : ℝ) / 2 ^ b ≤ (beta : ℝ) / (100 * (n : ℝ)))
    (hkappaT : (kappa : ℝ) * (T : ℝ) ≤
      (beta : ℝ) * (r05Radius n beta : ℝ) / (1000 * (n : ℝ)))
    (hwidth_projection : uniformWidth T N ≤
      (beta : ℝ) * (r05Radius n beta : ℝ) / (10000 * (n : ℝ)))
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ (beta / 100) * r05Radius n beta / 8)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst)
    (hopt : ∀ bits, fallbackNeeded T N K hN b (rationalFactor Cq L k) bits (r05Radius n beta) = false →
      ∀ j : GraphMatchingIndex src dst,
        (∑ e ∈ j.val, conservativeGainWeight
          (projectionInterval T N K hN b (rationalFactor Cq L k) bits (beta / 100) s
            (src e) (dst e)).2 (beta / 100)) ≤
        ∑ e ∈ (jSolver bits).val, conservativeGainWeight
          (projectionInterval T N K hN b (rationalFactor Cq L k) bits (beta / 100) s
            (src e) (dst e)).2 (beta / 100))
    (a d : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    let word := fun bits => decodedWord n (allCoinOutput src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      ζ N K hN b s (rationalFactor Cq L k) jSolver a d bits)
    (∀ bits, (executeDensity (word bits)).PosSemidef ∧ Matrix.trace (executeDensity (word bits)) = 1 ∧
      QueryCount (fixedCircuit (word bits)) = 0 ∧ GateCount (fixedCircuit (word bits)) = (word bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ) * m ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity (word bits))).re := by
  intro word
  have hdiag (v : Fin n) : Cq v v = 1 := by
    have h := hfeasible.diagonal_one v
    change (Cq v v : ℝ) = 1 at h
    exact_mod_cast h
  have hcol := rationalFactor_col_norm Cq beta kappa L k hn hbeta (by linarith) hkappa hkappa1
    hfeasible.gram_posSemidef hdiag hfloor hL hk
  have hrho : 0 < r05Radius n beta := by
    unfold r05Radius
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hsmall : 0 < beta / 100 := by positivity
  have he (bits : Reg (3 * n * b + a + n * d + n)) : ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (word bits) - c •
        allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) jSolver a d bits)‖ ≤ 3 * (n : ℝ) * (ζ : ℝ) := by
    dsimp only [word]
    rw [decoded_allCoinOutput]
    exact allCoin_word_error src dst T (r05Radius n beta) (beta / 100) (beta / 100) ζ N K hN b s
      (rationalFactor Cq L k) jSolver a d hne (by omega) (by linarith) hrho hsmall hsmall hζ hζ1
      hcol hprecision bits
  let phase := fun bits => Classical.choose (he bits)
  have h := ActualFixedWordHybridEnergy.fair_bits_r05_fixed_word_energy
    hn src dst hne hsimple Cq x hfeasible beta kappa T delta N K b L k s hN hbeta hbeta_max
    hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta hwidth hdelta_upper hbits hkappaT
    hwidth_projection hprecision jSolver hopt a d word phase
    (fun bits => (Classical.choose_spec (he bits)).1) (3 * (n : ℝ) * (ζ : ℝ))
    (fun bits => (Classical.choose_spec (he bits)).2)
  simpa only [Fintype.card_fin, show 2 * (3 * (n : ℝ) * (ζ : ℝ)) = 6 * (n : ℝ) * (ζ : ℝ) from by ring] using h

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RawAllCoinFixedWord
