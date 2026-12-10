import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingFairBits
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RawAllCoinFixedWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Computed-matching loss through the same actual decoded gate output

The original all-coin target, rational numerical compiler, canonical encoding
and decoded fixed word are retained. The bounded matching loss is added to
the complete same-tape energy mean, without caller matching, word-error or
phase certificates at the raw-word endpoint. Feasible SDP production, the
singlet specification and actual machine bit costs remain open.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingGateEnergy
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins
open ActualProjectedHybridEnergy ActualRationalRounding MatchingRelaxationRounding
open EndToEndQuantumApproximation FiniteSamplingEnergy
open ActualFairBitHybridEnergy ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualBasisPreparation ActualPureHybridTarget FixedGateExecution UPMDensityError
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation DyadicHybridMixture
open BoundedMatchingSearch ConstructiveMatchingRatio ApproximateMatchingRounding
open FiniteAlgorithmContract
open ComputedMatchingFairBits

noncomputable section


/-- Every complete tape has its original explicit pure target, now with a computed UPM matching. -/
theorem fair_bits_r05_pure_target_energy
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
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
    (ell : ℕ)
    (a d : ℕ) :
    let out := allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) (tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) a d
    (∀ bits,
      allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) (tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) a d bits = outerProduct (out bits) ∧
        Matrix.trace (outerProduct (out bits)) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * outerProduct (out bits))).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
  intro out
  have hprior := ComputedMatchingFairBits.fair_bits_r05_all_coin_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision ell a d
  have hdiag (v : Fin n) : Cq v v = 1 := by
    have h := hfeasible.diagonal_one v
    change (Cq v v : ℝ) = 1 at h
    exact_mod_cast h
  have hbeta1 : beta ≤ 1 := by linarith
  have hrho : 0 < r05Radius n beta := by
    unfold r05Radius
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hsmall : 0 < beta / 100 := by positivity
  have hid (bits : Reg (3 * n * b + a + n * d + n)) :
      allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) jSolver a d bits = outerProduct (out bits) :=
    rationalFactor_allCoinFlatTarget_eq_outerProduct
      (src := src) (dst := dst) (hne := hne) (Cq := Cq) (beta := beta) (kappa := kappa)
      (L := L) (k := k) (hn := hn) (hbeta := hbeta) (hbeta1 := hbeta1)
      (hkappa := hkappa) (hkappa1 := hkappa1) (hC := hfeasible.gram_posSemidef) (hdiag := hdiag)
      (hfloor := hfloor) (hL := hL) (hk := hk) (T := T) (rho := r05Radius n beta)
      (xi := beta / 100) (omega := beta / 100) (hT := by linarith) (hrho := hrho)
      (hxi := hsmall) (homega := hsmall) (N := N) (K := K) (hN := hN) (b := b) (s := s)
      (hprecision := hprecision) (jFull := jSolver) (a := a) (d := d) (bits := bits)
  refine ⟨fun bits => ⟨hid bits, ?_⟩, ?_⟩
  · have ht := (hprior.1 bits).2
    rw [hid bits] at ht
    exact ht
  · dsimp only [jSolver] at hid
    simpa only [hid] using hprior.2


/-- Transfer the new full-tape target mean to the same supplied projective approximation. -/
theorem fair_bits_r05_fixed_word_energy
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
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
    (ell : ℕ)
    (a d : ℕ)
    (program : Reg (3 * n * b + a + n * d + n) → List (LocalGate n))
    (phase : Reg (3 * n * b + a + n * d + n) → ℂ)
    (hphase : ∀ bits, ‖phase bits‖ = 1) (ε : ℝ)
    (hε : ∀ bits,
      ‖toEuclidean_fromVec (executeState (program bits) - phase bits •
        allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) (tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) a d bits)‖ ≤ ε) :
    (∀ bits, (executeDensity (program bits)).PosSemidef ∧
      Matrix.trace (executeDensity (program bits)) = 1 ∧
      QueryCount (fixedCircuit (program bits)) = 0 ∧
      GateCount (fixedCircuit (program bits)) = (program bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 2 * ε) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
          executeDensity (program bits))).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
  let out := allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
    N K hN b s (rationalFactor Cq L k) jSolver a d
  have hprior := ComputedMatchingGateEnergy.fair_bits_r05_pure_target_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision ell a d
  have hnorm (bits : Reg (3 * n * b + a + n * d + n)) : Qatlib.Foundations.PureStateMath.Normalized (out bits) := by
    have ht := (hprior.1 bits).2
    rw [trace_outerProduct] at ht
    apply Complex.ofReal_injective
    exact ht
  have hmean := fixed_words_fair_mean_energy (fun _ : Fin m => 1) (fun _ => by norm_num)
    src dst hne (3 * n * b + a + n * d + n) program out hnorm phase hphase ε hε
  refine ⟨hmean.1, ?_⟩
  have htransfer := hmean.2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at htransfer
  have hlower := hprior.2
  change idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst
    (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card (Fin m) ≤
    (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits,
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * outerProduct (out bits))).re at hlower
  linarith


/-- The actual raw-data numerical compiler, canonical encoding and decoding carry the full loss.
No matching, optimality, local word-error or phase certificate is an input. -/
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
    (ell : ℕ)
    (a d : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    let word := fun bits => decodedWord n (RawAllCoinFixedWord.allCoinOutput src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      ζ N K hN b s (rationalFactor Cq L k) (tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) a d bits)
    (∀ bits, (executeDensity (word bits)).PosSemidef ∧ Matrix.trace (executeDensity (word bits)) = 1 ∧
      QueryCount (fixedCircuit (word bits)) = 0 ∧ GateCount (fixedCircuit (word bits)) = (word bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ) * m ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity (word bits))).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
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
    rw [RawAllCoinFixedWord.decoded_allCoinOutput]
    exact RawAllCoinFixedWord.allCoin_word_error src dst T (r05Radius n beta) (beta / 100) (beta / 100) ζ N K hN b s
      (rationalFactor Cq L k) jSolver a d hne (by omega) (by linarith) hrho hsmall hsmall hζ hζ1
      hcol hprecision bits
  let phase := fun bits => Classical.choose (he bits)
  have h := ComputedMatchingGateEnergy.fair_bits_r05_fixed_word_energy
    hn src dst hne hsimple Cq x hfeasible beta kappa T delta N K b L k s hN hbeta hbeta_max
    hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta hwidth hdelta_upper hbits hkappaT
    hwidth_projection hprecision ell a d word phase
    (fun bits => (Classical.choose_spec (he bits)).1) (3 * (n : ℝ) * (ζ : ℝ))
    (fun bits => (Classical.choose_spec (he bits)).2)
  simpa only [Fintype.card_fin, show 2 * (3 * (n : ℝ) * (ζ : ℝ)) = 6 * (n : ℝ) * (ζ : ℝ) from by ring] using h


/-- The complete Hamiltonian loss of the statement, including sampling, computed matching, all
coin blocks and numerical gates, fits beta/3 under explicit finite budgets. -/
theorem total_loss_lt (beta : ℝ) (ell a d n : ℕ) (zeta : ℝ) (hbeta : 0 < beta)
    (hexchange : 1 ≤ beta * ((ell : ℝ) + 1))
    (houter : 1 / (2 ^ a : ℝ) ≤ beta / 100)
    (hsingle : 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) ≤ beta / 100)
    (hgate : 6 * (n : ℝ) * zeta ≤ 3 * beta / 50) :
    (148207 / 1562500 : ℝ) * beta +
      (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1) +
      1 / (2 ^ a : ℝ) + 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) +
      6 * (n : ℝ) * zeta < beta / 3 := by
  have hden : 0 < (ell : ℝ) + 1 := by positivity
  have hratio : (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1) ≤
      (22 / 25 : ℝ) * (399 / 2500 : ℝ) * beta := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  linarith

/-- The original ceil(1/beta) choice discharges the exchange precision budget. -/
theorem total_loss_lt_ceil (beta : ℝ) (a d n : ℕ) (zeta : ℝ) (hbeta : 0 < beta)
    (houter : 1 / (2 ^ a : ℝ) ≤ beta / 100)
    (hsingle : 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) ≤ beta / 100)
    (hgate : 6 * (n : ℝ) * zeta ≤ 3 * beta / 50) :
    (148207 / 1562500 : ℝ) * beta +
      (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((⌈1 / beta⌉₊ : ℝ) + 1) +
      1 / (2 ^ a : ℝ) + 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) +
      6 * (n : ℝ) * zeta < beta / 3 := by
  apply total_loss_lt beta ⌈1 / beta⌉₊ a d n zeta hbeta ?_ houter hsingle hgate
  have h := (div_le_iff₀ hbeta).mp (Nat.le_ceil (1 / beta))
  nlinarith

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingGateEnergy
