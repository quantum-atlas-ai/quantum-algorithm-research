import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedSingletMatching
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingGateEnergy
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Computable raw gate stage with both matchings computed internally

Both UPM and MATCH use the actual bounded matcher. The reference singlet
selector appears only in the proof comparing finite basis averages. Its
replacement costs at most 3m/(4(kSing+1)) over the complete same source tape.
This is a finite-stage program, not a polynomial graph-input machine.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP GeneralGraphStateRounding IndependentMatchingBridge
open ActualGaussianProjection ActualProjectionIntervals ConservativeMatchingRounding
open ActualSingletonHybridEnergy ComputedMatchingFairBits ExecutableUPM
open FixedGateExecution FixedSingletPreparation FiniteAlgorithmContract FiniteSamplingEnergy
open EndToEndQuantumApproximation ActualBasisPreparation
open RationalGramFactor ActualRationalRounding MatchingRelaxationRounding UniformGaussianBins

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedBothMatchingWord

section Stage
variable {n m : ℕ} (src dst : Fin m → Fin n) (T rho xi omega zeta : ℚ)
variable (N K : ℕ) (hN : 0 < N) (b s : ℕ) (Bhat : Matrix (Fin n) (Fin n) ℚ)
variable (kUPM kSing a d : ℕ)

/-- The actual runtime prefix and basis generator, with no supplied matchings. -/
def prefixWord (prior : Reg (3 * n * b + a + n * d)) (basis : Reg n) : List (LocalGate n) :=
  let seeds := tripleEquiv (3 * n * b) a (n * d) prior
  let upper := fun e => (projectionInterval T N K hN b Bhat seeds.1 xi s (src e) (dst e)).2
  let j := positiveIntegerMatching src dst upper omega (tapeMatching src dst T xi omega N K hN b s Bhat kUPM seeds.1)
  RawAllCoinFixedWord.emit (rationalProjection T N K hN b Bhat seeds.1) zeta rho
    (canonicalMatching src dst j) (ComputedSingletMatching.matching src dst kSing)
    d seeds.2.2 basis (fallbackNeeded T N K hN b Bhat seeds.1 rho)
    (DyadicHybridMixture.mixCounted a seeds.2.1).1

/-- All finite source blocks feed the same concrete program. -/
def word (bits : Reg (3 * n * b + a + n * d + n)) : List (LocalGate n) :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  prefixWord src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d tapes.1 tapes.2

def output (bits : Reg (3 * n * b + a + n * d + n)) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (word src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits)

noncomputable section

/-- Old selector only in a comparison function, never in runtime code. -/
def referencePrefix (prior : Reg (3 * n * b + a + n * d)) (basis : Reg n) : List (LocalGate n) :=
  let seeds := tripleEquiv (3 * n * b) a (n * d) prior
  let upper := fun e => (projectionInterval T N K hN b Bhat seeds.1 xi s (src e) (dst e)).2
  let j := positiveIntegerMatching src dst upper omega (tapeMatching src dst T xi omega N K hN b s Bhat kUPM seeds.1)
  RawAllCoinFixedWord.emit (rationalProjection T N K hN b Bhat seeds.1) zeta rho
    (canonicalMatching src dst j)
    (graphMatchingCandidate src dst (selectMaxSingletIndex (fun _ : Fin m => 1) src dst
      (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst)))
    d seeds.2.2 basis (fallbackNeeded T N K hN b Bhat seeds.1 rho)
    (DyadicHybridMixture.mixCounted a seeds.2.1).1

/-- Conditional UPM/fallback words are identical; only MATCH uses the proved gap. -/
theorem prefix_energy_gap (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (prior : Reg (3 * n * b + a + n * d)) :
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      fairBitAverageDensity n (fun basis => executeDensity
        (referencePrefix src dst T rho xi omega zeta N K hN b s Bhat kUPM a d prior basis)))).re -
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      fairBitAverageDensity n (fun basis => executeDensity
        (prefixWord src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d prior basis)))).re ≤
      (3 / 4 : ℝ) * m / ((kSing : ℝ) + 1) := by
  let seeds := tripleEquiv (3 * n * b) a (n * d) prior
  by_cases hf : fallbackNeeded T N K hN b Bhat seeds.1 rho = true
  · dsimp only [seeds] at hf
    simp only [referencePrefix, prefixWord, RawAllCoinFixedWord.emit, hf, ↓reduceIte, sub_self]
    positivity
  · dsimp only [seeds] at hf
    by_cases ho : (DyadicHybridMixture.mixCounted a seeds.2.1).1 = true
    · dsimp only [seeds] at ho
      simp only [referencePrefix, prefixWord, RawAllCoinFixedWord.emit, hf, ho, ↓reduceIte, sub_self]
      positivity
    · dsimp only [seeds] at ho
      simp only [referencePrefix, prefixWord, RawAllCoinFixedWord.emit, hf, ho, Bool.false_eq_true, ↓reduceIte]
      rw [average_executeDensity_singletWord _ (graphMatchingCandidate_isValid src dst hne _),
        average_executeDensity_singletWord _ (ComputedSingletMatching.matching_valid src dst hne kSing)]
      exact ComputedSingletMatching.energy_gap src dst hne hsimple kSing _

/-- The generated encoding decodes to the same runtime word. -/
theorem decoded_output (bits : Reg (3 * n * b + a + n * d + n)) :
    decodedWord n (output src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits) =
      word src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits := by
  simp only [output, decodedWord, decodeWord_wordBits, Option.getD_some]

end
end Stage

/-- A uniform conditional finite-average loss is paid only once globally. -/
theorem average_loss_of_fibers {I : Type*} [Fintype I] (H : Matrix I I ℂ) (p q : ℕ)
    (old new : Reg p → Reg q → Matrix I I ℂ) (loss : ℝ)
    (h : ∀ prior,
      (Matrix.trace (H * fairBitAverageDensity q (old prior))).re -
        (Matrix.trace (H * fairBitAverageDensity q (new prior))).re ≤ loss) :
    (2 ^ (p + q) : ℝ)⁻¹ * ∑ tapes : Reg p × Reg q,
      (Matrix.trace (H * old tapes.1 tapes.2)).re -
    (2 ^ (p + q) : ℝ)⁻¹ * ∑ tapes : Reg p × Reg q,
      (Matrix.trace (H * new tapes.1 tapes.2)).re ≤ loss := by
  rw [← fairBitAverageDensity_joint_energy H p q old,
    ← fairBitAverageDensity_joint_energy H p q new, ← mul_sub, ← Finset.sum_sub_distrib]
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i))
    (show 0 ≤ (2 ^ p : ℝ)⁻¹ by positivity)
  have hn : (2 ^ p : ℝ)⁻¹ * ∑ _ : Reg p, loss = loss := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  exact hh.trans_eq hn

section Mean
variable {n m : ℕ} (src dst : Fin m → Fin n) (T rho xi omega zeta : ℚ)
variable (N K : ℕ) (hN : 0 < N) (b s : ℕ) (Bhat : Matrix (Fin n) (Fin n) ℚ)
variable (kUPM kSing a d : ℕ)

/-- Complete same-tape comparison to the previously certified raw output.
No precision assumptions are needed: the UPM/fallback words are identical. -/
theorem mean_energy_gap (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f) :
    (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity
        (RawAllCoinFixedWord.allCoinWord src dst T rho xi omega zeta N K hN b s Bhat
          (tapeMatching src dst T xi omega N K hN b s Bhat kUPM) a d bits))).re -
    (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity
        (decodedWord n (output src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits)))).re ≤
      (3 / 4 : ℝ) * m / ((kSing : ℝ) + 1) := by
  simp_rw [decoded_output]
  have h := average_loss_of_fibers (globalGraphHamiltonian (fun _ : Fin m => 1) src dst)
    (3 * n * b + a + n * d) n
    (fun prior basis => executeDensity (referencePrefix src dst T rho xi omega zeta N K hN b s Bhat kUPM a d prior basis))
    (fun prior basis => executeDensity (prefixWord src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d prior basis))
    ((3 / 4 : ℝ) * m / ((kSing : ℝ) + 1))
    (prefix_energy_gap src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d hne hsimple)
  have ho := (pairEquiv (3 * n * b + a + n * d) n).sum_comp
    (fun tapes => (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity
      (referencePrefix src dst T rho xi omega zeta N K hN b s Bhat kUPM a d tapes.1 tapes.2))).re)
  have hn := (pairEquiv (3 * n * b + a + n * d) n).sum_comp
    (fun tapes => (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity
      (prefixWord src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d tapes.1 tapes.2))).re)
  change _ ≤ _ at h
  change (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * _ -
    (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * _ ≤ _
  rw [show (∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity
        (RawAllCoinFixedWord.allCoinWord src dst T rho xi omega zeta N K hN b s Bhat
          (tapeMatching src dst T xi omega N K hN b s Bhat kUPM) a d bits))).re) = _ from ho]
  rw [show (∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity
        (word src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits))).re) = _ from hn]
  exact h

/-- The same generated word retains the original gate-length bound. -/
theorem word_length (hne : ∀ e, src e ≠ dst e) (hn : 1 ≤ n)
    (hT : 0 < T) (hrho : 0 < rho) (hxi : 0 < xi) (homega : 0 < omega) (hzeta : 0 < zeta) (hzeta1 : zeta ≤ 1)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    ((word src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits).length : ℚ) ≤ 864 * n / zeta := by
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  apply RawAllCoinFixedWord.emit_length_bound _ _ _ _ _ _ _ _ _ _ hzeta hzeta1 hrho
    (canonicalMatching_valid src dst hne _) (ComputedSingletMatching.matching_valid src dst hne kSing) ?_ ?_
  · intro hf v
    exact le_of_not_gt (fun h => (decide_eq_false_iff_not.mp hf) ⟨v, h⟩)
  · intro hf p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    have he' : e ∈ (positiveIntegerMatching src dst
        (fun e => (projectionInterval T N K hN b Bhat seeds.1 xi s (src e) (dst e)).2)
        omega (tapeMatching src dst T xi omega N K hN b s Bhat kUPM seeds.1)).val := by simpa using he
    have hw := (Finset.mem_filter.mp he').2
    have hu := (projectionInterval_sound T rho xi hT hrho hxi N K hN b hn Bhat hcol
      seeds.1 s hprecision hf (src e) (dst e)).2.1
    exact (conservativeGainWeight_pos_excess _ _ _ homega hu hw).le

theorem output_length (bits : Reg (3 * n * b + a + n * d + n)) :
    (output src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits).length ≤
      (4 * n + 19) * (word src dst T rho xi omega zeta N K hN b s Bhat kUPM kSing a d bits).length + 1 :=
  FixedBasisPreparation.wordBits_length_le _

end Mean

/-- Both selectors are computed in the same decoded execution. The remaining
inputs are feasible rational SDP data and the original numerical precision. -/
theorem fair_bits_r05_both_matching_energy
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
    (kUPM kSing : ℕ)
    (a d : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    let out := fun bits => decodedWord n (output src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      ζ N K hN b s (rationalFactor Cq L k) kUPM kSing a d bits)
    (∀ bits, (executeDensity (out bits)).PosSemidef ∧ Matrix.trace (executeDensity (out bits)) = 1 ∧
      QueryCount (fixedCircuit (out bits)) = 0 ∧ GateCount (fixedCircuit (out bits)) = (out bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((kUPM : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ + (3 / 4 : ℝ) / ((kSing : ℝ) + 1)) * m ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity (out bits))).re := by
  intro out
  have hprior := ComputedMatchingGateEnergy.fair_bits_r05_raw_word_energy hn src dst hne hsimple
    Cq x hfeasible beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk
    hT hTlarge hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision
    kUPM a d ζ hζ hζ1
  have hp := hprior.2
  simp_rw [RawAllCoinFixedWord.decoded_allCoinOutput] at hp
  have hg := mean_energy_gap src dst T (r05Radius n beta) (beta / 100) (beta / 100) ζ N K hN b s
    (rationalFactor Cq L k) kUPM kSing a d hne hsimple
  refine ⟨fun bits => ?_, ?_⟩
  · have h := executeDensity_physical (out bits)
    have hc := fixedCircuit_counts (out bits)
    exact ⟨h.1, h.2, hc.1, hc.2.1⟩
  · dsimp only [out]
    rw [show (3 / 4 : ℝ) * m / ((kSing : ℝ) + 1) =
      ((3 / 4 : ℝ) / ((kSing : ℝ) + 1)) * m from by ring] at hg
    nlinarith only [hp, hg]

/-- The two explicit exchange choices and the existing finite coin/gate
budgets keep the full Hamiltonian loss of the statement strictly below beta/2. -/
theorem total_loss_lt_half (beta : ℝ) (a d n : ℕ) (zeta : ℝ) (hbeta : 0 < beta)
    (houter : 1 / (2 ^ a : ℝ) ≤ beta / 100)
    (hsingle : 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) ≤ beta / 100)
    (hgate : 6 * (n : ℝ) * zeta ≤ 3 * beta / 50) :
    (148207 / 1562500 : ℝ) * beta +
      (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((⌈1 / beta⌉₊ : ℝ) + 1) +
      1 / (2 ^ a : ℝ) + 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * zeta +
      (3 / 4 : ℝ) / ((⌈10 / beta⌉₊ : ℝ) + 1) < beta / 2 := by
  have hmain := ComputedMatchingGateEnergy.total_loss_lt_ceil beta a d n zeta hbeta houter hsingle hgate
  have hc := (div_le_iff₀ hbeta).mp (Nat.le_ceil (10 / beta))
  have hs : (3 / 4 : ℝ) / ((⌈10 / beta⌉₊ : ℝ) + 1) ≤ 3 * beta / 40 := by
    apply (div_le_iff₀ (by positivity : 0 < (⌈10 / beta⌉₊ : ℝ) + 1)).mpr
    nlinarith
  linarith

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedBothMatchingWord
