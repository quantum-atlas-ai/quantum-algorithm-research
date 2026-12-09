import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockProductPure
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinHybridEnergy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionMatching
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! # Actual matching paths have explicit pure target amplitudes

Positive integer-weight filtering and sound actual projection intervals
force each retained UPM pair into its pure matched-pair branch. Disjoint
replacement then gives a product of pair and unmatched-singleton amplitudes.
This remains a target-state statement before finite gate synthesis and
paid graph-input producer/decoder machines.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualPureHybridTarget
open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

noncomputable section

theorem matchingMap_eq_pureMatchingMap {n : ℕ} (vb : Fin n → Fin 3 → ℝ)
    (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (M : List (Fin n × Fin n))
    (hpure : ∀ p ∈ M, filteredPairDensity (vb p.1) (vb p.2) = outerProduct (φ p)) :
    matchingMap vb M = pureMatchingMap φ M := by
  induction M with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    have ht : ∀ p ∈ rest, filteredPairDensity (vb p.1) (vb p.2) = outerProduct (φ p) :=
      fun p hp => hpure p (List.mem_cons_of_mem _ hp)
    ext A x y
    change replaceTwoQubit u v (filteredPairDensity (vb u) (vb v)) (matchingMap vb rest A) x y = _
    rw [hpure (u, v) (by simp), ih ht]
    rfl

def upmVector {n : ℕ} (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n))
    (d : ℕ) (single : Reg (n * d)) : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) :=
  blockVector (fun v => blochCoinSpinor (vb v) (labels n d single v))
    (fun p => matchedPairState (vb p.1) (vb p.2)) M

theorem matchedPath_eq_outerProduct {n : ℕ} (vb : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vb v k ^ 2 = 1) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (hpure : ∀ p ∈ M, filteredPairDensity (vb p.1) (vb p.2) =
      outerProduct (matchedPairState (vb p.1) (vb p.2)))
    (d : ℕ) (single : Reg (n * d)) :
    matchedPath vb M d single = outerProduct (upmVector vb M d single) := by
  unfold matchedPath productPath productOuter
  rw [matchingMap_eq_pureMatchingMap vb _ M hpure]
  exact pureMatchingMap_eq_outerProduct _
    (fun v => blochCoinSpinor_trace (vb v) (hv v) _) _ M hM

/-- Strict positivity is read from the actual filtered edge set. No pair
purity or gain certificate is supplied. -/
theorem selected_filteredPair_pure {n : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin n) (vb : Fin n → Fin 3 → ℝ) (upper : E → ℚ)
    (omega : ℚ) (homega : 0 < omega)
    (hupper : ∀ e, blochInner (vb (src e)) (vb (dst e)) ≤ (upper e : ℝ))
    (jSolver : GraphMatchingIndex src dst) (p : Fin n × Fin n)
    (hp : p ∈ graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)) :
    filteredPairDensity (vb p.1) (vb p.2) = outerProduct (matchedPairState (vb p.1) (vb p.2)) := by
  change p ∈ (positiveIntegerMatching src dst upper omega jSolver).val.toList.map
    (fun e => (src e, dst e)) at hp
  rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
  have ha : 0 < conservativeGainWeight (upper e) omega :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
  have hpos := conservativeGainWeight_pos_excess
    (blochInner (vb (src e)) (vb (dst e))) (upper e) omega homega (hupper e) ha
  simp only [filteredPairDensity, if_pos hpos.le]

/-- Explicit amplitudes on all four actual coin blocks. -/
def allCoinVector {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n)) : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  if fallbackNeeded T N K hN b Bhat seeds.1 rho then Pi.single (labelEquiv n tapes.2) 1 else
    if (mixCounted a seeds.2.1).1 then
      let upper := fun e => (projectionInterval T N K hN b Bhat seeds.1 xi s (src e) (dst e)).2
      upmVector (projectedBloch T N K hN b Bhat seeds.1)
        (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega (jSolver seeds.1)))
        d seeds.2.2
    else singletVector (graphMatchingCandidate src dst
      (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
        (emptyGraphMatchingIndex src dst))) (labelEquiv n tapes.2)

section Factor
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
variable (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
variable (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
variable (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
variable (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
variable (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
variable (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
variable (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
variable (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
variable (T rho xi omega : ℚ) (hT : 0 < T) (hrho : 0 < rho) (hxi : 0 < xi) (homega : 0 < omega)
variable (N K : ℕ) (hN : 0 < N) (b s : ℕ) (main : Reg (3 * n * b))
variable (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
variable (hfallback : fallbackNeeded T N K hN b (rationalFactor Cq L k) main rho = false)
variable (jSolver : GraphMatchingIndex src dst) (d : ℕ) (single : Reg (n * d))

include hne hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi homega
  hprecision hfallback in
omit [Fintype E] in
/-- Actual factor, interval and positive matching filtering imply exact UPM
pure-path identity on every accepted main tape, including bad coupling tapes.
No matching optimality or interval/purity certificate is required. -/
theorem rationalFactor_matchedPath_eq_outerProduct :
    let vb := projectedBloch T N K hN b (rationalFactor Cq L k) main
    let upper := fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) main xi s (src e) (dst e)).2
    let M := graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)
    matchedPath vb M d single = outerProduct (upmVector vb M d single) := by
  have hi (e : E) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi
    N K hN b main s hprecision hfallback (src e) (dst e)
  exact matchedPath_eq_outerProduct _ (projectedBloch_unit T N K hN b (rationalFactor Cq L k) main) _
    (graphMatchingCandidate_isValid src dst hne _)
    (fun p hp => selected_filteredPair_pure src dst _ _ omega homega (fun e => (hi e).2.1) jSolver p hp)
    d single
variable (jFull : Reg (3 * n * b) → GraphMatchingIndex src dst) (a : ℕ)
variable (bits : Reg (3 * n * b + a + n * d + n))

include hne hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi homega hprecision in
/-- Every full tape, including fallback and bad-coupling tapes, denotes the
explicit pure target. Accepted paths obtain pair purity from actual intervals. -/
theorem rationalFactor_allCoinFlatTarget_eq_outerProduct :
    allCoinFlatTarget src dst T rho xi omega N K hN b s (rationalFactor Cq L k) jFull a d bits =
      outerProduct (allCoinVector src dst T rho xi omega N K hN b s (rationalFactor Cq L k) jFull a d bits) := by
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  have hout : allCoinFlatTarget src dst T rho xi omega N K hN b s (rationalFactor Cq L k) jFull a d bits =
      if fallbackNeeded T N K hN b (rationalFactor Cq L k) seeds.1 rho then basisPath tapes.2 else
        if (mixCounted a seeds.2.1).1 then
          flatTargetDensity src dst T rho xi omega N K hN b s (rationalFactor Cq L k) jFull a d tapes.1
        else singletTapeTarget src dst tapes.2 := rfl
  have hvec : allCoinVector src dst T rho xi omega N K hN b s (rationalFactor Cq L k) jFull a d bits =
      if fallbackNeeded T N K hN b (rationalFactor Cq L k) seeds.1 rho then Pi.single (labelEquiv n tapes.2) 1 else
        if (mixCounted a seeds.2.1).1 then
          let upper := fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) seeds.1 xi s (src e) (dst e)).2
          upmVector (projectedBloch T N K hN b (rationalFactor Cq L k) seeds.1)
            (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega (jFull seeds.1))) d seeds.2.2
        else singletVector (graphMatchingCandidate src dst
          (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
            (emptyGraphMatchingIndex src dst))) (labelEquiv n tapes.2) := rfl
  rw [hout, hvec]
  by_cases hf : fallbackNeeded T N K hN b (rationalFactor Cq L k) seeds.1 rho = true
  · simp only [hf, ↓reduceIte, basisPath]
  · by_cases ho : (mixCounted a seeds.2.1).1 = true
    · simp only [hf, ho, Bool.false_eq_true, ↓reduceIte]
      have hflat : flatTargetDensity src dst T rho xi omega N K hN b s (rationalFactor Cq L k) jFull a d tapes.1 =
          singletonTargetDensity src dst T rho xi omega N K hN b s (rationalFactor Cq L k)
            (jFull seeds.1) seeds.1 a seeds.2.1 d seeds.2.2 := rfl
      rw [hflat]
      simp only [singletonTargetDensity, hf, ho, Bool.false_eq_true, ↓reduceIte]
      exact rationalFactor_matchedPath_eq_outerProduct
        (src := src) (dst := dst) (hne := hne) (Cq := Cq) (beta := beta) (kappa := kappa)
        (L := L) (k := k) (hn := hn) (hbeta := hbeta) (hbeta1 := hbeta1)
        (hkappa := hkappa) (hkappa1 := hkappa1) (hC := hC) (hdiag := hdiag)
        (hfloor := hfloor) (hL := hL) (hk := hk) (T := T) (rho := rho) (xi := xi) (omega := omega)
        (hT := hT) (hrho := hrho) (hxi := hxi) (homega := homega) (N := N) (K := K) (hN := hN)
        (b := b) (s := s) (main := seeds.1) (hprecision := hprecision)
        (hfallback := Bool.eq_false_iff.mpr hf) (jSolver := jFull seeds.1) (d := d) (single := seeds.2.2)
    · simp only [hf, ho, Bool.false_eq_true, ↓reduceIte]
      exact singletPath_eq_outerProduct _ (graphMatchingCandidate_isValid src dst hne _) tapes.2

end Factor

/-- The complete fair-bit mean for explicit pure target amplitudes, before
finite gate synthesis or a paid graph-input machine. -/
theorem fair_bits_r05_pure_target_energy
    {n : ℕ} (hn : 2 ≤ n) {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (Cq : Matrix (Fin n) (Fin n) ℚ) (x : E → ℝ)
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
    (a d : ℕ) :
    let out := allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d
    (∀ bits,
      allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) jSolver a d bits = outerProduct (out bits) ∧
        Matrix.trace (outerProduct (out bits)) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * outerProduct (out bits))).re := by
  intro out
  have hprior := fair_bits_r05_all_coin_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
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
  · simpa only [hid] using hprior.2

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualPureHybridTarget
