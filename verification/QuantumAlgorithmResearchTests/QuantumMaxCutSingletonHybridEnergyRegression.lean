import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualSingletonHybridEnergy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualFairBitHybridEnergy
open EndToEndQuantumApproximation FiniteSamplingEnergy DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding RationalGramFactor
open StarBoundsAndGramRounding UniformGaussianBins ActualHybridOuterMixture
open MatchedSingletonPreparation ActualSingletonHybridEnergy

-- This concrete order distinguishes main/outer/singleton blocks. Both
-- inverse directions also work when one or every block has zero length.
example : tripleEquiv 1 1 2 ![false, true, false, true] =
    (![false], ![true], ![false, true]) := by decide +kernel
example (p a c : ℕ) (bits : Reg (p + a + c)) :
    (tripleEquiv p a c).symm (tripleEquiv p a c bits) = bits :=
  (tripleEquiv p a c).symm_apply_apply bits
example : tripleEquiv 0 0 0 (fun i => Fin.elim0 i) =
    ((fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)) := by decide +kernel

private def noEdges : Fin 0 → Fin 1 := Fin.elim0
private def factor : Matrix (Fin 1) (Fin 1) ℚ := 1
private def mainTape : Reg 3 := fun _ => false

-- Fallback ignores both auxiliary blocks. A zero-bit outer coin chooses
-- MATCH even on an accepted main tape, independently of singleton bits.
example (a d : ℕ) (outer : Reg a) (single : Reg (1 * d)) :
    singletonTargetDensity noEdges noEdges 2 1 (1/2) (1/2) 1 0 (by decide) 1 7 factor
      (emptyGraphMatchingIndex noEdges noEdges) mainTape a outer d single = globalSingletDensity [] := by
  have hf : fallbackNeeded 2 1 0 (by decide) 1 factor mainTape 1 = true := by decide +kernel
  simp only [singletonTargetDensity, hf, ↓reduceIte]
example (d : ℕ) (single : Reg (1 * d)) :
    singletonTargetDensity noEdges noEdges 2 1 (1/2) (1/2) 2 0 (by decide) 1 7 factor
      (emptyGraphMatchingIndex noEdges noEdges) mainTape 0 (fun i => Fin.elim0 i) d single =
        singletTarget noEdges noEdges := by
  have hf : fallbackNeeded 2 2 0 (by decide) 1 factor mainTape 1 = false := by decide +kernel
  have ho : mixCounted 0 (fun i => Fin.elim0 i) = (false, 2) := by decide +kernel
  simp only [singletonTargetDensity, hf, ho, Bool.false_eq_true, ↓reduceIte]

-- Complete literal flat-tape statement. The conditional singleton error and
-- previously derived two-tape mean are conclusions, not supplied bounds.
example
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
    let out := flatTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d
    (∀ bits, (out bits).PosSemidef ∧ Matrix.trace (out bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * out bits)).re :=
  fair_bits_r05_singleton_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta
    N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta
    hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
