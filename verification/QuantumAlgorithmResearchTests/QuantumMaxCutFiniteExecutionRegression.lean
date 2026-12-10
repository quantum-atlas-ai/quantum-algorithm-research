import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSamplingEnergy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding
open EndToEndQuantumApproximation GeneralGraphStateRounding MatchingRelaxationRounding
open FiniteSamplingEnergy
open GaussianPairModel ConservativeMatchingRounding WholeGraphMatchingEnergy

-- The conclusion is the actual Hamiltonian average over a fixed-length fair
-- bit string. Neither an expected-energy inequality nor integrability of an
-- arbitrary compiled scalar is supplied as a hypothesis.
example
    {V E Ω : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ) (h : MatchingRelaxationFeasible src dst C x)
    (b : ℕ) (ρ : (Fin b → Bool) → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ∀ s, (ρ s).PosSemidef) (htr : ∀ s, Matrix.trace (ρ s) = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ V) (seed : Ω → Fin b → Bool)
    (hZ : MeasurePreserving Z μ (threeRowLaw V))
    (hseed : MeasurePreserving seed μ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure)
    (good : Set Ω) (hgood : MeasurableSet good)
    (β : ℝ) (hβ : 0 ≤ β) (hprob : μ.real goodᶜ ≤ (37 / 500 : ℝ) * β)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        (176 / 15625 : ℝ) * β * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ (seed ω))).re) :
    idealRatio * (∑ e : E, w e * cardEdgeVal (C (src e) (dst e))) -
        (5329 / 62500 : ℝ) * β * (∑ e : E, w e) ≤
      (2 ^ b : ℝ)⁻¹ * ∑ s : Fin b → Bool,
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ s)).re :=
  fair_bits_r05_energy_of_coupling w hw src dst hne hsimple C x h b ρ hρ htr
    μ Z seed hZ hseed good hgood β hβ hprob hlocal

-- A genuine bad event: f(true)=1 and g(true)=0, so a pointwise zero-loss
-- claim is false. Paying its probability 1/2 makes the integrated bound hold.
example :
    (∫ b : Bool, (if b then (1 : ℝ) else 0)
      ∂(PMF.uniformOfFintype' Bool).toMeasure) - 1 / 2 ≤ 0 := by
  classical
  let μ := (PMF.uniformOfFintype' Bool).toMeasure
  have hprob : μ.real ({false} : Set Bool)ᶜ ≤ (1 / 2 : ℝ) := by
    have hcompl : ({false} : Set Bool)ᶜ = {true} := by
      ext b
      cases b <;> simp
    rw [hcompl, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    norm_num [PMF.uniformOfFintype'_apply]
  have h := integral_loss_of_good_event μ (fun b : Bool => if b then (1 : ℝ) else 0)
    (fun _ => 0) Integrable.of_finite Integrable.of_finite {false}
    (MeasurableSet.singleton _) 1 0 (1 / 2) (by norm_num) (by norm_num) hprob
    (by intro b; cases b <;> norm_num)
    (by intro _; exact le_rfl)
    (by intro b hb; simp only [Set.mem_singleton_iff] at hb; subst b; norm_num)
  simpa using h

-- Zero bits is the deterministic seed case; it must not require b>0.
example (f : (Fin 0 → Bool) → ℝ) :
    (∫ s, f s ∂(PMF.uniformOfFintype' (Fin 0 → Bool)).toMeasure) =
      ∑ s : Fin 0 → Bool, f s := by
  simpa using fair_bits_expectation 0 f

-- Auxiliary branch coins are averaged before the local comparison, and the
-- conclusion expands the actual outputs on both independent finite tapes.
example
    {V E Ω : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ) (h : MatchingRelaxationFeasible src dst C x)
    (b a : ℕ)
    (out : (Fin b → Bool) → (Fin a → Bool) → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hpos : ∀ s t, (out s t).PosSemidef) (htrace : ∀ s t, Matrix.trace (out s t) = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ V) (seed : Ω → Fin b → Bool)
    (hZ : MeasurePreserving Z μ (threeRowLaw V))
    (hseed : MeasurePreserving seed μ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure)
    (good : Set Ω) (hgood : MeasurableSet good)
    (β : ℝ) (hβ : 0 ≤ β) (hprob : μ.real goodᶜ ≤ (37 / 500 : ℝ) * β)
    (ε_out : ℝ) (hε_out : 0 ≤ ε_out)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        ((176 / 15625 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst *
        fairBitAverageDensity a (out (seed ω)))).re) :
    idealRatio * (∑ e : E, w e * cardEdgeVal (C (src e) (dst e))) -
        ((5329 / 62500 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (2 ^ (b + a) : ℝ)⁻¹ *
        ∑ st : (Fin b → Bool) × (Fin a → Bool),
          (Matrix.trace (globalGraphHamiltonian w src dst * out st.1 st.2)).re :=
  fair_bits_r05_joint_output_energy w hw src dst hne hsimple C x h b a out hpos htrace
    μ Z seed hZ hseed good hgood β hβ hprob ε_out hε_out hlocal

-- A rational computation, including the exact zero-gain threshold.
example : conservativeGainWeight (-1) (1 / 100) = 15 := by
  norm_num [conservativeGainWeight]
  apply (Nat.floor_eq_iff (by norm_num : (0 : ℚ) ≤ 399 / 25)).2
  norm_num
example : conservativeGainWeight (25 / 32) (1 / 100) = 0 := by
  norm_num [conservativeGainWeight]
example : conservativeGainWeight 1 (1 / 100) = 0 := by
  norm_num [conservativeGainWeight]

-- Only natural-weight optimality is supplied; the physical energy loss and
-- positivity/trace-one of the actual filtered matching output are conclusions.
example {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ v, ∑ k : Fin 3, (vBloch v k) ^ 2 = 1)
    (lower upper : E → ℚ) (omega : ℚ) (xi : ℝ) (hω : 0 < omega)
    (hlo : ∀ e, (lower e : ℝ) ≤ blochInner (vBloch (src e)) (vBloch (dst e)))
    (hhi : ∀ e, blochInner (vBloch (src e)) (vBloch (dst e)) ≤ (upper e : ℝ))
    (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
    (jSolver : GraphMatchingIndex src dst)
    (hopt : ∀ j : GraphMatchingIndex src dst,
      (∑ e ∈ j.val, conservativeGainWeight (upper e) omega) ≤
        ∑ e ∈ jSolver.val, conservativeGainWeight (upper e) omega) :
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rho := globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected)
    rho.PosSemidef ∧ Matrix.trace rho = 1 ∧
      ∀ j : GraphMatchingIndex src dst,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
          globalUPMDensity vBloch (graphMatchingCandidate src dst j))).re -
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rho)).re ≤
            (j.val.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) :=
  conservativeMatching_upm_energy_bound src dst hne hsimple vBloch hv lower upper omega xi
    hω hlo hhi hwidth jSolver hopt
