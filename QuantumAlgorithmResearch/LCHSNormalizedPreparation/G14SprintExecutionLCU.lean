module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeCachedDataInput
public import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Mathlib.Tactic.FinCases

/-! # Same-input three-term LCU comparison

The baseline compiles the same three normalized coefficients and applies the same input oracle.
Positive common attenuation leaves the canonical preparation and phased selection matrices
equal, even on zero coefficient terms. Equality holds for the complete amplified word.
-/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Matrix
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Apply a common real scale to all three complex coefficients. -/
@[expose] def scaleCoefficients (scale : ℝ) (c : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => (scale : ℂ) * c j

/-- A positive common scale multiplies the mass by that scale. -/
theorem coefficientMass_scale (scale : ℝ) (c : Fin 3 → ℂ) (hscale : 0 < scale) :
    coefficientMass (scaleCoefficients scale c) = scale * coefficientMass c := by
  simp only [coefficientMass, scaleCoefficients, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hscale.le, Finset.mul_sum]

/-- Positive common scaling preserves the selected phase, including the zero convention. -/
private theorem coefficientPhase_scale (scale : ℝ) (z : ℂ) (hscale : 0 < scale) :
    coefficientPhase ((scale : ℂ) * z) = coefficientPhase z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hl : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
    simp only [coefficientPhase, ite_eq_right hz, ite_eq_right (mul_ne_zero hl hz), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hscale.le, Complex.ofReal_mul]
    exact mul_div_mul_left _ _ hl

/-- The canonical preparation uses the same amplitudes after positive common scaling. -/
private theorem coefficientPrepare_scale (scale : ℝ) (c : Fin 3 → ℂ) (hscale : 0 < scale) :
    coefficientPrepare (scaleCoefficients scale c) 0 = coefficientPrepare c 0 := by
  have hw (j : Fin 3) : ‖scaleCoefficients scale c j‖ / coefficientMass (scaleCoefficients scale c) =
      ‖c j‖ / coefficientMass c := by
    rw [coefficientMass_scale scale c hscale]
    simp only [scaleCoefficients, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale.le]
    exact mul_div_mul_left _ _ hscale.ne'
  simp only [coefficientPrepare, hw]

omit [Fintype I] [DecidableEq I] in
/-- The entire phased SELECT family is unchanged after positive common scaling. -/
private theorem phaseAbsorbed_scale (scale : ℝ) (c : Fin 3 → ℂ)
    (terms : Fin 3 → Matrix I I ℂ) (hscale : 0 < scale) :
    phaseAbsorbed (scaleCoefficients scale c) terms = phaseAbsorbed c terms := by
  funext j
  simp only [phaseAbsorbed, scaleCoefficients, coefficientPhase_scale scale (c j) hscale]

/-- The known matrix operations of the baseline in chronological order. -/
@[expose] def blockWord (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ) :
    List (Matrix (Fin 3 × I) (Fin 3 × I) ℂ) :=
  let R := prepareRegister (I := I) (coefficientPrepare c 0)
  R :: select (phaseAbsorbed c terms) :: Rᴴ :: []

/-- Executing those three operations gives the standard coefficient LCU unitary. -/
theorem blockWord_matrix (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ) :
    finiteInputWordMatrix (blockWord c terms) = coefficientLCUUnitary c terms 0 := by
  simp [finiteInputWordMatrix, blockWord, coefficientLCUUnitary, Matrix.mul_assoc]

/-- The ancilla-zero block of the chronological word is the normalized three-term sum. -/
theorem blockWord_compress (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ)
    (hc : 0 < coefficientMass c) :
    let F := prepareLift (I := I) (Ket (0 : Fin 3))
    compress F (finiteInputWordMatrix (blockWord c terms)) F =
      ∑ j, (c j / (coefficientMass c : ℂ)) • terms j := by
  dsimp only
  rw [blockWord_matrix, coefficientLCUUnitary_compress c terms 0 hc]

omit [Fintype I] in
/-- Positive common scaling preserves every letter of the chronological LCU block. -/
theorem blockWord_scale (scale : ℝ) (c : Fin 3 → ℂ)
    (terms : Fin 3 → Matrix I I ℂ) (hscale : 0 < scale) :
    blockWord (scaleCoefficients scale c) terms = blockWord c terms := by
  simp only [blockWord, coefficientPrepare_scale scale c hscale, phaseAbsorbed_scale scale c terms hscale]

/-- The normalized coefficient sum is unchanged by the same positive common scale. -/
theorem normalizedSum_scale {J : Type*} (scale : ℝ) (c : Fin 3 → ℂ)
    (terms : Fin 3 → Matrix J J ℂ)
    (hscale : 0 < scale) :
    (∑ j, (scaleCoefficients scale c j / (coefficientMass (scaleCoefficients scale c) : ℂ)) • terms j) =
      ∑ j, (c j / (coefficientMass c : ℂ)) • terms j := by
  have hl : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficientMass_scale scale c hscale, Complex.ofReal_mul]
  change (((scale : ℂ) * c j) / ((scale : ℂ) * (coefficientMass c : ℂ))) • terms j = _
  rw [mul_div_mul_left _ _ hl]

/-- At every chosen amplification depth, the two formulations use an identical circuit on the
same completion of the input oracle and the same designated input. -/
theorem amplifiedCompile_scale (scale : ℝ) (c : Fin 3 → ℂ)
    (terms : Fin 3 → Matrix I I ℂ) (B : Matrix I I ℂ) (i₀ : I) (r : ℕ) (hscale : 0 < scale) :
    staticLchsCompile (scaleCoefficients scale c) terms B 0 i₀ r =
      staticLchsCompile c terms B 0 i₀ r := by
  simp only [staticLchsCompile, coefficientPrepare_scale scale c hscale,
    phaseAbsorbed_scale scale c terms hscale]

/-- The actual expanded comparator word counts forward and adjoint input and SELECT accesses,
coefficient operations, and success reflections at the chosen amplification depth. -/
theorem amplifiedWord_counts (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ)
    (B : Matrix I I ℂ) (i₀ : I) (r : ℕ) (hc : 0 < coefficientMass c)
    (hterms : ∀ j, terms j ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup I ℂ) :
    (staticLchsWord r).count .inputF = r + 1 ∧ (staticLchsWord r).count .inputB = r ∧
    (staticLchsWord r).count .selectF = r + 1 ∧ (staticLchsWord r).count .selectB = r ∧
    (staticLchsWord r).count .coefF = 2 * r + 1 ∧ (staticLchsWord r).count .coefB = 2 * r + 1 ∧
    QueryCount (staticLchsCompile c terms B 0 i₀ r) = r ∧
    (staticLchsWord r).length = 10 * r + 4 := by
  obtain ⟨_, _, hsF, hsB, hiF, hiB, hcF, hcB, hmark, hlength⟩ :=
    static_lchs_actual_expanded_prepare_select_amplification I 3 c terms B 0 i₀ r hc hterms hB
  exact ⟨hiF, hiB, hsF, hsB, hcF, hcB, hmark, hlength⟩

omit [Fintype I] in
/-- The three Pauli coefficients and selected matrices form the affine rescaled propagator. -/
theorem rescaledSum_eq (P Q : Matrix I I ℂ) (a ω x y : ℝ) :
    (∑ j : Fin 3, rescaledCoefficients a ω x y j • rescaledUnitaries P Q j) =
      rescaledStep P Q a ω x y := by
  simp [rescaledCoefficients, rescaledUnitaries, Fin.sum_univ_succ, rescaledStep,
    shiftedGenerator, smul_add, smul_smul, mul_comm, mul_left_comm]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]

/-- The three selection branches are unitary when the two supplied Pauli matrices are unitary. -/
theorem rescaledTerms_unitary (P Q : Matrix I I ℂ) (hP : P ∈ Matrix.unitaryGroup I ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    ∀ j, rescaledUnitaries P Q j ∈ Matrix.unitaryGroup I ℂ := by
  intro j
  fin_cases j
  · simp [rescaledUnitaries]
  · simpa [rescaledUnitaries] using hP
  · simpa [rescaledUnitaries] using hQ

/-- The first measured LCU attempt applies the normalized sum to the actual supplied input
oracle column. The other columns are arbitrary subject to unitarity. -/
theorem initialBranch_eq (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ)
    (B : Matrix I I ℂ) (i₀ : I) (hc : 0 < coefficientMass c)
    (hterms : ∀ j, terms j ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup I ℂ) :
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    staticLchsDataBranch 0 (Run (preparedMark S) (staticLchsCompile c terms B 0 i₀ 0)
      (Ket (0, i₀))) = (∑ j, (c j / (coefficientMass c : ℂ)) • terms j) *ᵥ (B *ᵥ Ket i₀) :=
  static_lchs_actual_initial_data_branch I 3 c terms B 0 i₀ hc hterms hB

/-- Every successful attempt has the normalized density of the coefficient sum with its
common physical attenuation, using the same input column as the rescaled circuit. -/
theorem amplifiedDensity_eq_scaledSum (scale : ℝ) (c : Fin 3 → ℂ)
    (terms : Fin 3 → Matrix I I ℂ) (B : Matrix I I ℂ) (i₀ : I) (r : ℕ)
    (hscale : 0 < scale) (hc : 0 < coefficientMass c)
    (hterms : ∀ j, terms j ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup I ℂ) :
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    let output := Run (preparedMark S) (staticLchsCompile c terms B 0 i₀ r) (Ket (0, i₀))
    0 < MeasureProb output S →
    staticLchsOutputDensity (staticLchsDataBranch 0 output) =
      staticLchsOutputDensity (((scale : ℂ) • ∑ j, c j • terms j) *ᵥ (B *ᵥ Ket i₀)) := by
  dsimp only
  intro hp
  have hd := static_lchs_actual_postselected_density_invariant I 3 c terms B 0 i₀ r hc hterms hB hp
  have hmass : (coefficientMass c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hscaleC : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hsum : (∑ j, (c j / (coefficientMass c : ℂ)) • terms j) =
      ((coefficientMass c : ℂ)⁻¹) • ∑ j, c j • terms j := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, div_eq_mul_inv, mul_comm (c j)]
  rw [hd, hsum, Matrix.smul_mulVec, Matrix.smul_mulVec,
    static_lchs_output_density_smul _ _ (inv_ne_zero hmass),
    static_lchs_output_density_smul _ _ hscaleC]

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
