import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSingletonPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionIntervals
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Actual singleton tapes through the matching target

Pair replacement is linear and preserves physicality for a valid matching.
The actual singleton-tape average therefore approximates the same UPM target
with error `2*n*2^-a*m`, not an exponential dimension factor. These are
post-replacement density targets; gate implementation and purity of the full
selected-pair path are not inferred from this channel representation.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedSingletonPreparation
open PhysicalGlobalState MatchingAugmentedSDP FiniteSamplingEnergy FiniteProductCoin
open DyadicSingletonPreparation ActualGaussianProjection ActualProjectionIntervals
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding

noncomputable section

def replaceMap {n : ℕ} (u v : Fin n) (pair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ where
  toFun := replaceTwoQubit u v pair
  map_add' := by
    intro A B
    ext x y
    simp [replaceTwoQubit, traceOutTwoQubits, Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro c A
    ext x y
    simp [replaceTwoQubit, traceOutTwoQubits, Matrix.smul_apply, Finset.mul_sum,
      mul_left_comm]

def matchingMap {n : ℕ} (vb : Fin n → Fin 3 → ℝ) : List (Fin n × Fin n) →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | [] => LinearMap.id
  | (u, v) :: rest =>
      (replaceMap u v (WholeGraphMatchingEnergy.filteredPairDensity (vb u) (vb v))).comp
        (matchingMap vb rest)

theorem matchingMap_physical {n : ℕ} (vb : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vb v k ^ 2 = 1) (M : List (Fin n × Fin n))
    (hM : IsValidMatching M) (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hA : A.PosSemidef) (ht : Matrix.trace A = 1) :
    (matchingMap vb M A).PosSemidef ∧ Matrix.trace (matchingMap vb M A) = 1 := by
  induction M with
  | nil => exact ⟨hA, ht⟩
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hne, _, _, hrest⟩
    have h := ih hrest
    change (replaceTwoQubit u v (WholeGraphMatchingEnergy.filteredPairDensity (vb u) (vb v))
      (matchingMap vb rest A)).PosSemidef ∧ _
    refine ⟨replaceTwoQubit_filteredPairDensity_posSemidef u v (vb u) (vb v) (hv u) (hv v) h.1, ?_⟩
    change Matrix.trace (replaceTwoQubit u v (WholeGraphMatchingEnergy.filteredPairDensity (vb u) (vb v))
      (matchingMap vb rest A)) = 1
    rw [replaceTwoQubit_trace u v hne, filteredPairDensity_trace_one _ _ (hv u) (hv v), h.2, mul_one]

theorem matchingMap_base_eq {n : ℕ} (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) :
    matchingMap vb M (baseProductState vb) = globalUPMDensity vb M := by
  induction M with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    change replaceTwoQubit u v _ (matchingMap vb rest (baseProductState vb)) = _
    rw [ih]
    rfl

def matchedPath {n : ℕ} (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n))
    (a : ℕ) (bits : Reg (n * a)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  matchingMap vb M (productPath vb a bits)

theorem matchedPath_physical {n : ℕ} (vb : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vb v k ^ 2 = 1) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (a : ℕ) (bits : Reg (n * a)) :
    (matchedPath vb M a bits).PosSemidef ∧ Matrix.trace (matchedPath vb M a bits) = 1 := by
  have hp := productPath_physical vb hv a bits
  exact matchingMap_physical vb hv M hM _ hp.1 hp.2

theorem matched_average_eq {n : ℕ} (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) (a : ℕ) :
    fairBitAverageDensity (n * a) (matchedPath vb M a) =
      matchingMap vb M (fairBitAverageDensity (n * a) (productPath vb a)) := by
  simp only [fairBitAverageDensity, matchedPath,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_sum, map_smul]

/-- Full-graph preparation error after the same valid matching replacement.
Physicality and distribution accuracy are derived, not input certificates. -/
theorem matched_singleton_energy_error {n : ℕ} {E : Type*} [Fintype E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (vb : Fin n → Fin 3 → ℝ) (hv : ∀ v, ∑ k, vb v k ^ 2 = 1)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) (a : ℕ) :
    |(Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * globalUPMDensity vb M)).re -
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity (n * a) (matchedPath vb M a))).re| ≤
        2 * (n : ℝ) * (1 / (2 ^ a : ℝ)) * Fintype.card E := by
  have hp := positiveMass_bounds a
  let energy := fun c : Fin n → Fin 2 =>
    (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
      matchingMap vb M (productOuter vb c))).re
  have hb (c : Fin n → Fin 2) : 0 ≤ energy c ∧ energy c ≤ Fintype.card E := by
    have hbase := productOuter_physical vb hv c
    have hphys := matchingMap_physical vb hv M hM _ hbase.1 hbase.2
    have he := graph_density_energy_bounds (fun _ : E => 1) (fun _ => by norm_num)
      src dst hne _ hphys.1 hphys.2
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using he
  rw [← matchingMap_base_eq vb M, baseProductState_weighted_eq vb hv,
    matched_average_eq, average_product_weighted_eq]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have he := product_expectation_error n (49 / 50) (positiveMass a : ℝ) (Fintype.card E)
    (by norm_num) (by norm_num) hp.1 hp.2.1 energy (fun c => (hb c).1) (fun c => (hb c).2)
  apply he.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp.2.2 (by positivity : 0 ≤ 2 * (n : ℝ)))
    (Nat.cast_nonneg (Fintype.card E))

/-- Consume the actual projection and positive-filtered matching. There is
no unit, matching-validity or mixture-error certificate among the inputs. -/
theorem actual_matching_singleton_energy_error {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (main : Reg (3 * n * b))
    (jSolver : GraphMatchingIndex src dst) (a : ℕ) :
    let vb := projectedBloch T N K hN b Bhat main
    let upper := fun e => (projectionInterval T N K hN b Bhat main xi s (src e) (dst e)).2
    let M := graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)
    |(Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * globalUPMDensity vb M)).re -
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity (n * a) (matchedPath vb M a))).re| ≤
        2 * (n : ℝ) * (1 / (2 ^ a : ℝ)) * Fintype.card E := by
  exact matched_singleton_energy_error src dst hne _ (projectedBloch_unit T N K hN b Bhat main) _
    (graphMatchingCandidate_isValid src dst hne _) a

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedSingletonPreparation
