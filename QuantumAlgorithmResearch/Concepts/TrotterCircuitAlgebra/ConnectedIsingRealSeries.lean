module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingCoefficientSeries
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingComplexifiedNorm
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.SuzukiFourth
/-! Exact complexification bridges for the actual real exponential series. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

def realParticleComplexification (n : ℕ) :
    SingleParticle n →ₐ[ℝ] Matrix (MajoranaIndex n) (MajoranaIndex n) ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix

theorem realParticleComplexification_norm {n : ℕ} (K : SingleParticle n) :
    ‖realParticleComplexification n K‖ = ‖K‖ := complexified_norm_eq K

theorem coefficientWord_complexification {n : ℕ} (xs : List (SingleParticle n)) (j : ℕ) :
    realParticleComplexification n (PowerSeries.coeff j (coefficientWord xs)) =
      suzukiSeries (xs.map (realParticleComplexification n)) j := by
  induction xs generalizing j with
  | nil =>
    cases j <;> simp [coefficientWord]
  | cons X xs ih =>
    have hw : coefficientWord (X::xs) = coefficientExp X 1 * coefficientWord xs := rfl
    rw [hw,PowerSeries.coeff_mul,map_sum]
    simp only [List.map_cons,suzukiSeries]
    apply Finset.sum_congr rfl
    intro kl _
    rw [map_mul,ih,coefficientExp_coeff,map_smul,map_pow]
    simp [one_div]

@[simp] theorem coefficientWord_zero {n : ℕ} (xs : List (SingleParticle n)) :
    PowerSeries.coeff 0 (coefficientWord xs) = 1 := by
  apply Matrix.map_injective Complex.ofReal_injective
  change realParticleComplexification n (PowerSeries.coeff 0 (coefficientWord xs)) =
    realParticleComplexification n 1
  rw [coefficientWord_complexification,suzukiSeries_zero,map_one]

theorem realParticleComplexification_exp {n : ℕ} (K : SingleParticle n) :
    realParticleComplexification n (NormedSpace.exp K) =
      NormedSpace.exp (realParticleComplexification n K) := by
  let f := realParticleComplexification n
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf K
    (by simp [NormedSpace.expSeries_radius_eq_top])

theorem realExpProduct_complexification {n : ℕ} (xs : List (SingleParticle n)) (t : ℝ) :
    realParticleComplexification n (realExpProduct xs t) =
      suzukiExponentialWord (xs.map (realParticleComplexification n)) t := by
  simp only [realExpProduct,suzukiExponentialWord,map_list_prod,List.map_map,
    Function.comp_def,realParticleComplexification_exp,map_smul]

theorem realParticleComplexification_mass {n : ℕ} (xs : List (SingleParticle n)) :
    suzukiMass (xs.map (realParticleComplexification n)) = (xs.map norm).sum := by
  simp only [suzukiMass,List.map_map,Function.comp_def,realParticleComplexification_norm]

theorem real_word_taylor_tail {n : ℕ} (xs : List (SingleParticle n)) (t : ℝ) (m : ℕ) :
    ‖realExpProduct xs t - ∑ j ∈ Finset.range m,
        t^j • PowerSeries.coeff j (coefficientWord xs)‖ ≤
      Real.exp (|t| * (xs.map norm).sum) * (|t| * (xs.map norm).sum)^m / (m.factorial : ℝ) := by
  have h := general_trotter_taylor_tail (xs.map (realParticleComplexification n)) t m
  rw [←realParticleComplexification_mass xs]
  rw [←realParticleComplexification_norm]
  simpa only [map_sub,map_sum,map_smul,realExpProduct_complexification,
    coefficientWord_complexification] using! h

#print axioms realParticleComplexification_norm
#print axioms coefficientWord_complexification
#print axioms coefficientWord_zero
#print axioms realParticleComplexification_exp
#print axioms realExpProduct_complexification
#print axioms realParticleComplexification_mass
#print axioms real_word_taylor_tail
end TrotterConnectedIsingResearch
