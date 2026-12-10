import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteProductCoin
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianProjection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! # Actual singleton coins on one complete finite Boolean tape

One actual 49/50 binary decoder is used per vertex. The complete tape is
split in vertex order, with bit index `t + a*v`. The conditional density is
the product of the actual local dyadic mixtures. Every path is an exact
pure product target; finite gate synthesis and pair replacement are separate.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSingletonPreparation
open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling FiniteSamplingEnergy PhysicalGlobalState
open FiniteBinaryCoin FiniteProductCoin

def singletonCDF : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2 where
  value j := if j.val = 0 then 0 else if j.val = 1 then 49 / 50 else 1
  monotone_value := by
    intro i j hij
    change i.val ≤ j.val at hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  first := by decide
  last := by decide

theorem cumulative_one : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative singletonCDF 1 = 49 / 50 := by
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, singletonCDF]

def positiveMass (a : ℕ) : ℚ := mass singletonCDF a

def coinLabel (a : ℕ) (bits : Reg a) : Fin 2 :=
  if (counted singletonCDF a bits).1 then 0 else 1

def blocksEquiv (n a : ℕ) : (Fin n → Reg a) ≃ Reg (n * a) :=
  (Equiv.curry (Fin n) (Fin a) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

def bitIndex {n a : ℕ} (v : Fin n) (t : Fin a) : Fin (n * a) := finProdFinEquiv (v, t)

theorem bitIndex_val {n a : ℕ} (v : Fin n) (t : Fin a) :
    (bitIndex v t).val = t.val + a * v.val := rfl

@[simp] theorem blocksEquiv_apply_index (n a : ℕ) (blocks : Fin n → Reg a)
    (v : Fin n) (t : Fin a) : blocksEquiv n a blocks (bitIndex v t) = blocks v t := by
  simp [blocksEquiv, bitIndex, Equiv.curry, Equiv.arrowCongr]

def labels (n a : ℕ) (bits : Reg (n * a)) : Fin n → Fin 2 :=
  fun v => coinLabel a ((blocksEquiv n a).symm bits v)

def productCounted (n a : ℕ) (bits : Reg (n * a)) : (Fin n → Fin 2) × ℕ :=
  (labels n a bits, ∑ v : Fin n, (counted singletonCDF a ((blocksEquiv n a).symm bits v)).2)

theorem productCounted_comparisons (n a : ℕ) (bits : Reg (n * a)) :
    (productCounted n a bits).2 ≤ 2 * n := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun v _ => comparisons singletonCDF a ((blocksEquiv n a).symm bits v))
  simpa only [productCounted, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_comm] using h

noncomputable def productProgram (n a : ℕ) : CostedLaw ((Fin n → Fin 2) × ℕ) :=
  (fairBitsCosted (n * a)).map (fun bc => (productCounted n a bc.1, bc.2))

theorem productProgram_paths (n a : ℕ) (z : ((Fin n → Fin 2) × ℕ) × ℕ)
    (hz : z ∈ (productProgram n a).support) : z.1.2 ≤ 2 * n ∧ z.2 = n * a := by
  obtain ⟨bc, hbc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  refine ⟨productCounted_comparisons n a bc.1, ?_⟩
  by_contra hne
  have hzero : fairBitsCosted (n * a) bc = 0 := by
    change fairBitsCosted (n * a) (bc.1, bc.2) = 0
    rw [fair_bit_program_joint_distribution, if_neg hne]
  exact ((PMF.mem_support_iff _ _).mp hbc) hzero

noncomputable section

def productOuter {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ) (c : Fin n → Fin 2) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  outerProduct (PiTensorState (fun v => blochCoinSpinor (vBloch v) (c v)))

def productPath {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ) (a : ℕ) (bits : Reg (n * a)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := productOuter vBloch (labels n a bits)

def localDensity (v : Fin 3 → ℝ) (a : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fairBitAverageDensity a (fun bits => outerProduct (blochCoinSpinor v (coinLabel a bits)))

theorem localDensity_eq (v : Fin 3 → ℝ) (a : ℕ) :
    localDensity v a =
      (positiveMass a : ℝ) • outerProduct (cartesianSpinor v) +
        (1 - (positiveMass a : ℝ)) • outerProduct (cartesianSpinor (fun k => -v k)) := by
  have hout : (fun bits : Reg a => outerProduct (blochCoinSpinor v (coinLabel a bits))) =
      branchDensity singletonCDF a (outerProduct (cartesianSpinor v))
        (outerProduct (cartesianSpinor (fun k => -v k))) := by
    funext bits
    unfold coinLabel branchDensity
    split_ifs <;> simp [blochCoinSpinor]
  unfold localDensity
  rw [hout, average_branch_eq]
  rfl

theorem productOuter_apply {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ)
    (c x y : Fin n → Fin 2) :
    productOuter vBloch c x y =
      ∏ v : Fin n, outerProduct (blochCoinSpinor (vBloch v) (c v)) (x v) (y v) := by
  simp only [productOuter, outerProduct_apply, piTensorState_apply, map_prod, Finset.prod_mul_distrib]

private theorem spinor_trace (v : Fin 3 → ℝ) (hv : ∑ k, v k ^ 2 = 1) (c : Fin 2) :
    Matrix.trace (outerProduct (blochCoinSpinor v c)) = 1 := by
  have hcart (w : Fin 3 → ℝ) (hw : ∑ k, w k ^ 2 = 1) :
      Matrix.trace (outerProduct (cartesianSpinor w)) = 1 := by
    have h := (spinorFrame_correct w hw).2
    rw [spinorFrame_column_zero] at h
    have he : outerProduct (cartesianSpinor w) = (1 / 2 : ℂ) • pauliObservable 1 w := by
      simpa only [pauliObservable, Complex.ofReal_one, one_smul] using h
    rw [he, Matrix.trace_smul, pauliObservable_trace]
    norm_num
  unfold blochCoinSpinor
  split_ifs
  · exact hcart v hv
  · exact hcart (fun k => -v k) (by simpa only [neg_sq] using hv)

/-- Local normalization, exposed for explicit matched-block amplitudes. -/
theorem blochCoinSpinor_trace (v : Fin 3 → ℝ) (hv : ∑ k, v k ^ 2 = 1) (c : Fin 2) :
    Matrix.trace (outerProduct (blochCoinSpinor v c)) = 1 := spinor_trace v hv c

/-- Every raw coin label prepares an exact pure product density, even when
the corresponding dyadic bucket has zero mass. -/
theorem productOuter_physical {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vBloch v k ^ 2 = 1) (c : Fin n → Fin 2) :
    (productOuter vBloch c).PosSemidef ∧ Matrix.trace (productOuter vBloch c) = 1 := by
  refine ⟨outerProduct_posSemidef _, ?_⟩
  change (∑ x : Fin n → Fin 2, productOuter vBloch c x x) = 1
  simp_rw [productOuter_apply]
  rw [sum_prod_functions (fun (v : Fin n) (b : Fin 2) =>
    outerProduct (blochCoinSpinor (vBloch v) (c v)) b b)]
  have h (v : Fin n) : (∑ b : Fin 2,
      outerProduct (blochCoinSpinor (vBloch v) (c v)) b b) = 1 :=
    spinor_trace (vBloch v) (hv v) (c v)
  simp_rw [h]
  simp

theorem productPath_physical {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vBloch v k ^ 2 = 1) (a : ℕ) (bits : Reg (n * a)) :
    (productPath vBloch a bits).PosSemidef ∧ Matrix.trace (productPath vBloch a bits) = 1 :=
  productOuter_physical vBloch hv _

/-- Averaging the actual flat tape equals the product of actual local
averages. The proof uses the exact block equivalence and finite fibers. -/
theorem average_product_eq {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ) (a : ℕ) :
    fairBitAverageDensity (n * a) (productPath vBloch a) =
      fun x y => ∏ v : Fin n, localDensity (vBloch v) a (x v) (y v) := by
  ext x y
  have hsum : (∑ bits : Reg (n * a), productPath vBloch a bits x y) =
      ∏ v : Fin n, ∑ block : Reg a,
        outerProduct (blochCoinSpinor (vBloch v) (coinLabel a block)) (x v) (y v) := by
    rw [← (blocksEquiv n a).sum_comp]
    simp only [productPath, productOuter_apply, labels, Equiv.symm_apply_apply]
    exact sum_prod_functions (fun (v : Fin n) (block : Reg a) =>
      outerProduct (blochCoinSpinor (vBloch v) (coinLabel a block)) (x v) (y v))
  have hscale : (((2 ^ (n * a) : ℝ)⁻¹ : ℝ) : ℂ) =
      ∏ _v : Fin n, (((2 ^ a : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [← inv_pow, ← pow_mul, Nat.mul_comm]
  simp only [fairBitAverageDensity, localDensity, Matrix.smul_apply, Matrix.sum_apply,
    Complex.real_smul]
  rw [hsum, hscale, ← Finset.prod_mul_distrib]

/-- The complete executed tape has the product of its actual dyadic label
weights. The quantum paths are the existing exact antipodal spinors. -/
theorem average_product_weighted_eq {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ) (a : ℕ) :
    fairBitAverageDensity (n * a) (productPath vBloch a) =
      ∑ c : Fin n → Fin 2, ((productWeight n (positiveMass a : ℝ) c : ℝ) : ℂ) •
        productOuter vBloch c := by
  rw [average_product_eq]
  ext x y
  have hlocal (v : Fin n) : localDensity (vBloch v) a (x v) (y v) =
      ∑ label : Fin 2, ((weight (positiveMass a : ℝ) label : ℝ) : ℂ) *
        outerProduct (blochCoinSpinor (vBloch v) label) (x v) (y v) := by
    rw [localDensity_eq]
    norm_num [Fin.sum_univ_two, weight, blochCoinSpinor, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
  simp_rw [hlocal]
  rw [← sum_prod_functions]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, productWeight,
    Complex.ofReal_prod, productOuter_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]

theorem baseProductState_weighted_eq {n : ℕ} (vBloch : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vBloch v k ^ 2 = 1) :
    baseProductState vBloch =
      ∑ c : Fin n → Fin 2, ((productWeight n (49 / 50) c : ℝ) : ℂ) • productOuter vBloch c := by
  have hw (label : Fin 2) : weight (49 / 50) label = blochCoinWeight label := by
    fin_cases label <;> norm_num [weight, blochCoinWeight]
  simpa only [productWeight, hw, productOuter] using baseProductState_eq_coin_mixture vBloch hv

theorem positiveMass_bounds (a : ℕ) :
    (0 : ℝ) ≤ positiveMass a ∧ (positiveMass a : ℝ) ≤ 1 ∧
      |(49 / 50 : ℝ) - (positiveMass a : ℝ)| ≤ 1 / (2 ^ a : ℝ) := by
  have h := mass_bounds singletonCDF a
  have hle : positiveMass a ≤ (49 / 50 : ℚ) := by
    simpa only [positiveMass, cumulative_one] using h.2.1
  have hgapQ : |(49 / 50 : ℚ) - positiveMass a| ≤ 1 / (2 : ℚ) ^ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    simpa only [positiveMass, cumulative_one] using h.2.2
  refine ⟨by exact_mod_cast h.1, by exact_mod_cast mass_le_one singletonCDF a, ?_⟩
  have hc : |(((49 / 50 : ℚ) : ℝ)) - (positiveMass a : ℝ)| ≤
      ((1 / (2 : ℚ) ^ a : ℚ) : ℝ) := by exact_mod_cast hgapQ
  push_cast at hc
  norm_num at hc
  simpa only [one_div] using hc

/-- Actual full-tape singleton preparation has only a linear-in-vertices
Hamiltonian error, with no supplied distribution or energy error. This is
the product target before inserting matched pairs or compiling gates. -/
theorem singleton_product_energy_error {n : ℕ} {E : Type*} [Fintype E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (vBloch : Fin n → Fin 3 → ℝ) (hv : ∀ v, ∑ k, vBloch v k ^ 2 = 1) (a : ℕ) :
    |(Matrix.trace (PhysicalGlobalState.globalGraphHamiltonian (fun _ : E => 1) src dst *
        baseProductState vBloch)).re -
      (Matrix.trace (PhysicalGlobalState.globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity (n * a) (productPath vBloch a))).re| ≤
        2 * (n : ℝ) * (1 / (2 ^ a : ℝ)) * Fintype.card E := by
  have hp := positiveMass_bounds a
  let energy := fun c : Fin n → Fin 2 =>
    (Matrix.trace (PhysicalGlobalState.globalGraphHamiltonian (fun _ : E => 1) src dst *
      productOuter vBloch c)).re
  have hb (c : Fin n → Fin 2) : 0 ≤ energy c ∧ energy c ≤ Fintype.card E := by
    have hphys := productOuter_physical vBloch hv c
    have he := graph_density_energy_bounds (fun _ : E => 1) (fun _ => by norm_num)
      src dst hne _ hphys.1 hphys.2
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using he
  rw [baseProductState_weighted_eq vBloch hv, average_product_weighted_eq]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have he := product_expectation_error n (49 / 50) (positiveMass a : ℝ) (Fintype.card E)
    (by norm_num) (by norm_num) hp.1 hp.2.1 energy (fun c => (hb c).1) (fun c => (hb c).2)
  apply he.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp.2.2 (by positivity : 0 ≤ 2 * (n : ℝ)))
    (Nat.cast_nonneg (Fintype.card E))

/-- The actual rational projection program supplies unit Bloch targets on
every main tape, so the singleton consumer needs no external unit certificate.
This remains before matched-pair insertion and finite gate compilation. -/
theorem actual_projection_singleton_energy_error {n : ℕ} {E : Type*} [Fintype E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (main : Reg (3 * n * b)) (a : ℕ) :
    let vb := ActualGaussianProjection.projectedBloch T N K hN b Bhat main
    |(Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * baseProductState vb)).re -
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity (n * a) (productPath vb a))).re| ≤
      2 * (n : ℝ) * (1 / (2 ^ a : ℝ)) * Fintype.card E := by
  exact singleton_product_energy_error src dst hne
    (ActualGaussianProjection.projectedBloch T N K hN b Bhat main)
    (ActualGaussianProjection.projectedBloch_unit T N K hN b Bhat main) a

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSingletonPreparation
