module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationCommutatorExpansion
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialStability

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem norm_mul_contract_right {I : Type} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hY : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ ‖X‖ := by
  exact (norm_mul_le X Y).trans
    ((mul_le_mul_of_nonneg_left hY (norm_nonneg X)).trans_eq (mul_one _))

private theorem norm_mul_contract_left {I : Type} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hX : ‖X‖ ≤ 1) : ‖X*Y‖ ≤ ‖Y‖ := by
  exact (norm_mul_le X Y).trans
    ((mul_le_mul_of_nonneg_right hX (norm_nonneg Y)).trans_eq (one_mul _))

/-- Comparing powers retains the order of every Q/V crossing; there is no
commuting-factor hypothesis and no norm-product commutator replacement. -/
theorem unitary_power_product_error {I : Type} [Fintype I] [DecidableEq I]
    (U V Q : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup I ℂ) (δ : ℝ) (hδ : ‖U-V*Q‖ ≤ δ) (r : ℕ) :
    ‖U^r-V^r*Q^r‖ ≤ (r : ℝ)*δ +
      ∑ j ∈ Finset.range r, ‖Q*V^j-V^j*Q‖ := by
  have hUn (j : ℕ) : ‖U^j‖ ≤ 1 :=
    l2_norm_pow_le_one U (l2_norm_unitary_le_one hU) j
  have hQn (j : ℕ) : ‖Q^j‖ ≤ 1 :=
    l2_norm_pow_le_one Q (l2_norm_unitary_le_one hQ) j
  have hVQ : ‖V*Q‖ ≤ 1 :=
    l2_norm_unitary_le_one ((Matrix.unitaryGroup I ℂ).mul_mem hV hQ)
  have hVn : ‖V‖ ≤ 1 := l2_norm_unitary_le_one hV
  induction r with
  | zero => simp
  | succ r ih =>
    have he : U^(r+1)-V^(r+1)*Q^(r+1) =
        (U-V*Q)*U^r + (V*Q)*(U^r-V^r*Q^r) +
          V*(Q*V^r-V^r*Q)*Q^r := by
      rw [pow_succ',pow_succ',pow_succ']
      noncomm_ring
    rw [he]
    calc
      _ ≤ (‖(U-V*Q)*U^r‖ + ‖(V*Q)*(U^r-V^r*Q^r)‖) +
          ‖V*(Q*V^r-V^r*Q)*Q^r‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (δ + ((r : ℝ)*δ + ∑ j ∈ Finset.range r, ‖Q*V^j-V^j*Q‖)) +
          ‖Q*V^r-V^r*Q‖ := by
        apply add_le_add
        · exact add_le_add
            ((norm_mul_contract_right _ _ (hUn r)).trans hδ)
            ((norm_mul_contract_left _ _ hVQ).trans ih)
        · exact (norm_mul_contract_right _ _ (hQn r)).trans
            (norm_mul_contract_left _ _ hVn)
      _ = _ := by rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]; ring

/-- An exact power identity, also valid at r=0 and on empty matrix spaces. -/
theorem segmented_exp_pow {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (a : ℝ) (r : ℕ) :
    NormedSpace.exp (a • X)^r = NormedSpace.exp (((r : ℝ)*a) • X) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

/-- The true inverse ideal evolution centers the repeated word at its
exponential defect. The remainder is the explicit sum of original crossings. -/
theorem skew_segmented_center_sum {I : Type} [Fintype I] [DecidableEq I]
    (H D U : Matrix I I ℂ) (h a δ : ℝ) (r : ℕ)
    (hH : Hᴴ = -H) (hD : Dᴴ = -D) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hδ : ‖U-NormedSpace.exp (h • H)*NormedSpace.exp (a • D)‖ ≤ δ) :
    ‖NormedSpace.exp ((-((r : ℝ)*h)) • H)*U^r -
        NormedSpace.exp (((r : ℝ)*a) • D)‖ ≤
      (r : ℝ)*δ + ∑ j ∈ Finset.range r,
        ‖NormedSpace.exp (a • D)*NormedSpace.exp (((j : ℝ)*h) • H) -
          NormedSpace.exp (((j : ℝ)*h) • H)*NormedSpace.exp (a • D)‖ := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let V := NormedSpace.exp (h • H)
  let Q := NormedSpace.exp (a • D)
  let M := NormedSpace.exp ((-((r : ℝ)*h)) • H)
  have hMV : M*V^r = 1 := by
    try dsimp only [M,V]
    rw [segmented_exp_pow,neg_smul,
      ← NormedSpace.exp_add_of_commute ((Commute.refl (((r : ℝ)*h) • H)).neg_left),
      neg_add_cancel,NormedSpace.exp_zero]
  have he : M*U^r-Q^r = M*(U^r-V^r*Q^r) := by
    rw [mul_sub,← mul_assoc,hMV,one_mul]
  have hM : ‖M‖ ≤ 1 :=
    l2_norm_unitary_le_one (general_trotter_exp_unitary H (-((r : ℝ)*h)) hH)
  have hb := unitary_power_product_error U V Q hU
    (general_trotter_exp_unitary H h hH) (general_trotter_exp_unitary D a hD) δ hδ r
  have hc : ‖M*U^r-Q^r‖ ≤ (r : ℝ)*δ +
      ∑ j ∈ Finset.range r, ‖Q*V^j-V^j*Q‖ := by
    rw [he]
    exact (norm_mul_contract_left _ _ hM).trans hb
  simpa only [M,V,Q,segmented_exp_pow] using! hc

private theorem segmented_sum_natCast (r : ℕ) :
    (∑ j ∈ Finset.range r, (j : ℝ)) = (r : ℝ)*((r : ℝ)-1)/2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_add,Nat.cast_one]
    ring

/-- The full repeated unitary word has an exponential centre with a
triangular commutator loss. Its dimension dependence enters only through
the actual commutator, and r=0 requires no exception. -/
theorem skew_segmented_center_bound {I : Type} [Fintype I] [DecidableEq I]
    (H D U : Matrix I I ℂ) (h a δ : ℝ) (r : ℕ)
    (hH : Hᴴ = -H) (hD : Dᴴ = -D) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hδ : ‖U-NormedSpace.exp (h • H)*NormedSpace.exp (a • D)‖ ≤ δ) :
    ‖NormedSpace.exp ((-((r : ℝ)*h)) • H)*U^r -
        NormedSpace.exp (((r : ℝ)*a) • D)‖ ≤
      (r : ℝ)*δ + ((r : ℝ)*((r : ℝ)-1)/2)*|h| * |a| * ‖H*D-D*H‖ := by
  apply (skew_segmented_center_sum H D U h a δ r hH hD hU hδ).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.range r, (j : ℝ)*|h| * |a| * ‖H*D-D*H‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (skew_exp_commutator_bound D H a ((j : ℝ)*h) hD hH).trans_eq (by
        rw [abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j)]
        ring)
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,segmented_sum_natCast]

#print axioms unitary_power_product_error
#print axioms segmented_exp_pow
#print axioms skew_segmented_center_sum
#print axioms skew_segmented_center_bound

end TrotterNonquadraticResearch
