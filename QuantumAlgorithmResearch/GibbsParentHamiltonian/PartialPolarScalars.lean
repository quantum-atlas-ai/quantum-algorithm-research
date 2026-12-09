module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedCommutatorLipschitz
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers

@[expose] public section

/-! Recover a gapped partial polar factor, including a kernel, from its
actual diagonal singular values in the original Gibbs-weighted Hilbert
Schmidt norm. This is not an operator-Lipschitz assertion. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

private theorem partialPolar_inverse_of_zero {m b : ℝ} (hm : 0<m) (hb : m≤b) :
    |(0:ℝ)⁻¹-b⁻¹| ≤ m⁻¹^3 * |0^2-b^2| := by
  have hp := hm.trans_le hb
  rw [_root_.inv_zero,zero_sub,abs_neg,abs_of_pos (inv_pos.mpr hp),zero_pow (by decide : 2≠0),zero_sub,
    abs_neg,abs_of_nonneg (sq_nonneg _)]
  rw [inv_pow,←div_eq_inv_mul]
  apply (le_div_iff₀ (pow_pos hm 3)).2
  apply (le_of_mul_le_mul_right ?_ hp)
  calc
    b⁻¹*m^3*b=m^3 := by field_simp
    _ ≤ b^2*b := by simpa [pow_succ] using pow_le_pow_left₀ hm.le hb 3

theorem partialPolar_inverse_dividedDifference {m a b : ℝ} (hm : 0<m)
    (ha : a=0 ∨ m≤a) (hb : b=0 ∨ m≤b) :
    |a⁻¹-b⁻¹| ≤ m⁻¹^3 * |a^2-b^2| := by
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  · simp
  · exact partialPolar_inverse_of_zero hm hb
  · rw [abs_sub_comm,abs_sub_comm (a^2)]
    exact partialPolar_inverse_of_zero hm ha
  have hpa := hm.trans_le ha
  have hpb := hm.trans_le hb
  have hi : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp
  have hs : a^2-b^2=(a-b)*(a+b) := by ring
  rw [hi,hs,abs_div,abs_of_pos (mul_pos hpa hpb),abs_mul,abs_of_pos (add_pos hpa hpb),
    abs_sub_comm b a,div_eq_mul_inv]
  have hden : m^3 ≤ (a*b)*(a+b) := by
    calc
      _ = (m*m)*m := by ring
      _ ≤ (a*b)*(a+b) := by gcongr; linarith
  have hbnd : (a*b)⁻¹ ≤ m⁻¹^3*(a+b) := by
    rw [inv_pow,←div_eq_inv_mul,le_div_iff₀ (pow_pos hm 3)]
    exact le_of_mul_le_mul_right (by
      calc
        (a*b)⁻¹*m^3*(a*b) = m^3 := by field_simp
        _ ≤ (a+b)*(a*b) := by simpa [mul_comm] using hden) (mul_pos hpa hpb)
  calc
    _ ≤ |a-b| * (m⁻¹^3*(a+b)) := mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
    _ = _ := by ring

/-- Q=U diag(d) with U unitary. Recover its exact supported phase, while
the zero singular sectors remain zero (no invertibility hypothesis on Q). -/
theorem partialPolar_support_identity (U : Operator D) (d : Fin D→ℝ) :
    (U*Matrix.diagonal (fun i => (d i:ℂ))) * Matrix.diagonal (fun i => (((d i)⁻¹:ℝ):ℂ)) =
      U*Matrix.diagonal (fun i => if d i=0 then (0:ℂ) else 1) := by
  rw [Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases h:d i=0 <;> simp [h]

/-- Weighted Hilbert-Schmidt commutator control for the diagonal polar
inverse. The thermal spectrum lam and the singular spectrum d are independent. -/
theorem partialPolar_gibbs_inverse_commutator (lam d : Fin D→ℝ) (β m : ℝ)
    (hm : 0<m) (hd : ∀ i, d i=0 ∨ m≤d i) (Y : Operator D) :
    kmsNorm (gibbsDiag lam β)
      (Matrix.diagonal (fun i => (((d i)⁻¹:ℝ):ℂ))*Y-Y*Matrix.diagonal (fun i => (((d i)⁻¹:ℝ):ℂ))) ≤
    m⁻¹^3 * kmsNorm (gibbsDiag lam β)
      (Matrix.diagonal (fun i => ((d i^2:ℝ):ℂ))*Y-Y*Matrix.diagonal (fun i => ((d i^2:ℝ):ℂ))) := by
  let f : ℝ→ℂ := fun t => ((Real.sqrt t)⁻¹:ℝ)
  have hn (i : Fin D) : 0≤d i := (hd i).elim (fun h => h.ge) (hm.le.trans ·)
  have h := gibbsDiag_kmsNorm_scalar_lipschitz_commutator lam (fun i => d i^2) β f (m⁻¹^3)
    (by positivity) (fun i j => by
      simpa only [f,Real.sqrt_sq (hn _),←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        using partialPolar_inverse_dividedDifference hm (hd i) (hd j)) Y
  simpa only [f,Real.sqrt_sq (hn _)] using h


#print axioms partialPolar_gibbs_inverse_commutator
end QuantumAlgorithmResearch.GibbsParentHamiltonian
