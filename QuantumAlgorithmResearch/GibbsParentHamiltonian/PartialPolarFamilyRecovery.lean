module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PartialPolarRecovery
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ImaginaryTimeMultipliers
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.KmsFamilyHilbert

@[expose] public section

/-!
# Complete adjoint-closed partial polar recovery

The partial factors may have nontrivial kernels. Recovery uses a uniform
positive lower bound only on their nonzero singular values. The coefficient
does not depend on the matrix dimension or the number of proposals.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem partialPolar_flat_diagonal (lam : Fin D → ℝ) (β : ℝ) (f : Fin D → ℂ) :
    flat (gibbsDiag lam β) (Matrix.diagonal f) = Matrix.diagonal f := by
  rw [flat_gibbsDiag_eq_exponential_conj, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have he : Real.exp ((β / 4) * lam i) * Real.exp ((-β / 4) * lam i) = 1 := by
    rw [← Real.exp_add]
    rw [show (β / 4) * lam i + (-β / 4) * lam i = 0 by ring, Real.exp_zero]
  calc
    _ = ((Real.exp ((β / 4) * lam i) *
        Real.exp ((-β / 4) * lam i) : ℝ) : ℂ) * f i := by push_cast; ring
    _ = _ := by rw [he]; simp

/-- The polar inverse commutes with the actual Gibbs weight and has norm
at most 1/m, including its zero sectors. -/
theorem partialPolar_flat_inverse_norm (lam d : Fin D → ℝ) (β m : ℝ)
    (hm : 0 < m) (hd : ∀ i, d i = 0 ∨ m ≤ d i) :
    ‖flat (gibbsDiag lam β)
      (Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)))‖ ≤ m⁻¹ := by
  rw [partialPolar_flat_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm.le)).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases hd i with hi | hi
  · simp [hi, hm.le]
  · rw [abs_of_nonneg (inv_nonneg.mpr (hm.le.trans hi))]
    exact inv_anti₀ hm hi

private theorem partialPolar_scalar_recovery_budget
    {r s t u v x y K M L : ℝ}
    (hr : r ≤ s * (K * (t*x+u*y)) + v*x)
    (hs0 : 0≤s) (hK : 0≤K) (hM : 0≤M) (hx : 0≤x) (hy : 0≤y)
    (hs : s≤M) (ht : t≤M) (hu : u≤M) (hv : v≤L) :
    r ≤ (L+M^2*K)*x+(M^2*K)*y := by
  have hxy : t*x+u*y ≤ M*x+M*y :=
    add_le_add (mul_le_mul_of_nonneg_right ht hx) (mul_le_mul_of_nonneg_right hu hy)
  have hc : s*(K*(t*x+u*y)) ≤ M*(K*(M*x+M*y)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hK) hs0).trans
      (mul_le_mul_of_nonneg_right hs
        (mul_nonneg hK (add_nonneg (mul_nonneg hM hx) (mul_nonneg hM hy))))
  calc
    r ≤ _ := hr
    _ ≤ M*(K*(M*x+M*y))+L*x :=
      add_le_add hc (mul_le_mul_of_nonneg_right hv hx)
    _ = _ := by ring

/-- One partial factor recovered with explicit modular multiplier budget M.
This is a consequence of the singular-value gap and the product rules;
it assumes no target-commutator bound. -/
theorem partialPolar_gibbs_recovery_bounded (lam d : Fin D → ℝ) (β m M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hd : ∀ i, d i = 0 ∨ m ≤ d i)
    (U Q V Y : Operator D) (hU : Uᴴ * U = 1)
    (hQ : Q = U * Matrix.diagonal (fun i => (d i : ℂ)))
    (hV : V = U * Matrix.diagonal (fun i => if d i = 0 then (0 : ℂ) else 1))
    (hsharp : ‖sharp (gibbsDiag lam β) Q‖ ≤ M)
    (hstar : ‖sharp (gibbsDiag lam β) Qᴴ‖ ≤ M)
    (hflat : ‖flat (gibbsDiag lam β) Q‖ ≤ M) :
    kmsNorm (gibbsDiag lam β) (V * Y - Y * V) ≤
      (m⁻¹ + M ^ 2 * m⁻¹ ^ 3) * kmsNorm (gibbsDiag lam β) (Q * Y - Y * Q) +
        (M ^ 2 * m⁻¹ ^ 3) * kmsNorm (gibbsDiag lam β) (Qᴴ * Y - Y * Qᴴ) := by
  let T := Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))
  have hi := partialPolar_gibbs_recovery lam d β m hm hd U Q T V Y hU hQ rfl hV
  have ht : ‖flat (gibbsDiag lam β) T‖ ≤ m⁻¹ :=
    partialPolar_flat_inverse_norm lam d β m hm hd
  have hq : 0 ≤ kmsNorm (gibbsDiag lam β) (Q * Y - Y * Q) := Real.sqrt_nonneg _
  have hq' : 0 ≤ kmsNorm (gibbsDiag lam β) (Qᴴ * Y - Y * Qᴴ) := Real.sqrt_nonneg _
  exact partialPolar_scalar_recovery_budget hi (norm_nonneg _)
    (by positivity : 0 ≤ m⁻¹ ^ 3) hM hq hq' hsharp hstar hflat ht


/-- The adjoint permutation is charged once. The exact coefficient is
(a+b)², with no loss from the number of rows or an extra factor two. -/
theorem partialPolar_adjoint_sum_bound {P : Type*} [Fintype P] (e : P ≃ P)
    (v q : P → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv0 : ∀ p, 0 ≤ v p)
    (hv : ∀ p, v p ≤ a * q p + b * q (e p)) :
    (∑ p, v p ^ 2) ≤ (a + b) ^ 2 * ∑ p, q p ^ 2 := by
  have hrow (p : P) : v p ^ 2 ≤ (a+b) * (a * q p ^ 2 + b * q (e p) ^ 2) := by
    have hsq := pow_le_pow_left₀ (hv0 p) (hv p) 2
    have hnonneg := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (q p - q (e p)))
    nlinarith only [hsq, hnonneg]
  have he : (∑ p, q (e p) ^ 2) = ∑ p, q p ^ 2 := e.sum_comp (fun p => q p ^ 2)
  calc
    _ ≤ ∑ p, (a+b) * (a * q p ^ 2 + b * q (e p) ^ 2) :=
      Finset.sum_le_sum fun p _ => hrow p
    _ = (a+b) ^ 2 * ∑ p, q p ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, he]
      ring

/-- Collective quantitative recovery in the same Gibbs norm, for every
complex Y and every finite adjoint-closed family of supported phases. -/
theorem partialPolar_gibbs_family_recovery {P : Type*} [Fintype P]
    (lam : Fin D → ℝ) (d : P → Fin D → ℝ) (β m M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hd : ∀ p i, d p i = 0 ∨ m ≤ d p i)
    (U Q V : P → Operator D) (e : P ≃ P)
    (hU : ∀ p, (U p)ᴴ * U p = 1)
    (hQ : ∀ p, Q p = U p * Matrix.diagonal (fun i => (d p i : ℂ)))
    (hV : ∀ p, V p = U p * Matrix.diagonal (fun i => if d p i = 0 then (0 : ℂ) else 1))
    (hadj : ∀ p, (Q p)ᴴ = Q (e p))
    (hsharp : ∀ p, ‖sharp (gibbsDiag lam β) (Q p)‖ ≤ M)
    (hflat : ∀ p, ‖flat (gibbsDiag lam β) (Q p)‖ ≤ M)
    (Y : Operator D) :
    ‖kmsCommutatorVector (gibbsDiag lam β) V Y‖ ≤
      (m⁻¹ + 2 * M ^ 2 * m⁻¹ ^ 3) *
        ‖kmsCommutatorVector (gibbsDiag lam β) Q Y‖ := by
  let a := m⁻¹ + M ^ 2 * m⁻¹ ^ 3
  let c := M ^ 2 * m⁻¹ ^ 3
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hs := partialPolar_adjoint_sum_bound e
    (fun p => kmsNorm (gibbsDiag lam β) (V p * Y - Y * V p))
    (fun p => kmsNorm (gibbsDiag lam β) (Q p * Y - Y * Q p)) a c ha hc
    (fun _ => Real.sqrt_nonneg _) (fun p => by
      have hstar : ‖sharp (gibbsDiag lam β) (Q p)ᴴ‖ ≤ M := by
        rw [hadj p]
        exact hsharp (e p)
      have hr := partialPolar_gibbs_recovery_bounded lam (d p) β m M hm hM (hd p)
        (U p) (Q p) (V p) Y (hU p) (hQ p) (hV p) (hsharp p) hstar (hflat p)
      simpa only [hadj p] using hr)
  rw [← kmsCommutatorVector_norm_sq, ← kmsCommutatorVector_norm_sq] at hs
  have hsum : a+c = m⁻¹ + 2 * M ^ 2 * m⁻¹ ^ 3 := by dsimp only [a,c]; ring
  rw [hsum] at hs
  have h0 : 0 ≤ m⁻¹ + 2 * M ^ 2 * m⁻¹ ^ 3 := by positivity
  have hr0 := mul_nonneg h0 (norm_nonneg (kmsCommutatorVector (gibbsDiag lam β) Q Y))
  nlinarith only [hs, hr0, norm_nonneg (kmsCommutatorVector (gibbsDiag lam β) V Y)]

#print axioms partialPolar_gibbs_family_recovery

end QuantumAlgorithmResearch.GibbsParentHamiltonian
