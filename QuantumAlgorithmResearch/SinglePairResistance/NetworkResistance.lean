module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QuantumAlgorithmResearch.SinglePairResistance.GroundedPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Kirchhoff solving and the spectral Moore–Penrose resistance of a connected network.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical Matrix
open Matrix Unitary

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Network

variable {V : Type*} [Fintype V]

/-- The weighted degree of a vertex. -/
def degree (W : V → V → ℝ) (u : V) : ℝ := ∑ v, W u v

/-- The Laplacian obtained from the recovered conductance matrix. -/
def matrix (W : V → V → ℝ) : Matrix V V ℝ :=
  fun u v => (if u = v then degree W u else 0) - W u v

/-- Multiplication by the Laplacian is the sum of outgoing Ohmic currents. -/
theorem matrix_mulVec (W : V → V → ℝ) (f : V → ℝ) (u : V) :
    (matrix W *ᵥ f) u = ∑ v, W u v * (f u - f v) := by
  simp only [mulVec, dotProduct, matrix, sub_mul, Finset.sum_sub_distrib, mul_sub]
  conv_rhs => rw [← Finset.sum_mul]
  simp [degree]

/-- The Laplacian of a symmetric conductance table is real Hermitian. -/
theorem matrix_hermitian (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u) :
    (matrix W).IsHermitian := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [matrix]
  · simp [matrix, h, Ne.symm h, hs v u]

/-- Currents cancel in pairs when summed over all vertices. -/
theorem matrix_sum (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u) (f : V → ℝ) :
    ∑ u, (matrix W *ᵥ f) u = 0 := by
  simp only [matrix_mulVec, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun u v => W u v * f v)]
  simp only [hs]
  rw [sub_self]

/-- The quadratic form is half the sum of the two orientations of each edge energy. -/
theorem matrix_energy (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u) (f : V → ℝ) :
    (∑ u, f u * (matrix W *ᵥ f) u) =
      (∑ u, ∑ v, W u v * (f u - f v) ^ 2) / 2 := by
  let pair := fun u v => f u * (W u v * (f u - f v))
  have he : (∑ u, f u * (matrix W *ᵥ f) u) = ∑ u, ∑ v, pair u v := by
    simp [matrix_mulVec, Finset.mul_sum, pair]
  have h (u v : V) : pair u v + pair v u = W u v * (f u - f v) ^ 2 := by
    dsimp [pair]
    rw [hs v u]
    ring
  rw [he]
  simp only [← h, Finset.sum_add_distrib, Finset.sum_comm (f := fun u v => pair v u)]
  ring

/-- Harmonic potentials on a connected nonnegative network are constant. -/
theorem constant_of_harmonic (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u)
    (hn : ∀ u v, 0 ≤ W u v) (hc : ∀ u v, Relation.ReflTransGen (fun a b => 0 < W a b) u v)
    (f : V → ℝ) (hf : matrix W *ᵥ f = 0) (u v : V) : f u = f v := by
  let E := fun a b => W a b * (f a - f b) ^ 2
  have nonneg (a b : V) : 0 ≤ E a b := mul_nonneg (hn a b) (sq_nonneg _)
  have hz := matrix_energy W hs f
  rw [hf] at hz
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hz
  have along (a b : V) (e : 0 < W a b) : f a = f b := by
    have hi : E a b ≤ ∑ j, E a j :=
      Finset.single_le_sum (fun j _ => nonneg a j) (Finset.mem_univ b)
    have hj : (∑ j, E a j) ≤ ∑ i, ∑ j, E i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => nonneg i j) (Finset.mem_univ a)
    have hz' : (∑ a, ∑ b, E a b) = 0 := by change 0 = _ / 2 at hz; linarith
    have he : E a b = 0 := le_antisymm (hi.trans (hj.trans_eq hz')) (nonneg a b)
    have hd := (mul_eq_zero.mp he).resolve_left e.ne'
    exact sub_eq_zero.mp (by nlinarith)
  induction hc u v with
  | refl => rfl
  | tail _ e ih => exact ih.trans (along _ _ e)

/-- Adding the all-ones matrix gives an invertible system on a connected network. -/
theorem shifted_det_unit [Nonempty V] (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u)
    (hn : ∀ u v, 0 ≤ W u v) (hc : ∀ u v, Relation.ReflTransGen (fun a b => 0 < W a b) u v) :
    IsUnit (matrix W + (of fun _ _ => (1 : ℝ))).det := by
  let A := matrix W + (of fun _ _ => (1 : ℝ))
  apply (isUnit_iff_isUnit_det A).mp
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective A.mulVecLin
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro f hf
  have h : A *ᵥ f = 0 := LinearMap.mem_ker.mp hf
  have eq (u : V) : (matrix W *ᵥ f) u + (∑ v, f v) = 0 := by
    have hu := congrFun h u
    dsimp only [A] at hu
    rw [add_mulVec] at hu
    simpa [mulVec, dotProduct] using hu
  have hsum := congrArg (fun (g : V → ℝ) => ∑ u, g u) (funext eq)
  simp only [Finset.sum_add_distrib, matrix_sum W hs, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero] at hsum
  have card : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have zero := (mul_eq_zero.mp hsum).resolve_left card
  have harm : matrix W *ᵥ f = 0 := funext fun u => by simpa [zero] using eq u
  let z : V := Classical.choice inferInstance
  have const' : ∀ u, f u = f z := fun u => constant_of_harmonic W hs hn hc f harm u z
  simp only [const', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at zero
  exact (Submodule.mem_bot ℝ).2 (funext fun u => (const' u).trans
    ((mul_eq_zero.mp zero).resolve_left card))

/-- Solve the recovered linear system and subtract the sink potential to set ground. -/
def solve (W : V → V → ℝ) (s t : V) : V → ℝ :=
  let f := (matrix W + (of fun _ _ => (1 : ℝ)))⁻¹ *ᵥ Direct.demand s t
  fun u => f u - f t

/-- The shifted solve yields the full unit-demand Kirchhoff solution, grounded at the sink. -/
theorem solve_spec (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u)
    (hn : ∀ u v, 0 ≤ W u v) (hc : ∀ u v, Relation.ReflTransGen (fun a b => 0 < W a b) u v)
    (s t : V) : solve W s t t = 0 ∧ matrix W *ᵥ solve W s t = Direct.demand s t := by
  let _ : Nonempty V := ⟨s⟩
  let A := matrix W + (of fun _ _ => (1 : ℝ))
  let f := A⁻¹ *ᵥ Direct.demand s t
  have h : A *ᵥ f = Direct.demand s t := by
    change A *ᵥ (A⁻¹ *ᵥ Direct.demand s t) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ (shifted_det_unit W hs hn hc), one_mulVec]
  have eq (u : V) : (matrix W *ᵥ f) u + (∑ v, f v) = Direct.demand s t u := by
    have hu := congrFun h u
    dsimp only [A] at hu
    rw [add_mulVec] at hu
    simpa [mulVec, dotProduct] using hu
  have hsum := congrArg (fun (g : V → ℝ) => ∑ u, g u) (funext eq)
  simp only [Finset.sum_add_distrib, matrix_sum W hs, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Direct.demand_sum_zero] at hsum
  have card : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have zero := (mul_eq_zero.mp hsum).resolve_left card
  refine ⟨sub_self _, funext fun u => ?_⟩
  have hu := eq u
  rw [zero, add_zero] at hu
  rw [← hu, matrix_mulVec, matrix_mulVec]
  refine Finset.sum_congr rfl fun v _ => ?_
  change W u v * (f u - f t - (f v - f t)) = _
  ring

/-- The spectral Moore–Penrose inverse reciprocates each nonzero eigenvalue of the real
symmetric Laplacian and maps its kernel to zero. -/
def laplacianPlus (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u) : Matrix V V ℝ :=
  let h := matrix_hermitian W hs
  conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal fun i => (h.eigenvalues i)⁻¹)

/-- The spectral inverse obeys the first Penrose identity. -/
theorem laplacian_mul_plus_mul (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u) :
    matrix W * laplacianPlus W hs * matrix W = matrix W := by
  let h := matrix_hermitian W hs
  let U := conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have spec : matrix W = U (diagonal h.eigenvalues) := h.spectral_theorem
  have scalar (r : ℝ) : r * r⁻¹ * r = r := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [mul_inv_cancel₀ hr, one_mul]
  calc
    _ = U (diagonal h.eigenvalues * diagonal (fun i => (h.eigenvalues i)⁻¹) *
        diagonal h.eigenvalues) := by
      simp only [map_mul]
      rw [← spec]
      rfl
    _ = U (diagonal h.eigenvalues) := by simp [diagonal_mul_diagonal, scalar]
    _ = _ := spec.symm

/-- The quadratic form bᵀ L⁺ b for unit demand b, as stated in the problem. -/
def resistance (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u) (s t : V) : ℝ :=
  Direct.demand s t ⬝ᵥ (laplacianPlus W hs *ᵥ Direct.demand s t)

/-- Any unit-demand solution has the same voltage drop as the Moore–Penrose quadratic form.
In particular this identifies the grounded solution with the stated target. -/
theorem voltage_eq_resistance (W : V → V → ℝ) (hs : ∀ u v, W u v = W v u)
    (hn : ∀ u v, 0 ≤ W u v) (hc : ∀ u v, Relation.ReflTransGen (fun a b => 0 < W a b) u v)
    (s t : V) (f : V → ℝ) (hf : matrix W *ᵥ f = Direct.demand s t) :
    f s - f t = resistance W hs s t := by
  let g := laplacianPlus W hs *ᵥ Direct.demand s t
  have hg : matrix W *ᵥ g = Direct.demand s t := by
    change matrix W *ᵥ (laplacianPlus W hs *ᵥ Direct.demand s t) = _
    rw [← hf, mulVec_mulVec, mulVec_mulVec, laplacian_mul_plus_mul]
  have hz : matrix W *ᵥ (f - g) = 0 := by rw [mulVec_sub, hf, hg, sub_self]
  have h := constant_of_harmonic W hs hn hc (f - g) hz s t
  change f s - g s = f t - g t at h
  change f s - f t = ∑ u, Direct.demand s t u * g u
  simp_rw [mul_comm (Direct.demand s t _), Direct.sum_demand]
  linarith

end QuantumAlgorithmResearch.SinglePairResistance.Network
