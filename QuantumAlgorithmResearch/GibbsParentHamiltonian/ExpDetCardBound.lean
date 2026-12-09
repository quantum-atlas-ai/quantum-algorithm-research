module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExpPolyZeroCount
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! A homogeneous m-row minor needs at most multichoose(r,m) distinct
exponential monomials, even when coefficient matrices are complex. -/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators
open Finset

/-- The finite list of exponents in a homogeneous determinant is indexed by
multisets, not ordered choices or permutations. -/
theorem homogeneous_exp_det_coefficients {n J : Type*} [Fintype n] [DecidableEq n]
    [Fintype J] [DecidableEq J] (A : J → Matrix n n ℂ) (b : J → ℝ) :
    ∃ (c : Sym J (Fintype.card n) → ℂ) (freq : Sym J (Fintype.card n) → ℝ), ∀ t : ℝ,
      (∑ j, (Real.exp (b j*t) : ℂ) • A j).det =
        ∑ s, c s * (Real.exp (freq s*t) : ℂ) := by
  classical
  let pack (k : n → J) : Sym J (Fintype.card n) := ⟨Finset.univ.val.map k, by simp⟩
  let freq := fun s : Sym J (Fintype.card n) => (s.val.map b).sum
  have hp (k : n → J) : freq (pack k) = ∑ i, b (k i) := by
    simp [freq, pack, Multiset.map_map, Finset.sum_map_val]
  let C := fun k : n → J => ∑ σ : Equiv.Perm n, (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, A (k i) (σ i) i)
  let d := fun s : Sym J (Fintype.card n) => ∑ k : {k : n → J // pack k = s}, C k.val
  refine ⟨d, freq, ?_⟩
  intro t
  have hprod (k : n → J) : (∏ i, (Real.exp (b (k i)*t) : ℂ)) =
      (Real.exp (freq (pack k)*t) : ℂ) := by
    rw [hp, Finset.sum_mul, Real.exp_sum, Complex.ofReal_prod]
  calc
    _ = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ k : n → J, (∏ i, A (k i) (σ i) i) * (Real.exp (freq (pack k)*t) : ℂ) := by
        rw [Matrix.det_apply']
        apply Finset.sum_congr rfl
        intro σ _
        congr 1
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.prod_mul_distrib, hprod, mul_comm]
    _ = ∑ k : n → J, C k * (Real.exp (freq (pack k)*t) : ℂ) := by
        simp only [Finset.mul_sum, C, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by
        rw [← Fintype.sum_fiberwise pack (fun k => C k * (Real.exp (freq (pack k)*t):ℂ))]
        apply Finset.sum_congr rfl
        intro s _
        simp only [d, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [k.property]

/-- Any finite selection of singular parameters of a normalized homogeneous
matrix pencil of real exponentials has fewer than choose(r+m-1,m) elements. -/
theorem homogeneous_exp_det_zero_card_lt {n J : Type*} [Fintype n] [DecidableEq n]
    [Fintype J] [DecidableEq J] (A : J → Matrix n n ℂ) (b : J → ℝ)
    (h : (∑ j, A j).det = 1) (u : Finset ℝ)
    (hu : ∀ t ∈ u, (∑ j, (Real.exp (b j*t) : ℂ) • A j).det = 0) :
    u.card < Nat.choose (Fintype.card J + Fintype.card n - 1) (Fintype.card n) := by
  classical
  obtain ⟨c,freq,hm⟩ := homogeneous_exp_det_coefficients A b
  have htest := card_zeros_complex_exp_sum_lt Finset.univ c freq
    (by rw [← hm]; simpa using h) u (fun t ht => (hm t).symm.trans (hu t ht))
  simpa only [Finset.card_univ, Sym.card_sym_eq_choose] using htest


/-- Quantitative finite-rank certificate for a rectangular homogeneous
observation with an injective zero-temperature-parameter anchor. -/
theorem homogeneous_exp_observation_bad_card_lt {E F J : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [Fintype J] [DecidableEq J]
    (A : J → E →ₗ[ℂ] F) (b : J → ℝ) (h : Function.Injective (∑ j, A j : E →ₗ[ℂ] F))
    (u : Finset ℝ) (hu : ∀ t ∈ u, ¬ Function.Injective
      (∑ j, (Real.exp (b j*t) : ℂ) • A j : E →ₗ[ℂ] F)) :
    u.card < Nat.choose (Fintype.card J + Module.finrank ℂ E - 1) (Module.finrank ℂ E) := by
  classical
  obtain ⟨L,hL⟩ := (∑ j, A j : E →ₗ[ℂ] F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let e := Module.finBasis ℂ E
  let B := fun j => LinearMap.toMatrix e e (L.comp (A j))
  have he (d : J → ℂ) : (∑ j, d j • B j) =
      LinearMap.toMatrix e e (L.comp (∑ j, d j • A j)) := by
    ext i k
    let l := (e.coord i).comp L
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B, LinearMap.toMatrix_apply]
    change ∑ j, d j * l (A j (e k)) = l ((∑ j, d j • A j : E →ₗ[ℂ] F) (e k))
    simp [LinearMap.sum_apply]
  have hdet : (∑ j, B j).det = 1 := by
    have hz := he fun _ => 1
    simp only [one_smul, hL] at hz
    simp [hz]
  have hcard := homogeneous_exp_det_zero_card_lt B b hdet u (fun t ht => by
    rw [he, LinearMap.det_toMatrix, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hi
    apply hu t ht
    intro x y hxy
    exact (LinearMap.ker_eq_bot.mp hi) (congrArg L hxy))
  simpa only [Fintype.card_fin] using hcard


/-- Duplicate source labels are grouped before the counting step. -/
theorem homogeneous_exp_observation_grouped_bad_card_lt {E F I Z : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [Fintype I] [DecidableEq Z]
    (A : I → E →ₗ[ℂ] F) (tag : I → Z) (b : Z → ℝ)
    (h : Function.Injective (∑ j, A j : E →ₗ[ℂ] F))
    (u : Finset ℝ) (hu : ∀ t ∈ u, ¬ Function.Injective
      (∑ j, (Real.exp (b (tag j)*t) : ℂ) • A j : E →ₗ[ℂ] F)) :
    u.card < Nat.choose ((Finset.univ.image tag).card + Module.finrank ℂ E - 1)
      (Module.finrank ℂ E) := by
  classical
  let s := Finset.univ.image tag
  let f (i : I) : s := ⟨tag i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let G := fun q : s => ∑ i : {i : I // f i = q}, A i.val
  have regroup (d : Z → ℂ) : (∑ q : s, d q.val • G q) = ∑ i, d (tag i) • A i := by
    rw [← Fintype.sum_fiberwise f (fun i => d (tag i) • A i)]
    apply Finset.sum_congr rfl
    intro q _
    rw [show d q.val • G q = ∑ i : {i : I // f i = q}, d q.val • A i.val
      from Finset.smul_sum ..]
    apply Finset.sum_congr rfl
    intro i _
    change d q.val • A i.val = d (f i.val).val • A i.val
    rw [i.property]
  have hG : Function.Injective (∑ q, G q : E →ₗ[ℂ] F) := by
    have hz := regroup fun _ => 1
    simp only [one_smul] at hz
    rwa [hz]
  have hC := homogeneous_exp_observation_bad_card_lt G (fun q => b q.val) hG u (fun t ht => by
    rw [regroup (fun z => (Real.exp (b z*t) : ℂ))]
    exact hu t ht)
  simpa only [Fintype.card_coe] using hC

#print axioms homogeneous_exp_observation_bad_card_lt

end QuantumAlgorithmResearch.GibbsParentHamiltonian
