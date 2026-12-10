module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGreen
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-!

# An exact rational reference implementation for grounded solves
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Matrix Finset
open scoped BigOperators

@[expose] public section

variable {n m w : ℕ}

/-- The incidence row in the given orientation, including zero rows for loops. -/
def wordIncidence (e : ConductanceEdge (Fin n) w) (i : Fin n) : ℤ :=
  (if i = e.source then 1 else 0) - (if i = e.target then 1 else 0)

/-- Pin the ground by adding its unit coordinate square to the full
Laplacian. This keeps finite vertex addresses intact in the executable solve. -/
def pinnedWordMatrix (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (∑ e, ((edges e).word.toNat : ℤ) * wordIncidence (edges e) i * wordIncidence (edges e) j) +
    if i = g ∧ j = g then 1 else 0

def wordDipole (g v : Fin n) (i : Fin n) : ℤ :=
  (if i = v then 1 else 0) - (if i = g then 1 else 0)

/-- A dense reference solve by integer determinants and one rational
division per output coordinate. The near-linear solver has a different
resource requirement. -/
def rationalGreen (edges : Fin m → ConductanceEdge (Fin n) w) (g v : Fin n) (i : Fin n) : ℚ :=
  let A := pinnedWordMatrix edges g
  ((A.cramer (wordDipole g v) i : ℤ) : ℚ) / (A.det : ℚ)

private theorem incidence_pair (e : ConductanceEdge (Fin n) w) (x : Fin n → ℝ) :
    (∑ i, (wordIncidence e i : ℝ) * x i) = x e.source - x e.target := by
  simp only [wordIncidence, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, sum_sub_distrib,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

private theorem pinnedWord_mulVec (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (x : Fin n → ℝ) (i : Fin n) :
    (((Int.castRingHom ℝ).mapMatrix (pinnedWordMatrix edges g)) *ᵥ x) i =
      (∑ e, (edges e).weight * (wordIncidence (edges e) i : ℝ) *
        (x (edges e).source - x (edges e).target)) + if i = g then x g else 0 := by
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  change (∑ j, ((pinnedWordMatrix edges g i j : ℤ) : ℝ) * x j) = _
  simp only [pinnedWordMatrix, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    change (∑ j, (edges e).weight * (wordIncidence (edges e) i : ℝ) *
      (wordIncidence (edges e) j : ℝ) * x j) = _
    simp_rw [mul_assoc ((edges e).weight * (wordIncidence (edges e) i : ℝ)), ← mul_sum, incidence_pair]
  · by_cases hg : i = g
    · simp [hg, ite_mul, sum_ite_eq']
    · simp [hg]

/-- The concrete integer matrix has the stated real bilinear form. -/
theorem pinnedWord_bilinear (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (x y : Fin n → ℝ) :
    ((((Int.castRingHom ℝ).mapMatrix (pinnedWordMatrix edges g)) *ᵥ x) ⬝ᵥ y) =
      edgeBilinear edges x y + x g * y g := by
  simp only [dotProduct, pinnedWord_mulVec, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]
  congr 1
  rw [edgeBilinear]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h (i : Fin n) : (edges e).weight * (wordIncidence (edges e) i : ℝ) *
      (x (edges e).source - x (edges e).target) * y i =
      ((edges e).weight * (x (edges e).source - x (edges e).target)) *
        ((wordIncidence (edges e) i : ℝ) * y i) := by ring
  simp_rw [h, ← mul_sum, incidence_pair]

theorem pinnedWord_det_ne_zero (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) :
    (pinnedWordMatrix edges g).det ≠ 0 := by
  let A := (Int.castRingHom ℝ).mapMatrix (pinnedWordMatrix edges g)
  have hDet : A.det ≠ 0 := by
    intro hZero
    obtain ⟨x, hx, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hZero
    have h := pinnedWord_bilinear edges g x x
    change (A *ᵥ x) ⬝ᵥ x = _ at h
    rw [hm, zero_dotProduct] at h
    have hE : edgeBilinear edges x x = edgeEnergy edges x := by
      unfold edgeBilinear edgeEnergy
      exact sum_congr rfl fun e _ => by ring
    rw [hE, ← pow_two] at h
    have hEnergy := edgeEnergy_nonneg edges x
    have hg : x g = 0 := by nlinarith only [h, hEnergy, sq_nonneg (x g)]
    have hEdge : edgeEnergy edges x = 0 := by nlinarith only [h, sq_nonneg (x g), hg]
    have hCoercive := grounded_energy_coercive edges g L routes x hg
    rw [hEdge, mul_zero] at hCoercive
    apply hx
    funext v
    have hTerm := single_le_sum (f := fun u => x u ^ 2) (fun u _ => sq_nonneg (x u)) (mem_univ v)
    have hSq := hTerm.trans hCoercive
    exact eq_zero_of_pow_eq_zero (le_antisymm hSq (sq_nonneg (x v)))
  intro hz
  apply hDet
  unfold A
  rw [← RingHom.map_det, hz, map_zero]

/-- The literal rational output solves all grounded test equations on every
connected word graph. The only promise here is reachability in the input. -/
theorem rationalGreen_correct (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) :
    (∀ v, (rationalGreen edges g v g : ℝ) = 0) ∧
    ∀ v (f : Fin n → ℝ), f g = 0 →
      edgeBilinear edges (fun i => (rationalGreen edges g v i : ℝ)) f = f v := by
  let A := pinnedWordMatrix edges g
  let a := (Int.castRingHom ℝ).mapMatrix A
  have hD : (A.det : ℝ) ≠ 0 := by exact_mod_cast pinnedWord_det_ne_zero edges g L routes
  have hMul (v : Fin n) :
      a *ᵥ (fun i => (rationalGreen edges g v i : ℝ)) = fun i => (wordDipole g v i : ℝ) := by
    have h := congrArg (fun z : Fin n → ℤ => fun i => (z i : ℝ)) (Matrix.mulVec_cramer A (wordDipole g v))
    funext i
    have hi := congrFun h i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at hi
    simp only [a, mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, rationalGreen,
      Rat.cast_div, Rat.cast_intCast, ← mul_div_assoc, ← sum_div]
    change (∑ j, (A i j : ℝ) * (A.cramer (wordDipole g v) j : ℝ)) / (A.det : ℝ) = _
    rw [hi]
    exact mul_div_cancel_left₀ _ hD
  have hDipole (v : Fin n) (f : Fin n → ℝ) : (fun i => (wordDipole g v i : ℝ)) ⬝ᵥ f = f v - f g := by
    simp only [wordDipole, dotProduct, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
  have hForm (v : Fin n) (f : Fin n → ℝ) :
      edgeBilinear edges (fun i => (rationalGreen edges g v i : ℝ)) f +
        (rationalGreen edges g v g : ℝ) * f g = f v - f g := by
    rw [← hDipole v, ← hMul v]
    exact (pinnedWord_bilinear edges g _ f).symm
  constructor
  · intro v
    have hz := hForm v (fun _ => 1)
    simpa [edgeBilinear] using hz
  · intro v f hf
    simpa only [hf, mul_zero, add_zero, sub_zero] using hForm v f

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
