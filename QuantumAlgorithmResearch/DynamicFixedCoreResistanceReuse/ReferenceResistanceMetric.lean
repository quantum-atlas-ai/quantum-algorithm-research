module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GreenWordRound
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarElimination
import Mathlib.Tactic.FieldSimp

/-!

# The resistance metric of the original word graph
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {n m w : ℕ}

private theorem edgePair_self (edges : Fin m → ConductanceEdge (Fin n) w) (f : Fin n → ℝ) :
    edgeBilinear edges f f = edgeEnergy edges f := by
  unfold edgeBilinear edgeEnergy
  exact sum_congr rfl fun i _ => by ring

private theorem edgePair_symm (edges : Fin m → ConductanceEdge (Fin n) w) (f g : Fin n → ℝ) :
    edgeBilinear edges f g = edgeBilinear edges g f := by
  unfold edgeBilinear
  exact sum_congr rfl fun i _ => by ring

private theorem negativePart_drop (x y : ℝ) :
    (min x 0 - min y 0) ^ 2 ≤ (x - y) * (min x 0 - min y 0) := by
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · rw [min_eq_left hx, min_eq_left hy, pow_two]
  · rw [min_eq_left hx, min_eq_right (le_of_not_ge hy)]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hx (le_of_not_ge hy)]
  · rw [min_eq_left hy, min_eq_right (le_of_not_ge hx)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hx) hy]
  · simp only [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy),
      sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]

/-- The exact grounded Green response to a nonnegative unit source has
nonnegative voltage. Testing by its negative part proves the discrete
maximum principle on the actual conductance table. -/
theorem rationalGreen_nonneg (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (s v : Fin n) :
    0 ≤ (rationalGreen edges g s v : ℝ) := by
  obtain ⟨hg, hs⟩ := rationalGreen_correct edges g L paths
  let f (i : Fin n) := (rationalGreen edges g s i : ℝ)
  let bad (i : Fin n) := min (f i) 0
  have hGround : bad g = 0 := by simp [bad, f, hg]
  have hTest : edgeBilinear edges f bad = bad s := hs s bad hGround
  have hClip : edgeEnergy edges bad ≤ edgeBilinear edges f bad := by
    unfold edgeEnergy edgeBilinear
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (negativePart_drop _ _) (edges i).weight_nonneg
  have hZ : edgeEnergy edges bad = 0 :=
    le_antisymm (hClip.trans (hTest.trans_le (min_le_right _ _))) (edgeEnergy_nonneg _ _)
  have hCo := grounded_energy_coercive edges g L paths bad hGround
  rw [hZ, mul_zero] at hCo
  have hTerm : bad v ^ 2 ≤ 0 := (single_le_sum (fun i _ => sq_nonneg (bad i)) (mem_univ v)).trans hCo
  have hMin : bad v = 0 := eq_zero_of_pow_eq_zero (le_antisymm hTerm (sq_nonneg _))
  exact (le_of_eq hMin.symm).trans (min_le_left _ _)

/-- Reciprocity follows by testing the two grounded Green equations
against one another. -/
theorem rationalGreen_reciprocal (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (s t : Fin n) :
    (rationalGreen edges g s t : ℝ) = (rationalGreen edges g t s : ℝ) := by
  obtain ⟨hg, hs⟩ := rationalGreen_correct edges g L paths
  exact (hs t _ (hg s)).symm.trans ((edgePair_symm edges _ _).trans (hs s _ (hg t)))

/-- Difference of the two reference responses gives the dipole potential. -/
noncomputable def referenceDipole (edges : Fin m → ConductanceEdge (Fin n) w) (g s t : Fin n) :
    Fin n → ℝ :=
  fun i => (rationalGreen edges g s i : ℝ) - (rationalGreen edges g t i : ℝ)

/-- A dipole tests against any potential. Subtracting a constant to set the
ground changes neither the energy pairing nor the tested endpoint drop. -/
theorem referenceDipole_test (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (s t : Fin n) (f : Fin n → ℝ) :
    edgeBilinear edges (referenceDipole edges g s t) f = f s - f t := by
  obtain ⟨_, hSolve⟩ := rationalGreen_correct edges g L paths
  let test (i : Fin n) := f i - f g
  have hf : test g = 0 := sub_self _
  have hSum : edgeBilinear edges (referenceDipole edges g s t) f =
      edgeBilinear edges (fun i => (rationalGreen edges g s i : ℝ)) test -
        edgeBilinear edges (fun i => (rationalGreen edges g t i : ℝ)) test := by
    unfold edgeBilinear
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [referenceDipole, test]; ring
  rw [hSum, hSolve s test hf, hSolve t test hf]
  dsimp [test]
  ring

/-- The energy of the reference dipole is the variational reference
resistance already used by the finite-word embedding. -/
theorem referenceDipole_energy (edges : Fin m → ConductanceEdge (Fin n) w) (g s t : Fin n) :
    edgeEnergy edges (referenceDipole edges g s t) = referenceResistance edges g s t := rfl

/-- Swapping the terminals reverses the dipole and preserves its energy. -/
theorem referenceResistance_symm (edges : Fin m → ConductanceEdge (Fin n) w) (g s t : Fin n) :
    referenceResistance edges g s t = referenceResistance edges g t s := by
  unfold referenceResistance edgeEnergy
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Change the ground without changing any pair resistance. -/
theorem referenceResistance_ground_independent (edges : Fin m → ConductanceEdge (Fin n) w) (g h : Fin n)
    (L : ℕ) (hg : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (hh : ∀ v, ∃ l ≤ L, GroundRoute edges h v l)
    (s t : Fin n) :
    referenceResistance edges g s t = referenceResistance edges h s t := by
  let u := referenceDipole edges g s t
  let v := referenceDipole edges h s t
  calc
    _ = edgeBilinear edges u u := (edgePair_self edges u).symm
    _ = u s - u t := referenceDipole_test edges g L hg s t u
    _ = edgeBilinear edges v u := (referenceDipole_test edges h L hh s t u).symm
    _ = edgeBilinear edges u v := edgePair_symm edges _ _
    _ = v s - v t := referenceDipole_test edges g L hg s t v
    _ = edgeBilinear edges v v := (referenceDipole_test edges h L hh s t v).symm
    _ = _ := edgePair_self edges v

/-- Grounding at the middle vertex makes the two Green cross terms
nonnegative. The resulting triangle inequality is independent of ground. -/
theorem referenceResistance_triangle (edges : Fin m → ConductanceEdge (Fin n) w) (g u v z : Fin n)
    (L : ℕ) (paths : ∀ s t, ∃ l ≤ L, GroundRoute edges s t l) :
    referenceResistance edges g u z ≤ referenceResistance edges g u v + referenceResistance edges g v z := by
  have he := referenceResistance_ground_independent edges g v L (paths g) (paths v)
  rw [he u z, he u v, he v z]
  simp_rw [referenceResistance_readout edges v L (paths v)]
  obtain ⟨hGround, _⟩ := rationalGreen_correct edges v L (paths v)
  have hVu := (rationalGreen_reciprocal edges v L (paths v) v u).trans (hGround u)
  have hVz := (rationalGreen_reciprocal edges v L (paths v) v z).trans (hGround z)
  simp only [hVu, hVz, hGround]
  linarith only [rationalGreen_nonneg edges v L (paths v) u z, rationalGreen_nonneg edges v L (paths v) z u]

/-- A harmonic clique edge preserves the individual resistance leverage
cap of its two incident edges. This is the bound using the exact original
graph, before the matrix second-moment argument. -/
theorem referenceHarmonic_leverage (original : Fin m → ConductanceEdge (Fin n) w) (g u v z : Fin n)
    (L : ℕ) (paths : ∀ s t, ∃ l ≤ L, GroundRoute original s t l)
    (a b τ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hu : a * referenceResistance original g u v ≤ τ)
    (hv : b * referenceResistance original g v z ≤ τ) :
    harmonicConductance a b * referenceResistance original g u z ≤ τ := by
  by_cases h : a + b = 0
  · simpa [harmonicConductance, h] using hτ
  have hP : 0 < a + b := (add_nonneg ha hb).lt_of_ne' h
  have hT := referenceResistance_triangle original g u v z L paths
  refine (mul_le_mul_of_nonneg_left hT (div_nonneg (mul_nonneg ha hb) hP.le)).trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hP).mpr
  have hL := mul_le_mul_of_nonneg_left hu hb
  have hR := mul_le_mul_of_nonneg_left hv ha
  linarith only [hL, hR]

/-- The squared tested voltage drop is bounded by the graph energy times
the true pair resistance. -/
theorem reference_voltageDrop_sq (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (s t : Fin n) (x : Fin n → ℝ) :
    (x s - x t) ^ 2 ≤ referenceResistance edges g s t * edgeEnergy edges x := by
  let u := referenceDipole edges g s t
  have h : edgeBilinear edges u x ^ 2 ≤ edgeEnergy edges u * edgeEnergy edges x := by
    unfold edgeBilinear edgeEnergy
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ => mul_nonneg (edges i).weight_nonneg (sq_nonneg _))
      (fun i _ => mul_nonneg (edges i).weight_nonneg (sq_nonneg _)) (fun i _ => ?_)
    exact le_of_eq (by ring)
  rwa [referenceDipole_test edges g L paths s t x, referenceDipole_energy] at h

/-- An original occurrence has leverage at most one. This also holds
when its endpoints coincide. -/
theorem reference_input_leverage (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (i : Fin m) :
    (edges i).weight * referenceResistance edges g (edges i).source (edges i).target ≤ 1 := by
  let s := (edges i).source
  let t := (edges i).target
  let u := referenceDipole edges g s t
  let R := referenceResistance edges g s t
  have hR : 0 ≤ R := edgeEnergy_nonneg edges u
  have hDrop : u s - u t = R := by
    calc
      _ = edgeBilinear edges u u := (referenceDipole_test edges g L paths s t u).symm
      _ = _ := edgePair_self edges u
  have hi := single_le_sum (f := fun j => (edges j).weight * (u (edges j).source - u (edges j).target) ^ 2)
    (fun j _ => mul_nonneg (edges j).weight_nonneg (sq_nonneg _)) (mem_univ i)
  change (edges i).weight * (u s - u t) ^ 2 ≤ R at hi
  change (edges i).weight * R ≤ 1
  by_cases hPos : 0 < R
  · rw [hDrop, pow_two, ← mul_assoc] at hi
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hi) hPos
  · rw [le_antisymm (le_of_not_gt hPos) hR, mul_zero]
    norm_num

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
