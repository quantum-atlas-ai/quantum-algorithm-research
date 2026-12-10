module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.AllPairsSketch
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-!

# Constructing the exact grounded Green embedding
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped InnerProductSpace BigOperators

@[expose] public section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {w : ℕ}

/-- Free coordinates after grounding one vertex. -/
abbrev GroundedCoordinates (g : V) := EuclideanSpace ℝ {v : V // v ≠ g}

/-- Extend a grounded vector by zero at the fixed ground vertex. -/
def groundExtend (g : V) (x : GroundedCoordinates g) (v : V) : ℝ :=
  if hv : v ≠ g then x ⟨v, hv⟩ else 0

omit [Fintype V] in
theorem groundExtend_ground (g : V) (x : GroundedCoordinates g) : groundExtend g x g = 0 := by
  simp [groundExtend]

/-- The square-root conductance incidence operator of the given edge table. -/
noncomputable def groundedIncidence (edges : E → ConductanceEdge V w) (g : V) :
    GroundedCoordinates g →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun x := edgeEmbedding edges (groundExtend g x)
  map_add' x y := by
    have he : groundExtend g (x + y) = groundExtend g x + groundExtend g y := by
      funext v
      by_cases hv : v = g <;> simp [groundExtend, hv, PiLp.add_apply]
    ext e
    simp only [he, edgeEmbedding, PiLp.toLp_apply, PiLp.add_apply, Pi.add_apply]
    ring
  map_smul' c x := by
    have he : groundExtend g (c • x) = c • groundExtend g x := by
      funext v
      by_cases hv : v = g <;> simp [groundExtend, hv, PiLp.smul_apply, smul_eq_mul]
    ext e
    simp only [he, edgeEmbedding, PiLp.toLp_apply, PiLp.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

omit [Fintype V] in
theorem groundedIncidence_inner (edges : E → ConductanceEdge V w) (g : V)
    (x y : GroundedCoordinates g) :
    ⟪groundedIncidence edges g x, groundedIncidence edges g y⟫_ℝ =
      edgeBilinear edges (groundExtend g x) (groundExtend g y) := by
  simp only [PiLp.inner_apply, groundedIncidence, LinearMap.coe_mk, AddHom.coe_mk,
    edgeEmbedding, edgeBilinear, RCLike.inner_apply, conj_trivial]
  refine sum_congr rfl fun i _ => ?_
  have h := Real.sq_sqrt (edges i).weight_nonneg
  linear_combination
    ((groundExtend g x (edges i).source - groundExtend g x (edges i).target) *
      (groundExtend g y (edges i).source - groundExtend g y (edges i).target)) * h

/-- Connected positive word edges make the grounded incidence operator injective. -/
theorem groundedIncidence_injective (edges : E → ConductanceEdge V w) (g : V) (L : ℕ)
    (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) :
    Function.Injective (groundedIncidence edges g) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : edgeEnergy edges (groundExtend g x) = 0 := by
    have h := groundedIncidence_inner edges g x x
    rw [LinearMap.mem_ker.mp hx, inner_zero_left] at h
    unfold edgeEnergy
    rw [h, edgeBilinear]
    exact sum_congr rfl fun i _ => by ring
  have hBound := grounded_energy_coercive edges g L routes (groundExtend g x) (groundExtend_ground g x)
  rw [hz, mul_zero] at hBound
  ext v
  have hTerm : (groundExtend g x v.val) ^ 2 ≤ 0 :=
    (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ v.val)).trans hBound
  have hZero : groundExtend g x v.val = 0 := eq_zero_of_pow_eq_zero (le_antisymm hTerm (sq_nonneg _))
  simpa [groundExtend, v.property] using hZero

/-- For every connected input table, the grounded Green vectors exist. Their
identity is uniform over every vertex and every grounded test potential. -/
theorem grounded_green_exists (edges : E → ConductanceEdge V w) (g : V) (L : ℕ)
    (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) :
    ∃ green : V → V → ℝ, (∀ v, green v g = 0) ∧
      ∀ v f, f g = 0 → edgeBilinear edges (green v) f = f v := by
  let A := groundedIncidence edges g
  let M := A.adjoint.comp A
  have hM : Function.Injective M := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have he := LinearMap.adjoint_inner_right A x (A x)
    change ⟪x, M x⟫_ℝ = _ at he
    rw [LinearMap.mem_ker.mp hx, inner_zero_right] at he
    have hz := inner_self_eq_zero.mp he.symm
    exact groundedIncidence_injective edges g L routes (hz.trans (A.map_zero).symm)
  let inv := (LinearEquiv.ofBijective M ⟨hM, LinearMap.injective_iff_surjective.mp hM⟩).symm
  let b (v : V) : GroundedCoordinates g := if hv : v ≠ g then EuclideanSpace.single ⟨v, hv⟩ 1 else 0
  let green (v : V) := groundExtend g (inv (b v))
  refine ⟨green, fun _ => groundExtend_ground _ _, fun v f hf => ?_⟩
  let y : GroundedCoordinates g := WithLp.toLp 2 (fun i => f i)
  have hy : groundExtend g y = f := by
    funext u
    by_cases hu : u = g <;> simp [groundExtend, hu, hf, y]
  have hSolve : M (inv (b v)) = b v :=
    (LinearEquiv.ofBijective M ⟨hM, LinearMap.injective_iff_surjective.mp hM⟩).apply_symm_apply _
  rw [← hy, ← groundedIncidence_inner edges g]
  change ⟪A (inv (b v)), A y⟫_ℝ = groundExtend g y v
  rw [hy]
  rw [← LinearMap.adjoint_inner_left A y (A (inv (b v)))]
  change ⟪M (inv (b v)), y⟫_ℝ = f v
  rw [hSolve]
  by_cases hv : v = g
  · subst v
    simp [b, hf]
  · simp [b, hv, y, EuclideanSpace.inner_single_left]

/-- Every word graph with positive routes to ground has an exact resistance embedding.
A single random sign matrix works simultaneously for its full set of endpoint pairs. -/
theorem wordGraph_greenSketch {n d : ℕ} (edges : Fin n → ConductanceEdge V w) (g : V)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ green : V → V → ℝ, (∀ v, green v g = 0) ∧
      (∀ v f, f g = 0 → edgeBilinear edges (green v) f = f v) ∧
      seedChance (fun seed : Fin d → Fin n → Bool => ∃ s t : V,
        sketchPairFails d ε ((green s s - green t s) - (green s t - green t t))
          (sketchEnergy seed (fun i =>
            edgeEmbedding edges (green s) i - edgeEmbedding edges (green t) i))) ≤
        (Fintype.card V : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) := by
  obtain ⟨green, hg, hSolve⟩ := grounded_green_exists edges g L routes
  exact ⟨green, hg, hSolve, greenSketch_allPairs edges g green hg hSolve ε hε hε₁⟩

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
