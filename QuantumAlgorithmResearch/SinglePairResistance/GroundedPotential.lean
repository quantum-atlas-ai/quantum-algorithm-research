module

public import QuantumAlgorithmResearch.SinglePairResistance.GraphVoltageFlip
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Grounded solutions of the actual weighted Kirchhoff equations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- Conductance is nonnegative, including at nonedges. -/
theorem weight_nonneg {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (u v : Vertex m) : 0 ≤ weight G x u v := by
  have h := weight_values G x u v
  simp at h
  rcases h with h | h | h <;> rw [h] <;> norm_num

/-- Symmetry and the constant null vector force the sum of all Laplacian coordinates to vanish. -/
theorem laplacian_sum_zero {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) : ∑ u, laplacian G x f u = 0 := by
  simpa [laplacian] using laplacian_reciprocity G x (fun _ => 1) f

/-- A harmonic potential is constant on the connected direct graph. -/
theorem harmonic_constant {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) (h : ∀ v, laplacian G x f v = 0) (u v : Vertex m) :
    f u = f v := by
  let E := fun a b => weight G x a b * (f a - f b) ^ 2
  have hn (a b) : 0 ≤ E a b := mul_nonneg (weight_nonneg G x a b) (sq_nonneg _)
  have hz := laplacian_energy G x f
  simp only [h, mul_zero, Finset.sum_const_zero] at hz
  change 0 = (∑ a, ∑ b, E a b) / 2 at hz
  have along (a b) (e : adjacent G a b) : f a = f b := by
    have hi : E a b ≤ ∑ j, E a j := Finset.single_le_sum (fun j _ => hn a j) (Finset.mem_univ b)
    have hj : (∑ j, E a j) ≤ ∑ i, ∑ j, E i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ a)
    have hzero : E a b = 0 := le_antisymm (hi.trans (hj.trans (by linarith))) (hn a b)
    have hs : (f a - f b) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left
      ((weight_pos_iff G x a b).2 e).ne'
    linarith [mul_self_eq_zero.mp (by simpa only [pow_two] using hs : (f a - f b) * (f a - f b) = 0)]
  have walk := connected G u v
  induction walk with
  | refl => rfl
  | tail _ e ih => exact ih.trans (along _ _ e)

/-- Potentials pinned to zero at the selected ground vertex. -/
private def groundedSpace {m : ℕ} (ground : Vertex m) : Submodule ℝ (Vertex m → ℝ) where
  carrier := {f | f ground = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f g hf hg
    change f ground = 0 at hf
    change g ground = 0 at hg
    change f ground + g ground = 0
    rw [hf, hg, add_zero]
  smul_mem' := by
    intro r f hf
    change f ground = 0 at hf
    change r * f ground = 0
    rw [hf, mul_zero]

/-- The grounded Laplacian acts on the non-ground coordinates. -/
private def groundedMap {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (ground : Vertex m) : groundedSpace ground →ₗ[ℝ] groundedSpace ground where
  toFun f := ⟨fun v => if v = ground then 0 else laplacian G x f v, by
    change (if ground = ground then 0 else _) = (0 : ℝ)
    simp⟩
  map_add' f g := by
    apply Subtype.ext
    funext v
    change (if v = ground then 0 else laplacian G x (fun z => f.val z + g.val z) v) =
      (if v = ground then 0 else laplacian G x f v) + (if v = ground then 0 else laplacian G x g v)
    split_ifs
    · simp
    · rw [laplacian, laplacian, laplacian, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' r f := by
    apply Subtype.ext
    funext v
    change (if v = ground then 0 else laplacian G x (fun z => r * f.val z) v) =
      r * (if v = ground then 0 else laplacian G x f v)
    split_ifs
    · simp
    · rw [laplacian, laplacian, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Finite edge sums with the same value away from the ground and equal totals agree at ground. -/
private theorem eq_at_ground {V : Type*} [Fintype V] (ground : V)
    (f g : V → ℝ) (h : ∀ v, v ≠ ground → f v = g v)
    (total : ∑ v, f v = ∑ v, g v) : ∀ v, f v = g v := by
  intro v
  by_cases hv : v = ground
  · subst v
    have hs : (∑ v ∈ Finset.univ.erase ground, f v) = ∑ v ∈ Finset.univ.erase ground, g v :=
      Finset.sum_congr rfl fun v hv => h v (Finset.mem_erase.mp hv).1
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ ground),
      ← Finset.sum_erase_add _ g (Finset.mem_univ ground), hs] at total
    exact add_left_cancel total
  · exact h v hv

/-- Every zero-sum demand has a unique solution grounded at any designated vertex. -/
theorem existsUnique_grounded {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (ground : Vertex m) (b : Vertex m → ℝ) (hb : ∑ v, b v = 0) :
    ∃! f : Vertex m → ℝ, f ground = 0 ∧ ∀ v, laplacian G x f v = b v := by
  let A := groundedMap G x ground
  have inj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro f hf
    have hd := LinearMap.mem_ker.mp hf
    have h : ∀ v, laplacian G x f v = (0 : ℝ) := by
      apply eq_at_ground ground
      · intro v hv
        have hh := congrFun (congrArg Subtype.val hd) v
        simpa [A, groundedMap, hv] using hh
      · simp [laplacian_sum_zero]
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (funext fun v =>
      (harmonic_constant G x f h v ground).trans f.property))
  let target : groundedSpace ground := ⟨fun v => if v = ground then 0 else b v, by
    change (if ground = ground then 0 else _) = (0 : ℝ)
    simp⟩
  obtain ⟨f, hf⟩ := LinearMap.surjective_of_injective inj target
  refine ⟨f, ⟨f.property, ?_⟩, ?_⟩
  · apply eq_at_ground ground
    · intro v hv
      have hh := congrFun (congrArg Subtype.val hf) v
      simpa [target, A, groundedMap, hv] using hh
    · rw [laplacian_sum_zero, hb]
  · intro g hg
    let g' : groundedSpace ground := ⟨g, hg.1⟩
    have eq : A g' = target := by
      apply Subtype.ext
      funext v
      simp [A, groundedMap, target, g', hg.2]
    exact congrArg Subtype.val (inj (eq.trans hf.symm))

/-- A unit source and sink have zero total demand. -/
theorem demand_sum_zero {V : Type*} [Fintype V] (s t : V) : ∑ v, demand s t v = 0 := by
  simpa using sum_demand s t (fun _ => 1)

/-- The canonical potential sends one unit from source to sink, with the sink at zero. -/
def unitPotential {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (s t : Vertex m) : Vertex m → ℝ :=
  (existsUnique_grounded G x t (demand s t) (demand_sum_zero s t)).exists.choose

/-- The canonical potential satisfies both grounding and the full Kirchhoff equations. -/
theorem unitPotential_spec {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (s t : Vertex m) :
    unitPotential G x s t t = 0 ∧ ∀ v, laplacian G x (unitPotential G x s t) v = demand s t v :=
  (existsUnique_grounded G x t (demand s t) (demand_sum_zero s t)).exists.choose_spec

end QuantumAlgorithmResearch.SinglePairResistance.Direct
