module

public import QuantumAlgorithmResearch.SinglePairResistance.GraphEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Rank-one voltage and resistance identities derived from the same graph's Kirchhoff equations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- Source and sink ends of a matching edge. -/
def leftLeaf {m : ℕ} (i : Fin (m+1)) : Vertex m := (false, Sum.inr i)

/-- The right endpoint of a matching edge. -/
def rightLeaf {m : ℕ} (i : Fin (m+1)) : Vertex m := (true, Sum.inr i)

/-- Unit boundary demand from the first vertex to the second. -/
def demand {V : Type*} (s t v : V) : ℝ :=
  (if v = s then 1 else 0) - (if v = t then 1 else 0)

/-- Pairing with the demand vector reads the potential difference. -/
theorem sum_demand {V : Type*} [Fintype V] (s t : V) (φ : V → ℝ) :
    (∑ u, φ u * demand s t u) = φ s - φ t := by
  unfold demand
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Only the two orientations of the designated matching edge carry a given bit. -/
theorem matchingBit_eq_some_iff {m : ℕ} (i : Fin (m+1)) (u v : Vertex m) :
    matchingBit u v = some i ↔
      (u = leftLeaf i ∧ v = rightLeaf i) ∨ (u = rightLeaf i ∧ v = leftLeaf i) := by
  obtain ⟨s, u⟩ := u
  obtain ⟨t, v⟩ := v
  cases u <;> cases v <;> cases s <;> cases t <;> simp [matchingBit, leftLeaf, rightLeaf]
  all_goals
    constructor
    · exact fun h => ⟨h.2, h.1.symm.trans h.2⟩
    · exact fun h => ⟨h.1.trans h.2.symm, h.1⟩

/-- The matrix change induced by increasing one matching weight from one to two. -/
theorem weight_flip_delta {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (low : x i = false) (u v : Vertex m) :
    weight G (Query.flip x i) u v - weight G x u v =
      if (u = leftLeaf i ∧ v = rightLeaf i) ∨ (u = rightLeaf i ∧ v = leftLeaf i)
      then 1 else 0 := by
  by_cases h : matchingBit u v = some i
  · have e := (matchingBit_eq_some_iff i u v).1 h
    norm_num [e, weight, h, Query.flip, conductance, low]
  · have e : ¬ ((u = leftLeaf i ∧ v = rightLeaf i) ∨
        (u = rightLeaf i ∧ v = leftLeaf i)) := fun yes => h ((matchingBit_eq_some_iff i u v).2 yes)
    rw [ite_eq_right e, weight_flip_same G x i u v h, sub_self]

/-- The only new term in the Laplacian is the rank-one matching incidence form. -/
theorem laplacian_flip_delta {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (low : x i = false) (φ : Vertex m → ℝ) (u : Vertex m) :
    laplacian G (Query.flip x i) φ u - laplacian G x φ u =
      (φ (leftLeaf i) - φ (rightLeaf i)) * demand (leftLeaf i) (rightLeaf i) u := by
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul, weight_flip_delta G x i low]
  have hne : leftLeaf i ≠ rightLeaf i := by simp [leftLeaf, rightLeaf]
  by_cases hL : u = leftLeaf i
  · subst u
    simp [demand, hne]
  · by_cases hR : u = rightLeaf i
    · subst u
      simp [demand, hL]
    · simp [demand, hL, hR]

/-- Reciprocity for the actual symmetric graph Laplacian. -/
theorem laplacian_reciprocity {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (φ ψ : Vertex m → ℝ) :
    (∑ u, φ u * laplacian G x ψ u) = ∑ u, ψ u * laplacian G x φ u := by
  have expand (f g : Vertex m → ℝ) :
      (∑ u, f u * laplacian G x g u) =
        (∑ u, ∑ v, f u * (weight G x u v * g u)) -
        ∑ u, ∑ v, f u * (weight G x u v * g v) := by
    simp only [laplacian, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [expand, expand]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [weight_symm G x v u]
    ring

/-- The unit response across a low matching edge has a voltage drop in [0,1]. -/
theorem edge_response_range {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (low : x i = false) (w : Vertex m → ℝ)
    (response : ∀ u, laplacian G x w u = demand (leftLeaf i) (rightLeaf i) u) :
    0 ≤ w (leftLeaf i) - w (rightLeaf i) ∧ w (leftLeaf i) - w (rightLeaf i) ≤ 1 := by
  have identity : energy G x w = w (leftLeaf i) - w (rightLeaf i) := by
    rw [direct_energy_eq]
    simp only [response]
    exact sum_demand _ _ _
  have tree_nonneg (s : Bool) : 0 ≤ treeEnergy (fun v => w (s, v)) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let work := fun j : Fin (m+1) => conductance (x j) *
    (w (false, Sum.inr j) - w (true, Sum.inr j)) ^ 2
  have nonneg (j : Fin (m+1)) : 0 ≤ work j := by
    apply mul_nonneg _ (sq_nonneg _)
    cases x j <;> norm_num [conductance]
  have oneEdge : (w (leftLeaf i) - w (rightLeaf i)) ^ 2 ≤ ∑ j, work j := by
    have h := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
    simpa [work, conductance, low, leftLeaf, rightLeaf] using h
  change _ + _ + (∑ j, work j) = _ at identity
  have rsq : (w (leftLeaf i) - w (rightLeaf i)) ^ 2 ≤ w (leftLeaf i) - w (rightLeaf i) := by
    linarith [tree_nonneg false, tree_nonneg true,
      G.energy_nonneg (fun j => w (false, Sum.inr j)), G.energy_nonneg (fun j => w (true, Sum.inr j))]
  constructor
  · exact (sq_nonneg _).trans rsq
  · nlinarith

/-- Low and high potentials on the same graph give the exact signed resistance drop. -/
theorem voltage_drop_of_solves {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (low : x i = false) (f g w : Vertex m → ℝ)
    (hf : ∀ u, laplacian G x f u = demand (false, root m) (true, root m) u)
    (hg : ∀ u, laplacian G (Query.flip x i) g u = demand (false, root m) (true, root m) u)
    (hw : ∀ u, laplacian G x w u = demand (leftLeaf i) (rightLeaf i) u) :
    let r := w (leftLeaf i) - w (rightLeaf i)
    let d₀ := f (leftLeaf i) - f (rightLeaf i)
    let d₁ := g (leftLeaf i) - g (rightLeaf i)
    d₁ = d₀ / (1 + r) ∧ voltage f - voltage g = d₀ ^ 2 / (1 + r) := by
  dsimp
  let l := leftLeaf i
  let r := rightLeaf i
  let d₀ := f l - f r
  let d₁ := g l - g r
  let ρ := w l - w r
  have hρ : 0 ≤ ρ := (edge_response_range G x i low w hw).1
  have relation (u : Vertex m) : laplacian G x f u - laplacian G x g u = d₁ * demand l r u := by
    have update := laplacian_flip_delta G x i low g u
    rw [hf u, ← hg u]
    exact update
  have paired (z : Vertex m → ℝ) :
      (∑ u, z u * laplacian G x f u) - (∑ u, z u * laplacian G x g u) =
        d₁ * (z l - z r) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, relation]
    calc
      _ = ∑ u, d₁ * (z u * demand l r u) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← Finset.mul_sum, sum_demand]
  have edge : d₀ - d₁ = d₁ * ρ := by
    have h := paired w
    rw [laplacian_reciprocity G x w f, laplacian_reciprocity G x w g] at h
    simpa only [hw, sum_demand] using h
  have read : voltage f - voltage g = d₁ * d₀ := by
    have h := paired f
    rw [laplacian_reciprocity G x f g] at h
    simpa only [hf, sum_demand, voltage] using h
  have den : 0 < 1 + ρ := by linarith
  have d₁eq : d₁ = d₀ / (1 + ρ) := (eq_div_iff den.ne').2 (by linarith)
  change d₁ = d₀ / (1 + ρ) ∧ voltage f - voltage g = d₀ ^ 2 / (1 + ρ)
  refine ⟨d₁eq, ?_⟩
  rw [read, d₁eq]
  ring

/-- The rank-one gap lower bound uses the actual current in the graph at either end of the flip. -/
theorem flip_gap_of_solves {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (low : x i = false) (f g w : Vertex m → ℝ)
    (hf : ∀ u, laplacian G x f u = demand (false, root m) (true, root m) u)
    (hg : ∀ u, laplacian G (Query.flip x i) g u = demand (false, root m) (true, root m) u)
    (hw : ∀ u, laplacian G x w u = demand (leftLeaf i) (rightLeaf i) u) :
    (current x f i) ^ 2 / 4 ≤ |voltage f - voltage g| ∧
      (current (Query.flip x i) g i) ^ 2 / 4 ≤ |voltage g - voltage f| := by
  have ⟨h₀, h₁⟩ := edge_response_range G x i low w hw
  have ⟨d, gap⟩ := voltage_drop_of_solves G x i low f g w hf hg hw
  have ⟨a, b⟩ := drop_ge_both_currents (β := 1)
    (d := f (leftLeaf i) - f (rightLeaf i)) (by norm_num) h₀ (by simpa using h₁)
  simp only [one_mul, mul_one] at a b
  rw [← d, ← gap] at b
  rw [← gap] at a
  have hflip : Query.flip x i i = true := by simp [Query.flip, low]
  simp only [current, conductance, low, hflip, Bool.false_eq_true, ite_false, ite_true, one_mul,
    leftLeaf, rightLeaf] at a b ⊢
  rw [abs_sub_comm (voltage g) (voltage f)]
  exact ⟨a.trans (le_abs_self _), b.trans (le_abs_self _)⟩

/-- The unit response and the terminal potential equations on the explicit graph provide the
two-direction flip estimate internally. The layer energy bound and voltage cap are explicit. -/
theorem query_lower_of_responses {m w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (Work : Type*) [Fintype (BitVec w)] [Fintype Work]
    (P : Query.Program (Address m) (BitVec w × Work) T) (hq : 4 ≤ m+1)
    (φ : (Fin (m+1) → Bool) → Vertex m → ℝ)
    (solve : ∀ x u, laplacian G x (φ x) u = demand (false, root m) (true, root m) u)
    (responses : ∀ x i, x i = false → ∃ ψ : Vertex m → ℝ,
      ∀ u, laplacian G x ψ u = demand (leftLeaf i) (rightLeaf i) u)
    (energyBound : ∀ x, ∑ i, (current x (φ x) i) ^ 2 ≤ 2 / ((m+1 : ℕ) : ℝ))
    (voltageBound : ∀ x, voltage (φ x) < 2)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (voltage (φ x)))
      (P.run (wordOracle G encode Work) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) := by
  refine query_lower_of_laplacian G encode Work P hq φ ?_ energyBound voltageBound ?_ success
  · intro x u
    rw [solve]
    by_cases hu : u = (false, root m)
    · subst u
      simp [demand]
    · by_cases hv : u = (true, root m) <;> norm_num [demand, hu, hv]
  · intro x i
    cases h : x i
    · obtain ⟨ψ, hw⟩ := responses x i h
      exact (flip_gap_of_solves G x i h (φ x) (φ (Query.flip x i)) ψ
        (solve x) (solve (Query.flip x i)) hw).1
    · have low : Query.flip x i i = false := by simp [Query.flip, h]
      obtain ⟨ψ, hw⟩ := responses (Query.flip x i) i low
      have both := flip_gap_of_solves G (Query.flip x i) i low
        (φ (Query.flip x i)) (φ x) ψ (solve (Query.flip x i))
        (by rw [Query.flip_flip]; exact solve x) hw
      simpa only [Query.flip_flip] using both.2

end QuantumAlgorithmResearch.SinglePairResistance.Direct
