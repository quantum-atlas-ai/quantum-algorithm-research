module

public import QuantumAlgorithmResearch.SinglePairResistance.DirectResistance
import QuantumAlgorithmResearch.SinglePairResistance.MGG.Correlation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The Fourier correlation bound applies to exactly the four forward maps of the
simple leaf graph, with a comparison between labelled and simple edge energies.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open QuantumAlgorithmResearch.SinglePairResistance.MGGFourier (corrHorizontal corrVertical correlation_bound)

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- The same forward shear in the leaf graph's flattened index coordinates. -/
private def forwardIndex {k : ℕ} (a : Fin 4) (i : Fin (k*k)) : Fin (k*k) :=
  finProdFinEquiv (mggForward a (finProdFinEquiv.symm i))

/-- The sum of a function over any one shear is unchanged. -/
private theorem sum_forward {k : ℕ} (a : Fin 4) (f : Fin (k*k) → ℝ) :
    ∑ i, f (forwardIndex a i) = ∑ i, f i := by
  let F := forwardIndex (k := k) a
  have inj : Function.Injective F := finProdFinEquiv.injective.comp
    ((mggForward_injective a).comp finProdFinEquiv.symm.injective)
  let e := Equiv.ofBijective F ⟨inj, Finite.surjective_of_injective inj⟩
  exact e.sum_comp f

/-- The four forward contributions are the horizontal and vertical correlation sums. -/
private theorem forward_correlation {k : ℕ} (hk : 0 < k) (f : Fin (k*k) → ℝ) :
    let g := fun a b : Fin k => f (finProdFinEquiv (a,b))
    (∑ i, ∑ a : Fin 4, f i * f (forwardIndex a i)) =
      corrHorizontal k hk g + corrVertical k hk g := by
  intro g
  rw [← finProdFinEquiv.sum_comp (fun i => ∑ a : Fin 4, f i * f (forwardIndex a i))]
  simp only [Fintype.sum_prod_type, forwardIndex, Equiv.symm_apply_apply]
  unfold corrHorizontal corrVertical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_succ, mggForward, g]
  norm_num [Nat.add_comm, Nat.add_left_comm]
  ring

/-- The unnormalized forward edge energy gives a uniform Poincaré lower bound. -/
private theorem forward_energy_lower {k : ℕ} (hk : 3 ≤ k) (f : Fin (k*k) → ℝ)
    (hz : ∑ i, f i = 0) :
    (8 - 5 * Real.sqrt 2) * (∑ i, f i ^ 2) ≤
      ∑ i, ∑ a : Fin 4, (f i - f (forwardIndex a i)) ^ 2 := by
  let g := fun a b : Fin k => f (finProdFinEquiv (a,b))
  have zero : ∑ i, ∑ j, g i j = 0 := by
    simp only [g]
    rw [← Fintype.sum_prod_type', finProdFinEquiv.sum_comp, hz]
  have norm : (∑ i, ∑ j, g i j ^ 2) = ∑ i, f i ^ 2 := by
    simp only [g]
    rw [← Fintype.sum_prod_type']
    exact finProdFinEquiv.sum_comp (fun i => f i ^ 2)
  have h := correlation_bound k hk g zero
  rw [norm, ← forward_correlation (by omega : 0 < k) f] at h
  have expanded : (∑ i, ∑ a : Fin 4, (f i - f (forwardIndex a i)) ^ 2) =
      8 * (∑ i, f i ^ 2) - 2 * (∑ i, ∑ a : Fin 4, f i * f (forwardIndex a i)) := by
    have expand (i : Fin (k*k)) (a : Fin 4) :
        (f i - f (forwardIndex a i)) ^ 2 =
          f i ^ 2 + f (forwardIndex a i) ^ 2 - 2 * (f i * f (forwardIndex a i)) := by ring
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i a => f (forwardIndex a i) ^ 2)]
    simp only [sum_forward (f := fun i => f i ^ 2), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    ring
  rw [expanded]
  have hb := (le_abs_self _).trans h
  linarith

/-- Forgetting the shear labels and removing loops loses at most a factor of eight in energy. -/
private theorem forward_energy_upper {k : ℕ} (f : Fin (k*k) → ℝ) :
    (∑ i, ∑ a : Fin 4, (f i - f (forwardIndex a i)) ^ 2) ≤ 8 * (mgg k).energy f := by
  have per (i : Fin (k*k)) (a : Fin 4) :
      (f i - f (forwardIndex a i)) ^ 2 ≤
        ∑ j, if (mgg k).adjacent i j then (f i - f j) ^ 2 else 0 := by
    by_cases eq : i = forwardIndex a i
    · rw [← eq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    · have h : (mgg k).adjacent i (forwardIndex a i) = true := by
        simp only [mgg, decide_eq_true_iff]
        exact ⟨eq, Or.inl ⟨a, (Equiv.symm_apply_apply _ _).symm⟩⟩
      have le := Finset.single_le_sum (f := fun j =>
        if (mgg k).adjacent i j then (f i - f j) ^ 2 else 0)
        (fun _ _ => by split <;> positivity) (Finset.mem_univ (forwardIndex a i))
      simpa only [h, ite_true] using le
  have bound := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (k*k)))) =>
    Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 4))) => per i a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum] at bound
  unfold LeafGraph.energy
  linarith

/-- Simple MGG on every grid of side at least three has variance at most ten times energy. -/
theorem mgg_leaf_gap {k : ℕ} (hk : 3 ≤ k) (f : Fin (k*k) → ℝ) :
    (∑ i, (f i - (∑ j, f j) / ((k*k : ℕ) : ℝ)) ^ 2) ≤ 10 * (mgg k).energy f := by
  let c : ℝ := (∑ j, f j) / ((k*k : ℕ) : ℝ)
  let z := fun i => f i - c
  have hz : ∑ i, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, c]
    rw [mul_div_cancel₀ _ (by positivity), sub_self]
  have h := (forward_energy_lower hk z hz).trans (forward_energy_upper z)
  have en : (mgg k).energy z = (mgg k).energy f := by
    unfold LeafGraph.energy
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : z i - z j = f i - f j := by dsimp [z]; ring
    rw [e]
  have hs : Real.sqrt 2 ≤ 36 / 25 := by
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hq : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [en] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hq]

/-- The two-by-two MGG grid is a four-cycle and satisfies the same bound. -/
private theorem mgg_two_gap (f : Fin 4 → ℝ) :
    (∑ i, (f i - (∑ j, f j) / 4) ^ 2) ≤ 10 * (mgg 2).energy f := by
  have table (i j : Fin 4) :
      (mgg 2).adjacent i j =
        ((i == 0 || i == 3) != (j == 0 || j == 3)) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [LeafGraph.energy, table, Fin.sum_univ_succ]
  norm_num
  nlinarith [sq_nonneg (f 0 + f 3 - f 1 - f 2), sq_nonneg (f 0 - f 1),
    sq_nonneg (f 0 - f 2), sq_nonneg (f 3 - f 1), sq_nonneg (f 3 - f 2)]

/-- The uniform variance bound on the exact simple MGG topology, including the two-by-two grid. -/
theorem mgg_gap {k : ℕ} (hk : 2 ≤ k) (f : Fin (k*k) → ℝ) :
    (∑ i, (f i - (∑ j, f j) / ((k*k : ℕ) : ℝ)) ^ 2) ≤ 10 * (mgg k).energy f := by
  by_cases h : k = 2
  · subst k
    norm_num
    exact mgg_two_gap f
  · exact mgg_leaf_gap (by omega) f

/-- The concrete MGG leaf graph transported to a finite leaf index of the same cardinality. -/
def mggLeaves {q k : ℕ} (size : k*k = q) : LeafGraph q :=
  size ▸ mgg k

/-- Transport to heap coordinates preserves the eight-neighbor bound. -/
theorem mggLeaves_degree {q k : ℕ} (size : k*k = q) (i : Fin q) :
    (Finset.univ.filter fun j => (mggLeaves size).adjacent i j = true).card ≤ 8 := by
  subst q
  exact mgg_degree k i

/-- Transport to heap coordinates preserves the uniform Poincaré inequality. -/
theorem mggLeaves_gap {q k : ℕ} (size : k*k = q) (hk : 2 ≤ k) (f : Fin q → ℝ) :
    (∑ i, (f i - (∑ j, f j) / (q : ℝ)) ^ 2) ≤ 10 * (mggLeaves size).energy f := by
  subst q
  exact mgg_gap hk f

/-- On the actual direct graph with MGG leaves the normalized Rayleigh gap is at least 1/1440. -/
theorem mgg_direct_gap {m k : ℕ} (size : k*k = m+1) (hk : 2 ≤ k) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) (orth : ∑ v, weightedDegree (mggLeaves size) x v * f v = 0) :
    (1 / 1440 : ℝ) * (∑ v, weightedDegree (mggLeaves size) x v * f v ^ 2) ≤
      ∑ v, f v * laplacian (mggLeaves size) x f v :=
  direct_laplacian_gap (mggLeaves size) x f (mggLeaves_degree size) (mggLeaves_gap size hk) orth

/-- Each side has 4^a leaves and one less internal vertex. -/
def completeSize (a : ℕ) : ℕ := 4 ^ a - 1

/-- The leaf count is also the square of the MGG grid side length. -/
theorem completeSize_grid (a : ℕ) : 2 ^ a * 2 ^ a = completeSize a + 1 := by
  rw [← mul_pow]
  have h : 0 < 4 ^ a := by positivity
  change 4 ^ a = 4 ^ a - 1 + 1
  omega

/-- The simple MGG graph on the leaves of the two complete heap trees. -/
def completeMgg (a : ℕ) : LeafGraph (completeSize a + 1) :=
  mggLeaves (completeSize_grid a)

/-- The number of leaves is a power of two, as required by the complete-tree flow. -/
private theorem completeSize_pow (a : ℕ) : completeSize a + 1 = 2 ^ (a+a) := by
  rw [← completeSize_grid, pow_add]

/-- On each positive-height instance, the exact direct graph has a uniform normalized gap. -/
theorem completeMgg_gap {a : ℕ} (ha : 0 < a) (x : Fin (completeSize a + 1) → Bool)
    (f : Vertex (completeSize a) → ℝ)
    (orth : ∑ v, weightedDegree (completeMgg a) x v * f v = 0) :
    (1 / 1440 : ℝ) * (∑ v, weightedDegree (completeMgg a) x v * f v ^ 2) ≤
      ∑ v, f v * laplacian (completeMgg a) x f v :=
  mgg_direct_gap (completeSize_grid a) (Nat.le_self_pow (by omega) 2) x f orth

/-- The actual MGG expander family requires at least n/10368 queries at relative error
1/(2n²). Here n is the number of graph vertices, and only algorithmic success is assumed. -/
theorem completeMgg_main_lower {a w T : ℕ} (ha : 0 < a)
    (encode : Reply (Vertex (completeSize a)) → BitVec w) (Work : Type*)
    [Fintype (BitVec w)] [Fintype Work]
    (P : Query.Program (Address (completeSize a)) (BitVec w × Work) T)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (Fintype.card (Vertex (completeSize a)) : ℝ) ^ 2))
        (resistance (completeMgg a) x))
      (P.run (wordOracle (completeMgg a) encode Work) x T)) :
    (Fintype.card (Vertex (completeSize a)) : ℝ) / 10368 ≤ (T : ℝ) := by
  have hk : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
  have hq : 4 ≤ completeSize a + 1 := by rw [← completeSize_grid]; nlinarith
  have hc : (Fintype.card (Vertex (completeSize a)) : ℝ) =
      4 * ((completeSize a + 1 : ℕ) : ℝ) - 2 := by
    rw [card_vertex, Nat.cast_sub (by omega)]
    norm_num
  rw [hc] at success ⊢
  exact direct_main_lower (completeMgg a) encode Work P (completeSize_pow a) hq success

/-- A scan of 13n physical words on the same family determines the exact root resistance. -/
theorem completeMgg_main_upper (a : ℕ) :
    (@readAll (completeSize a)).length = 13 * Fintype.card (Vertex (completeSize a)) ∧
      ∃ decode : List (Reply (Vertex (completeSize a))) → ℝ, ∀ x,
        decode ((@readAll (completeSize a)).map (answer (completeMgg a) x)) =
          resistance (completeMgg a) x := by
  refine ⟨by rw [readAll_length, card_vertex], resistance_scan (completeMgg a) ?_⟩
  intro u
  exact (ports_bound (completeMgg a) (mggLeaves_degree (completeSize_grid a)) u).trans (by decide)

end QuantumAlgorithmResearch.SinglePairResistance.Direct
