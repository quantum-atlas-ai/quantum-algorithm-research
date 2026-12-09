module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.HardReadout
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.FixedWeightMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

The simultaneous hard-input law is the uniform product of the two slices
in each row. The centered bilinear observable uses the realized weight of
its row, including before conditioning on a choice of slices.
-/

@[expose] public section

open Finset
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.FixedWeightBlock

open SparseHardFamily CartesianHardGraph FixedWeightMoments

private theorem slice_sum {m low high : ℕ} (hl : low < high)
    (g : Finset (Fin m) → ℝ) :
    (∑ x : Slice m low high, g x.val) =
      (∑ s ∈ (univ : Finset (Fin m)).powersetCard low, g s) +
        ∑ s ∈ (univ : Finset (Fin m)).powersetCard high, g s := by
  have hs (k : ℕ) (hk : k = low ∨ k = high) :
      (∑ x ∈ (univ : Finset (Slice m low high)).filter (fun x => x.val.card = k), g x.val) =
        ∑ s ∈ (univ : Finset (Fin m)).powersetCard k, g s := by
    apply Finset.sum_bij (fun x _ => x.val)
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · exact fun x _ y _ h => Subtype.ext h
    · intro s hs
      have he := (Finset.mem_powersetCard.mp hs).2
      have hp : s.card = low ∨ s.card = high := by rw [he]; exact hk
      exact ⟨⟨s, hp⟩, by simp [he], rfl⟩
    · intros
      rfl
  have he : (univ : Finset (Slice m low high)).filter (fun x => ¬x.val.card = low) =
      univ.filter (fun x => x.val.card = high) := by
    ext x
    have hx := x.property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : Slice m low high => x.val.card = low),
    he, hs low (Or.inl rfl), hs high (Or.inr rfl)]

private theorem slice_mgf_sum {m low high : ℕ} (hm : 0 < m) (hl : low < high)
    (hu : high ≤ m) (u : Fin m → ℝ) :
    (∑ x : Slice m low high, Real.exp (∑ j, u j * centered x.val.card x.val j)) ≤
      (Fintype.card (Slice m low high) : ℝ) * Real.exp ((∑ j, u j ^ 2) / 4) := by
  have hcard : (Fintype.card (Slice m low high) : ℝ) = (m.choose low : ℝ) + m.choose high := by
    simpa using slice_sum (m := m) hl (fun _ => (1 : ℝ))
  rw [slice_sum hl (fun x => Real.exp (∑ j, u j * centered x.card x j)), hcard, add_mul]
  apply add_le_add
  · have hk : low ≤ m := hl.le.trans hu
    have hp : (0 : ℝ) < m.choose low := by exact_mod_cast Nat.choose_pos hk
    have h := (div_le_iff₀ hp).mp (mean_exp_centered hm hk u)
    rw [mul_comm (m.choose low : ℝ)]
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro x hx
    rw [(Finset.mem_powersetCard.mp hx).2]
  · have hp : (0 : ℝ) < m.choose high := by exact_mod_cast Nat.choose_pos hu
    have h := (div_le_iff₀ hp).mp (mean_exp_centered hm hu u)
    rw [mul_comm (m.choose high : ℝ)]
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro x hx
    rw [(Finset.mem_powersetCard.mp hx).2]

/-- Uniform expectation on the complete product of admissible rows. -/
noncomputable def inputMean {blocks m low high : ℕ} (f : Input blocks m low high → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (Input blocks m low high)

/-- Arbitrary centered row linear forms tensorize under the actual hard
input law, before imposing the spectral promise. -/
theorem input_exp_centered {blocks m low high : ℕ} [Nonempty (Input blocks m low high)]
    (hm : 0 < m) (hl : low < high) (hu : high ≤ m) (u : Index blocks m → Fin m → ℝ) :
    inputMean (fun x : Input blocks m low high =>
      Real.exp (∑ r, ∑ j, u r j * centered (x r).val.card (x r).val j)) ≤
      Real.exp ((∑ r, ∑ j, (u r j) ^ 2) / 4) := by
  let I := Index blocks m
  let S := Slice m low high
  let f (r : I) (s : S) := Real.exp (∑ j, u r j * centered s.val.card s.val j)
  have hp : (0 : ℝ) < Fintype.card (Input blocks m low high) := by exact_mod_cast Fintype.card_pos
  unfold inputMean
  apply (div_le_iff₀ hp).2
  have hprod (x : Input blocks m low high) :
      Real.exp (∑ r, ∑ j, u r j * centered (x r).val.card (x r).val j) = ∏ r : I, f r (x r) :=
    Real.exp_sum _ _
  simp_rw [hprod]
  have hleft : (∑ x : Input blocks m low high, ∏ r : I, f r (x r)) = ∏ r : I, ∑ s : S, f r s :=
    (Fintype.prod_sum f).symm
  change (∑ x : Input blocks m low high, ∏ r : I, f r (x r)) ≤ _
  rw [hleft]
  calc
    _ ≤ ∏ r : I, (Fintype.card S : ℝ) * Real.exp ((∑ j, (u r j) ^ 2) / 4) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
        (fun r _ => slice_mgf_sum hm hl hu (u r))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, mul_comm]
      have he : (∑ r : I, (∑ j, (u r j) ^ 2) / 4) = (∑ r : I, ∑ j, (u r j) ^ 2) / 4 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [he]
      simp [I, S]

/-- The centered sign matrix of the given block, at the weight of its own
row rather than the unconditional marginal of the mixture. -/
noncomputable def centeredEntry {blocks m low high : ℕ} (x : Input blocks m low high)
    (b : Fin blocks) (i j : Fin m) : ℝ :=
  2 * centered (x (b, i)).val.card (x (b, i)).val j

/-- The scalar readout of the actual centered block in directions `y` and `z`. -/
noncomputable def bilinear {blocks m low high : ℕ} (x : Input blocks m low high)
    (b : Fin blocks) (y z : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, y i * centeredEntry x b i j * z j

/-- A unit pair of directions sees a centered sub-Gaussian statistic on
the complete hard-input law, regardless of all other rows and blocks. -/
theorem bilinear_mgf {blocks m low high : ℕ} [Nonempty (Input blocks m low high)]
    (hm : 0 < m) (hl : low < high) (hu : high ≤ m) (b : Fin blocks) (y z : Fin m → ℝ)
    (hy : ∑ i, y i ^ 2 = 1) (hz : ∑ j, z j ^ 2 = 1) (t : ℝ) :
    inputMean (fun x : Input blocks m low high => Real.exp (t * bilinear x b y z)) ≤
      Real.exp (t ^ 2) := by
  let u (r : Index blocks m) (j : Fin m) := if r.1 = b then 2 * t * y r.2 * z j else 0
  have hlinear (x : Input blocks m low high) :
      (∑ r, ∑ j, u r j * centered (x r).val.card (x r).val j) = t * bilinear x b y z := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single b]
    · simp only [u, ite_true, bilinear, centeredEntry, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · intro c hc
      simp [u, hc]
  have hsquare : (∑ r, ∑ j, (u r j) ^ 2) / 4 = t ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single b]
    · simp only [u, ite_true, mul_pow, ← Finset.mul_sum, hz, mul_one]
      rw [hy]
      ring
    · intro c hc
      simp [u, hc]
  simpa only [hlinear, hsquare] using input_exp_centered hm hl hu u

private theorem tilted_count {X : Type} [Fintype X]
    (f : X → ℝ) (t a K : ℝ) (ht : 0 ≤ t)
    (hmgf : (∑ x, Real.exp (t * f x)) / Fintype.card X ≤ K) :
    ((univ.filter (fun x => a ≤ f x)).card : ℝ) / Fintype.card X ≤ K / Real.exp (t * a) := by
  apply (le_div_iff₀ (Real.exp_pos _)).2
  rw [div_mul_eq_mul_div]
  apply le_trans _ hmgf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ x ∈ univ.filter (fun x => a ≤ f x), Real.exp (t * f x) :=
      Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Real.exp_nonneg _

/-- A fixed unit pair sees a two-sided centered tail of `2 exp (-9m)` at
deviation `6√m`. The count is over the original hard input space. -/
theorem bilinear_tail {blocks m low high : ℕ} [Nonempty (Input blocks m low high)]
    (hm : 0 < m) (hl : low < high) (hu : high ≤ m) (b : Fin blocks) (y z : Fin m → ℝ)
    (hy : ∑ i, y i ^ 2 = 1) (hz : ∑ j, z j ^ 2 = 1) :
    ((univ.filter fun x : Input blocks m low high => 6 * Real.sqrt m ≤ |bilinear x b y z|).card : ℝ) ≤
      (Fintype.card (Input blocks m low high) : ℝ) * (2 * Real.exp (-9 * m)) := by
  let X := Input blocks m low high
  let f (x : X) := bilinear x b y z
  let a := 6 * Real.sqrt m
  let t := 3 * Real.sqrt m
  have ht : 0 ≤ t := by positivity
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hrate : Real.exp (t ^ 2) / Real.exp (t * a) = Real.exp (-9 * m) := by
    rw [← Real.exp_sub]
    congr 1
    have h := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    dsimp [t, a]
    nlinarith
  have hp := tilted_count f t a (Real.exp (t ^ 2)) ht (bilinear_mgf hm hl hu b y z hy hz t)
  have hn := tilted_count (fun x => -f x) t a (Real.exp (t ^ 2)) ht (by
    have h := bilinear_mgf hm hl hu b y z hy hz (-t)
    simpa only [inputMean, f, mul_neg, neg_mul, neg_sq] using h)
  rw [hrate] at hp hn
  have hc := (div_le_iff₀ hcard).mp hp
  have hd := (div_le_iff₀ hcard).mp hn
  have he : (univ.filter (fun x : X => a ≤ |f x|)).card ≤
      (univ.filter (fun x : X => a ≤ f x)).card + (univ.filter (fun x : X => a ≤ -f x)).card := by
    apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    refine Finset.mem_union.mpr ?_
    rcases le_abs.mp h with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have he' : (((univ.filter (fun x : X => a ≤ |f x|)).card : ℕ) : ℝ) ≤
      (((univ.filter (fun x : X => a ≤ f x)).card : ℕ) : ℝ) +
        ((univ.filter (fun x : X => a ≤ -f x)).card : ℕ) := by
    exact_mod_cast he
  change _ ≤ (Fintype.card X : ℝ) * _
  linarith only [he', hc, hd]

end ExplicitQLS.FixedWeightBlock
