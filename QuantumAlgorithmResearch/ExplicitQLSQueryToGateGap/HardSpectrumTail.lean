module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.FixedWeightBlock
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Qatlib.Foundations.MatrixGeometry.SphereNets.Packing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Spectral concentration of the explicit hard family from the actual
fixed-weight product law.
-/

@[expose] public section

open Finset
open scoped Classical RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.HardSpectrumTail

open SparseHardFamily FixedWeightBlock

/-- The real Euclidean column space of one square block. -/
abbrev BlockVector (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The Euclidean operator represented by the centered sign block. -/
noncomputable def centeredOp {blocks m low high : ℕ} (x : Input blocks m low high)
    (b : Fin blocks) : BlockVector m →L[ℝ] BlockVector m :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).toFun (centeredEntry x b)

private theorem centeredOp_entry {blocks m low high : ℕ} (x : Input blocks m low high)
    (b : Fin blocks) (z : BlockVector m) (i : Fin m) :
    centeredOp x b z i = ∑ j, centeredEntry x b i j * z j :=
  rfl

/-- The form bounded by the row moment calculation is the real inner
product of the Euclidean operator, on precisely the same sign data. -/
theorem centeredOp_inner {blocks m low high : ℕ} (x : Input blocks m low high)
    (b : Fin blocks) (y z : BlockVector m) :
    ⟪centeredOp x b z, y⟫ = bilinear x b (fun i => y i) (fun i => z i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, centeredOp_entry, Finset.mul_sum, bilinear]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem opNorm_le_of_net {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (s : Finset E) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ y ∈ s, ‖y‖ = 1) (hcover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1 / 4)
    (hnet : ∀ x ∈ s, ∀ y ∈ s, |⟪T x, y⟫| ≤ C) :
    ‖T‖ ≤ 2 * C := by
  have hnorm : ‖T‖ ≤ C + ‖T‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
    intro x y hx hy
    obtain ⟨p, hp, hxp⟩ := hcover x hx
    obtain ⟨q, hq, hyq⟩ := hcover y hy
    rw [dist_eq_norm] at hxp hyq
    have h₁ : ⟪T (x - p), y⟫ ≤ ‖T‖ * (1 / 4) := by
      calc
        _ ≤ ‖T (x - p)‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ _ := by
          rw [hy, mul_one]
          exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxp (norm_nonneg T))
    have h₂ : ⟪T p, y - q⟫ ≤ ‖T‖ * (1 / 4) := by
      calc
        _ ≤ ‖T p‖ * ‖y - q‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖T‖ * (1 / 4) := mul_le_mul (by simpa only [hs p hp, mul_one] using T.le_opNorm p)
          hyq (norm_nonneg _) (norm_nonneg _)
    have h₃ := (le_abs_self _).trans (hnet p hp q hq)
    have he :
        ⟪T x, y⟫ = ⟪T (x - p), y⟫ + ⟪T p, y - q⟫ + ⟪T p, q⟫ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    change ⟪T x, y⟫ ≤ _
    linarith only [he, h₁, h₂, h₃]
  linarith

private theorem quarter_net (m : ℕ) :
    ∃ s : Finset (BlockVector m), (∀ y ∈ s, ‖y‖ = 1) ∧
      (∀ x : BlockVector m, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1 / 4) ∧ s.card ≤ 9 ^ m := by
  let UnitPoints (s : Finset (BlockVector m)) := ∀ x ∈ s, ‖x‖ = 1
  let Separated (s : Finset (BlockVector m)) :=
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 / 4 < dist x y
  let A := (Finset.range (9 ^ m + 1)).filter
    (fun n => ∃ s : Finset (BlockVector m), s.card = n ∧ UnitPoints s ∧ Separated s)
  have hbnd (s : Finset (BlockVector m)) (hs : UnitPoints s) (hsep : Separated s) : s.card ≤ 9 ^ m := by
    have h := Qatlib.Foundations.MatrixGeometry.SphereNets.Packing.separated_card_bound
      s (1 / 4) (by norm_num) (fun x hx => (hs x hx).le)
      (fun x hx y hy hne => by simpa only [dist_eq_norm] using (hsep x hx y hy hne).le)
    have he : ((1 + (1 / 4 : ℝ) / 2) / ((1 / 4 : ℝ) / 2)) = 9 := by norm_num
    rw [he, finrank_euclideanSpace_fin] at h
    exact_mod_cast h
  have hA : A.Nonempty := ⟨0, by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ∅, rfl, ?_, ?_⟩
    · simp [UnitPoints]
    · simp [Separated]⟩
  obtain ⟨n, hn, hmax⟩ := A.exists_max_image id hA
  obtain ⟨s, hsn, hunit, hsep⟩ := (mem_filter.mp hn).2
  refine ⟨s, hunit, ?_, hbnd s hunit hsep⟩
  intro x hx
  by_contra! hnCov
  have hxs : x ∉ s := by
    intro h
    have hn' := hnCov x h
    rw [dist_self] at hn'
    norm_num at hn'
  have hunit' : UnitPoints (insert x s) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hunit y hy
  have hsep' : Separated (insert x s) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hyx | hy
    · subst y
      rcases mem_insert.mp hz with hzx | hz
      · exact False.elim (hne hzx.symm)
      · exact hnCov z hz
    · rcases mem_insert.mp hz with hzx | hz
      · subst z
        simpa only [dist_comm] using hnCov y hy
      · exact hsep y hy z hz hne
  have hi : (insert x s).card ∈ A := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hbnd _ hunit' hsep')), ⟨_, rfl, hunit', hsep'⟩⟩
  have he := hmax _ hi
  change (insert x s).card ≤ n at he
  rw [card_insert_of_notMem hxs, hsn] at he
  omega

private theorem net_card_exp (m : ℕ) : (9 : ℝ) ^ m * 9 ^ m ≤ Real.exp (5 * m) := by
  have hb : (9 : ℝ) * 9 ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (9 : ℝ) * 9 ≤ (27 / 10) ^ (5 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  rw [← mul_pow, mul_comm (5 : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hb m

/-- The operator norm of the centered block exceeds `12√m` on at most
`2 exp (-4m)` of the full fixed-weight product. -/
theorem centered_spectral_tail {blocks m low high : ℕ} [Nonempty (Input blocks m low high)]
    (hm : 0 < m) (hl : low < high) (hu : high ≤ m) (b : Fin blocks) :
    ((univ.filter (fun x : Input blocks m low high =>
      12 * Real.sqrt m < ‖centeredOp x b‖)).card : ℝ) ≤
      (Fintype.card (Input blocks m low high) : ℝ) * (2 * Real.exp (-4 * m)) := by
  let X := Input blocks m low high
  let C : ℝ := 6 * Real.sqrt m
  obtain ⟨s, hs, hcover, hcount⟩ := quarter_net m
  have hcard : (s.card : ℝ) ≤ (9 : ℝ) ^ m := by exact_mod_cast hcount
  let bad (p : BlockVector m × BlockVector m) : Finset X :=
    univ.filter fun x => C ≤ |⟪centeredOp x b p.1, p.2⟫|
  have hsub : (univ.filter fun x : X => 12 * Real.sqrt m < ‖centeredOp x b‖) ⊆
      (s ×ˢ s).biUnion bad := by
    intro x hx
    by_contra hn
    have h := opNorm_le_of_net (centeredOp x b) s C (by positivity) hs hcover (by
      intro p hp q hq
      by_contra! hbad
      exact hn (mem_biUnion.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩,
        mem_filter.mpr ⟨mem_univ _, hbad.le⟩⟩))
    have hx' := (mem_filter.mp hx).2
    dsimp [C] at h
    linarith
  have hnet (p : BlockVector m × BlockVector m) (hp : p ∈ s ×ˢ s) :
      ((bad p).card : ℝ) ≤ (Fintype.card X : ℝ) * (2 * Real.exp (-9 * m)) := by
    have ha := congrArg (fun x : ℝ => x ^ 2) (hs _ (mem_product.mp hp).2)
    have hb := congrArg (fun x : ℝ => x ^ 2) (hs _ (mem_product.mp hp).1)
    rw [EuclideanSpace.real_norm_sq_eq, one_pow] at ha hb
    simpa only [bad, C, centeredOp_inner] using
      bilinear_tail hm hl hu b (fun i => p.2 i) (fun i => p.1 i) ha hb
  calc
    _ ≤ ∑ p ∈ s ×ˢ s, ((bad p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ (s.card : ℝ) * s.card * ((Fintype.card X : ℝ) * (2 * Real.exp (-9 * m))) := by
      calc
        _ ≤ ∑ _p ∈ s ×ˢ s, (Fintype.card X : ℝ) * (2 * Real.exp (-9 * m)) :=
          Finset.sum_le_sum hnet
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    _ ≤ Real.exp (5 * m) * ((Fintype.card X : ℝ) * (2 * Real.exp (-9 * m))) := by
      have hb := mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (hb.trans (net_card_exp m)) (by positivity)
    _ = _ := by
      rw [show Real.exp (5 * m) * (↑(Fintype.card X) * (2 * Real.exp (-9 * m))) =
          ↑(Fintype.card X) * (2 * (Real.exp (5 * m) * Real.exp (-9 * m))) by ring, ← Real.exp_add]
      congr 3
      ring

private noncomputable def bias {blocks m low high : ℕ} (x : Input blocks m low high)
    (b : Fin blocks) (i : Fin m) : ℝ := 2 * ((x (b, i)).val.card : ℝ) / m - 1

private theorem bias_abs {blocks m low high : ℕ} (x : Input blocks m low high)
    (hm : 0 < m) (hl : low < high) (hs : high + low = m) (b : Fin blocks) (i : Fin m) :
    |bias x b i| = ((high - low : ℕ) : ℝ) / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (m : ℝ) = (high : ℝ) + low := by exact_mod_cast hs.symm
  have hd : (low : ℝ) ≤ high := by exact_mod_cast hl.le
  rw [Nat.cast_sub hl.le]
  rcases (x (b, i)).property with h | h
  · have hb : bias x b i = -((high - (low : ℝ)) / m) := by
      rw [bias, h, ← neg_div]
      apply (eq_div_iff hm').2
      field_simp
      linarith
    rw [hb, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _))]
  · have hb : bias x b i = ((high : ℝ) - low) / m := by
      rw [bias, h]
      apply (eq_div_iff hm').2
      field_simp
      linarith
    rw [hb, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _))]

private theorem bias_sq_norm {blocks m low high : ℕ} (x : Input blocks m low high)
    (hm : 0 < m) (hl : low < high) (hs : high + low = m)
    (hgap : ((high - low : ℕ) : ℝ) ≤ Real.sqrt m) (b : Fin blocks) :
    ‖(WithLp.toLp 2 (bias x b) : BlockVector m)‖ ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  have hsq (i : Fin m) : (bias x b i) ^ 2 ≤ (Real.sqrt m / m) ^ 2 := by
    rw [← sq_abs, bias_abs x hm hl hs]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hgap hm'.le) _
  change (∑ i, (bias x b i) ^ 2) ≤ 1
  calc
    _ ≤ ∑ _i : Fin m, (Real.sqrt m / m) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
    _ = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        div_pow, Real.sq_sqrt hm'.le]
      field_simp

private theorem sum_entries_bound {m : ℕ} (u : Fin m → ℝ) :
    |∑ i, u i| ≤ Real.sqrt m * ‖(WithLp.toLp 2 u : BlockVector m)‖ := by
  let ones : BlockVector m := WithLp.toLp 2 (fun _ => 1)
  let z : BlockVector m := WithLp.toLp 2 u
  have hone : ‖ones‖ = Real.sqrt m := by
    rw [EuclideanSpace.norm_eq]
    simp [ones]
  have he : ⟪ones, z⟫ = ∑ i, u i := by
    simp [ones, z, EuclideanSpace.inner_toLp_toLp, dotProduct]
  rw [← he, ← hone]
  exact abs_real_inner_le_norm _ _

/-- Removing the centering term costs at most `√m` in norm, using the
complementary slice weights and the admissible gap. Rescaling gives the
`13γ` bound for the actual sign block. -/
theorem signBlock_norm_of_centered {blocks m low high : ℕ} (x : Input blocks m low high)
    (hm : 0 < m) (hl : low < high) (hs : high + low = m)
    (hgap : ((high - low : ℕ) : ℝ) ≤ Real.sqrt m) (b : Fin blocks)
    (γ : ℝ) (hγ : 0 ≤ γ) (hc : ‖centeredOp x b‖ ≤ 12 * Real.sqrt m) (u : Fin m → ℝ) :
    (∑ i, (HardReadout.mulWithinBlock x γ b u i) ^ 2) ≤ (13 * γ) ^ 2 * ∑ i, (u i) ^ 2 := by
  let T := centeredOp x b
  let z : BlockVector m := WithLp.toLp 2 u
  let v : BlockVector m := WithLp.toLp 2 (bias x b)
  let w : BlockVector m := WithLp.toLp 2 (HardReadout.mulWithinBlock x γ b u)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hroot := Real.sqrt_pos.mpr hm'
  have hentry (i j : Fin m) :
      signBlock x γ (b, i) (b, j) = (γ / Real.sqrt m) * (centeredEntry x b i j + bias x b i) := by
    by_cases h : j ∈ (x (b, i)).val
    all_goals
      simp only [signBlock, ite_true, signBit, h, decide_true, decide_false,
        Bool.false_eq_true, ite_false, centeredEntry, FixedWeightMoments.centered, bias]
      ring
  have hform : w = (γ / Real.sqrt m) • (T z + (∑ j, u j) • v) := by
    ext i
    simp only [w, T, z, v, HardReadout.mulWithinBlock, hentry, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, centeredOp_entry]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb : ‖(∑ j, u j) • v‖ ≤ Real.sqrt m * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |∑ j, u j| * 1 := mul_le_mul_of_nonneg_left (bias_sq_norm x hm hl hs hgap b) (abs_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using sum_entries_bound u
  have hz : ‖T z‖ ≤ 12 * Real.sqrt m * ‖z‖ :=
    (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hw : ‖w‖ ≤ 13 * γ * ‖z‖ := by
    rw [hform, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ γ / Real.sqrt m * (‖T z‖ + ‖(∑ j, u j) • v‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ γ / Real.sqrt m * (12 * Real.sqrt m * ‖z‖ + Real.sqrt m * ‖z‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hz hb) (by positivity)
      _ = _ := by field_simp; ring
  have h := pow_le_pow_left₀ (norm_nonneg w) hw 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
  exact h

/-- The probability that a specific actual block violates the squared
`13γ` norm bound, counted on all hard inputs. -/
theorem signBlock_tail {blocks m low high : ℕ} [Nonempty (Input blocks m low high)]
    (hm : 0 < m) (hl : low < high) (hs : high + low = m)
    (hgap : ((high - low : ℕ) : ℝ) ≤ Real.sqrt m) (b : Fin blocks) (γ : ℝ) (hγ : 0 ≤ γ) :
    ((univ.filter (fun x : Input blocks m low high => ∃ u : Fin m → ℝ,
      (13 * γ) ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (HardReadout.mulWithinBlock x γ b u i) ^ 2)).card : ℝ) ≤
      (Fintype.card (Input blocks m low high) : ℝ) * (2 * Real.exp (-4 * m)) := by
  have hsub : (univ.filter (fun x : Input blocks m low high => ∃ u : Fin m → ℝ,
      (13 * γ) ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (HardReadout.mulWithinBlock x γ b u i) ^ 2)) ⊆
      univ.filter (fun x => 12 * Real.sqrt m < ‖centeredOp x b‖) := by
    intro x hx
    obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! hc
    exact hu.not_ge (signBlock_norm_of_centered x hm hl hs hgap b γ hγ hc u)
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
    (centered_spectral_tail hm hl (by omega) b)

/-- The analytic size inequality in the hard family implies the
cardinality tail budget used by the original matrix-query consumer. -/
theorem signBlock_tail_budget {blocks m low high : ℕ} [Nonempty (Input blocks m low high)]
    (hm : 0 < m) (hl : low < high) (hs : high + low = m)
    (hgap : ((high - low : ℕ) : ℝ) ≤ Real.sqrt m) (γ : ℝ) (hγ : 0 ≤ γ)
    (hsize : 2 * (blocks : ℝ) * Real.exp (-4 * (m : ℝ)) ≤ 1 / 64) :
    64 * (∑ b : Fin blocks, (univ.filter (fun x : Input blocks m low high => ∃ u : Fin m → ℝ,
      (13 * γ) ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (HardReadout.mulWithinBlock x γ b u i) ^ 2)).card) ≤
      Fintype.card (Input blocks m low high) := by
  let X := Input blocks m low high
  let bad (b : Fin blocks) := univ.filter (fun x : X => ∃ u : Fin m → ℝ,
    (13 * γ) ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (HardReadout.mulWithinBlock x γ b u i) ^ 2)
  have hsum :
      (∑ b : Fin blocks, ((bad b).card : ℝ)) ≤ (Fintype.card X : ℝ) / 64 := by
    calc
      _ ≤ ∑ _b : Fin blocks, (Fintype.card X : ℝ) * (2 * Real.exp (-4 * m)) :=
        Finset.sum_le_sum fun b _ => signBlock_tail hm hl hs hgap b γ hγ
      _ = (Fintype.card X : ℝ) * (2 * blocks * Real.exp (-4 * m)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)
  have hc : (64 : ℝ) * ∑ b : Fin blocks, ((bad b).card : ℝ) ≤ Fintype.card X := by linarith
  exact_mod_cast hc

end ExplicitQLS.HardSpectrumTail
