module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.CartesianHardGraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!

Conversion of relative-error solution success on the spectral promise into
mean Born sign error on the entire fixed-weight product.
-/

@[expose] public section

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.HardReadout

open SparseHardFamily CartesianHardGraph QueryProgress

/-- Squared Euclidean norm on both halves of the original explicit vector. -/
def sqNorm {R : Type} [Fintype R] (v : (R → ℝ) × (R → ℝ)) : ℝ :=
  (∑ i, (v.1 i) ^ 2) + ∑ i, (v.2 i) ^ 2

/-- The full singular-value promise, in squared Euclidean norm. -/
def spectrum {R : Type} [Fintype R] (a c : ℝ) (E : R → R → ℝ) : Prop :=
  ∀ v : (R → ℝ) × (R → ℝ),
    c ^ 2 * sqNorm v ≤ sqNorm (triangularAction a E v) ∧
      sqNorm (triangularAction a E v) ≤ sqNorm v

private def euclidean {R : Type} (v : (R → ℝ) × (R → ℝ)) :
    EuclideanSpace ℝ (R ⊕ R) :=
  WithLp.toLp 2 (Sum.elim v.1 v.2)

private theorem euclidean_norm_sq {R : Type} [Fintype R] (v : (R → ℝ) × (R → ℝ)) :
    ‖euclidean v‖ ^ 2 = sqNorm v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [euclidean, sqNorm, Fintype.sum_sum_type]

/-- The operator norm of the off-diagonal part bounds the spectral
perturbation of the scaled identity on the full triangular system. -/
theorem spectrum_of_offDiagonal_bound {R : Type} [Fintype R]
    (a c t : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hlo : c ≤ a * (1 - t)) (hhi : a * (1 + t) ≤ 1) (E : R → R → ℝ)
    (hE : ∀ u : R → ℝ, (∑ i, (blockMul E u i) ^ 2) ≤ t ^ 2 * ∑ i, (u i) ^ 2) :
    spectrum a c E := by
  intro v
  let w := euclidean v
  let e := euclidean (blockMul E v.2, fun _ => 0)
  have he : ‖e‖ ≤ t * ‖w‖ := by
    have hb : ‖e‖ ^ 2 ≤ (t * ‖w‖) ^ 2 := by
      rw [mul_pow]
      simp only [w, e, euclidean_norm_sq, sqNorm, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, add_zero]
      exact (hE v.2).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg e) (mul_nonneg ht (norm_nonneg w))).1 hb
  have hform : euclidean (triangularAction a E v) = a • (w + e) := by
    ext i
    cases i <;> simp [w, e, euclidean, triangularAction, mul_add]
  have ham : ‖euclidean (triangularAction a E v)‖ = a * ‖w + e‖ := by
    rw [hform, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have hupper : ‖euclidean (triangularAction a E v)‖ ≤ ‖w‖ := by
    rw [ham]
    calc
      _ ≤ a * (‖w‖ + ‖e‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) ha
      _ ≤ a * (‖w‖ + t * ‖w‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl he) ha
      _ = (a * (1 + t)) * ‖w‖ := by ring
      _ ≤ ‖w‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hhi (norm_nonneg w)
  have hlower : c * ‖w‖ ≤ ‖euclidean (triangularAction a E v)‖ := by
    have hrev := norm_sub_norm_le w (w + e)
    rw [show w - (w + e) = -e by abel, norm_neg] at hrev
    rw [ham]
    calc
      _ ≤ (a * (1 - t)) * ‖w‖ := mul_le_mul_of_nonneg_right hlo (norm_nonneg w)
      _ = a * (‖w‖ - t * ‖w‖) := by ring
      _ ≤ a * ‖w + e‖ := mul_le_mul_of_nonneg_left (by linarith) ha
  have hls := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg w)) hlower 2
  have hus := pow_le_pow_left₀ (norm_nonneg _) hupper 2
  simpa only [mul_pow, w, euclidean_norm_sq] using And.intro hls hus

/-- Multiplication by one square sign block. -/
noncomputable def mulWithinBlock {blocks m low high : ℕ} (x : Input blocks m low high)
    (gamma : ℝ) (b : Fin blocks) (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, signBlock x gamma (b, i) (b, j) * u j

private theorem blockMul_eq_within {blocks m low high : ℕ} (x : Input blocks m low high)
    (gamma : ℝ) (b : Fin blocks) (i : Fin m) (u : Index blocks m → ℝ) :
    blockMul (signBlock x gamma) u (b, i) = mulWithinBlock x gamma b (fun j => u (b, j)) i := by
  rw [blockMul, Fintype.sum_prod_type, Fintype.sum_eq_single b]
  · rfl
  · intro c hbc
    simp [signBlock, Ne.symm hbc]

/-- The parent triangular system meets the spectral promise whenever each
block of the off-diagonal matrix meets the same squared norm bound. -/
theorem spectrum_of_block_bounds {blocks m low high : ℕ} (x : Input blocks m low high)
    (a c gamma t : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hlo : c ≤ a * (1 - t)) (hhi : a * (1 + t) ≤ 1)
    (hblocks : ∀ (b : Fin blocks) (u : Fin m → ℝ),
      (∑ i, (mulWithinBlock x gamma b u i) ^ 2) ≤ t ^ 2 * ∑ i, (u i) ^ 2) :
    spectrum a c (signBlock x gamma) := by
  apply spectrum_of_offDiagonal_bound a c t ha hc ht hlo hhi
  intro u
  simp_rw [Fintype.sum_prod_type, blockMul_eq_within, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  simpa only [Finset.mul_sum] using hblocks b (fun i => u (b, i))

/-- The cardinality tail for the entire hard instance is bounded by the
sum of the cardinality tails for its actual diagonal blocks. The input
space in every summand is the same complete fixed-weight product. -/
theorem spectral_tail_le_block_tails {blocks m low high : ℕ}
    (a c gamma t : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hlo : c ≤ a * (1 - t)) (hhi : a * (1 + t) ≤ 1) :
    (univ.filter fun x : Input blocks m low high => ¬spectrum a c (signBlock x gamma)).card ≤
      ∑ b : Fin blocks, (univ.filter fun x : Input blocks m low high =>
        ∃ u : Fin m → ℝ, t ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (mulWithinBlock x gamma b u i) ^ 2).card := by
  classical
  let bad (b : Fin blocks) := univ.filter fun x : Input blocks m low high =>
    ∃ u : Fin m → ℝ, t ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (mulWithinBlock x gamma b u i) ^ 2
  have hsub : (univ.filter fun x : Input blocks m low high => ¬spectrum a c (signBlock x gamma)) ⊆
      univ.biUnion bad := by
    intro x hx
    by_contra hn
    apply (Finset.mem_filter.mp hx).2
    apply spectrum_of_block_bounds x a c gamma t ha hc ht hlo hhi
    intro b u
    by_contra! hu
    exact hn (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨u, hu⟩⟩⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)

/-- The bottom-block right-hand side has unit Euclidean norm. -/
theorem rhs_sqNorm (blocks m : ℕ) (h : 0 < blocks * m) :
    sqNorm ((fun _ => 0 : Index blocks m → ℝ), bottomRhs blocks m) = 1 := by
  have hr : (0 : ℝ) < (blocks * m : ℕ) := by exact_mod_cast h
  simp only [sqNorm, zero_pow (show (2 : ℕ) ≠ 0 by decide), Finset.sum_const_zero, zero_add,
    bottomRhs, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_pow, Real.sq_sqrt hr.le, mul_inv_cancel₀ hr.ne']

/-- The solver's success predicate concerns the complete vector, including
the bottom half which is unused by the row-label decoder. -/
def succeeds {R : Type} [Fintype R] (ε : ℝ)
    (solution output : (R → ℝ) × (R → ℝ)) : Prop :=
  sqNorm (fun i => output.1 i - solution.1 i, fun i => output.2 i - solution.2 i) ≤
    ε ^ 2 * sqNorm solution

/-- On a spectrally valid input, a successful complete output can misread
only a small fraction of the row labels at the stipulated signal scale. -/
theorem wrong_rows_of_success {blocks m low high : ℕ}
    (x : Input blocks m low high) (a c gamma ε : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < gamma)
    (hn : 0 < blocks * m) (hl : low < high) (hs : high + low = m)
    (hscale : ε ^ 2 ≤ c ^ 2 * (signal blocks m low high a gamma) ^ 2 * (blocks * m : ℕ) / 64)
    (hpromise : spectrum a c (signBlock x gamma))
    (output : (Index blocks m → ℝ) × (Index blocks m → ℝ))
    (hok : succeeds ε (triangularSolution a (signBlock x gamma) (bottomRhs blocks m)) output) :
    ((univ.filter fun r => decide (output.1 r < 0) ≠ highLabel x r).card : ℝ) ≤
      (blocks * m : ℕ) / 64 := by
  let solution := triangularSolution a (signBlock x gamma) (bottomRhs blocks m)
  let s := signal blocks m low high a gamma
  have hs0 : 0 < s := by
    have hgap : 0 < high - low := by omega
    have hm : 0 < m := by omega
    have hg' : (0 : ℝ) < (high - low : ℕ) := by exact_mod_cast hgap
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < (blocks * m : ℕ) := by exact_mod_cast hn
    dsimp [s, signal]
    positivity
  have hnorm := (hpromise solution).1
  rw [show triangularAction a (signBlock x gamma) solution = (fun _ => 0, bottomRhs blocks m) from
    (hard_solution x a gamma ha.ne').1, rhs_sqNorm blocks m hn] at hnorm
  have hnorm' : sqNorm solution ≤ (c ^ 2)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).2
    simpa [mul_comm] using hnorm
  have htop := hard_sign_error x a gamma ha hg.le hl hs output.1
  change (_ : ℝ) * s ^ 2 ≤ ∑ r, (output.1 r - solution.1 r) ^ 2 at htop
  have hsq : (∑ r, (output.1 r - solution.1 r) ^ 2) ≤ ε ^ 2 * sqNorm solution := by
    apply le_trans _ hok
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb : ε ^ 2 * sqNorm solution ≤ s ^ 2 * ((blocks * m : ℕ) / 64) := by
    calc
      _ ≤ ε ^ 2 * (c ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hnorm' (sq_nonneg _)
      _ ≤ (c ^ 2 * s ^ 2 * (blocks * m : ℕ) / 64) * (c ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by field_simp
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs0)).1
  simpa [mul_comm] using htop.trans (hsq.trans hb)

private theorem born_expectation {H : Type} [Fintype H]
    (state : QState H) (hn : Normalized state) (good : H → Prop) (f : H → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ i, f i ≤ R) (hg : ∀ i, good i → f i ≤ R / 64)
    (hp : 2 / 3 ≤ outcomeMass state good) :
    ∑ i, ‖state i‖ ^ 2 * f i ≤ R / 64 + R / 3 := by
  classical
  have hmass := outcomeMass_mem state hn good
  have hbad := outcomeMass_not state hn good
  calc
    _ ≤ ∑ i, if good i then ‖state i‖ ^ 2 * (R / 64) else ‖state i‖ ^ 2 * R := by
      apply Finset.sum_le_sum
      intro i _
      split
      · rename_i hi
        exact mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
    _ = outcomeMass state good * (R / 64) + outcomeMass state (fun i => ¬good i) * R := by
      simp only [outcomeMass, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : good i <;> simp [hi]
    _ ≤ _ := by
      rw [hbad]
      have h₁ := mul_le_mul_of_nonneg_right hmass.2 (show 0 ≤ R / 64 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (show 1 - outcomeMass state good ≤ 1 / 3 by linarith) hR
      linarith

/-- A cardinality bound for the bad-spectrum inputs and relative-error success
on every promised input imply the mean error bound on the original directed
edge distribution, with no conditioning of the query circuit. -/
theorem mean_error_of_spectral_tail {blocks m low high : ℕ}
    [Nonempty (Input blocks m low high)] {H : Type} [Fintype H]
    (hl : low < high) (hs : high + low = m) (hn : 0 < blocks * m)
    (a c gamma ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hg : 0 < gamma)
    (hscale : ε ^ 2 ≤ c ^ 2 * (signal blocks m low high a gamma) ^ 2 * (blocks * m : ℕ) / 64)
    (state : Input blocks m low high → QState H) (hnorm : ∀ x, Normalized (state x))
    (output : H → (Index blocks m → ℝ) × (Index blocks m → ℝ))
    (htail : 64 * (univ.filter (fun x : Input blocks m low high =>
      ¬spectrum a c (signBlock x gamma))).card ≤ Fintype.card (Input blocks m low high))
    (hsolver : ∀ x, spectrum a c (signBlock x gamma) →
      2 / 3 ≤ outcomeMass (state x) (fun i =>
        succeeds ε (triangularSolution a (signBlock x gamma) (bottomRhs blocks m)) (output i))) :
    (∑ q ∈ directedEdges (@edge blocks m low high),
      outcomeMass (state q.1) (wrongAt (fun i => (output i).1) q)) /
      (directedEdges (@edge blocks m low high)).card ≤ 3 / 8 := by
  classical
  let R : ℝ := (blocks * m : ℕ)
  let X := Input blocks m low high
  let bad : Finset X := univ.filter (fun x => ¬spectrum a c (signBlock x gamma))
  let count (x : X) (i : H) : ℝ :=
    (univ.filter fun r => decide ((output i).1 r < 0) ≠ highLabel x r).card
  have hR : 0 < R := by
    change (0 : ℝ) < (blocks * m : ℕ)
    exact_mod_cast hn
  have hcount (x : X) (i : H) : count x i ≤ R := by
    dsimp [count, R]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have hpoint (x : X) :
      (∑ i, ‖state x i‖ ^ 2 * count x i) ≤ R / 64 + R / 3 + if x ∈ bad then R else 0 := by
    by_cases hgx : spectrum a c (signBlock x gamma)
    · have h := born_expectation (state x) (hnorm x) _ (count x) R hR.le (hcount x)
        (fun i hi => wrong_rows_of_success x a c gamma ε ha hc hg hn hl hs hscale hgx (output i) hi)
        (hsolver x hgx)
      simpa [bad, hgx] using h
    · have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset H)) =>
        mul_le_mul_of_nonneg_left (hcount x i) (sq_nonneg (‖state x i‖)))
      rw [← Finset.sum_mul, show (∑ i, ‖state x i‖ ^ 2) = 1 from hnorm x, one_mul] at h
      simpa only [bad, mem_filter, mem_univ, true_and, hgx, not_false_eq_true, ite_true] using
        h.trans (by linarith : R ≤ R / 64 + R / 3 + R)
  have ht : (bad.card : ℝ) ≤ (Fintype.card X : ℝ) / 64 := by
    have h : 64 * (bad.card : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast htail
    linarith
  have hwork :
      (∑ x : X, ∑ i, ‖state x i‖ ^ 2 * count x i) ≤ 3 / 8 * (Fintype.card X : ℝ) * R := by
    calc
      _ ≤ ∑ x : X, ((R / 64 + R / 3) + if x ∈ bad then R else 0) :=
        Finset.sum_le_sum (fun x _ => hpoint x)
      _ = (Fintype.card X : ℝ) * (R / 64 + R / 3) + (bad.card : ℝ) * R := by
        have he : univ.filter (fun x => x ∈ bad) = bad := by
          ext x
          simp
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right ht hR.le
        have hc0 : 0 ≤ (Fintype.card X : ℝ) * R := by positivity
        nlinarith only [h, hc0]
  have hd : (0 : ℝ) < Nat.choose high (high - low) := by
    exact_mod_cast Nat.choose_pos (show high - low ≤ high by omega)
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [edge_error_sum hl hs, edge_card hl hs]
  rw [Nat.cast_mul, Nat.cast_mul]
  apply (div_le_iff₀ (show 0 < (Fintype.card X : ℝ) * R *
      (Nat.choose high (high - low) : ℝ) by positivity)).2
  simp_rw [row_error_sum_eq_expected_count]
  simpa [count, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hwork hd.le

end ExplicitQLS.HardReadout
