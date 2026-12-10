import QuantumAlgorithmResearch.NonlinearFourierBaxter.CircleSeries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators
open Finset

namespace L19

noncomputable section

/-- The real signs used for the polynomial coefficients, as complex scalars. -/
def polynomialSign {m : ℕ} (e : Fin m → Bool) (j : Fin m) : ℂ :=
  if e j then 1 else -1

private theorem norm_polynomialSign {m : ℕ} (e : Fin m → Bool) (j : Fin m) :
    ‖polynomialSign e j‖ = 1 := by
  cases h : e j <;> simp [polynomialSign, h]

private def signFlip {m : ℕ} (j : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  (show Function.Involutive (fun e : Fin m → Bool => Function.update e j (!(e j))) from by
    intro e
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Function.update_of_ne hk]).toPerm

private theorem signFlip_apply {m : ℕ} (e : Fin m → Bool) (j k : Fin m) :
    polynomialSign (signFlip j e) k =
      (if k = j then (-1 : ℂ) else 1) * polynomialSign e k := by
  by_cases hk : k = j
  · subst k
    cases h : e j <;> simp [polynomialSign, signFlip, h]
  · simp [polynomialSign, signFlip, hk]

private noncomputable def countLabel {I : Type*} [Fintype I] {m : ℕ}
    (word : I → Fin m) (j : Fin m) : ℕ :=
  (univ.filter fun i => word i = j).card

private theorem odd_word_cancels {I : Type*} [Fintype I] {m : ℕ}
    (x : I → Fin m → ℂ) (word : I → Fin m) (j : Fin m)
    (hodd : ¬ Even (countLabel word j)) :
    (∑ e : Fin m → Bool, ∏ i, polynomialSign e (word i) * x i (word i)) = 0 := by
  classical
  let F (e : Fin m → Bool) := ∏ i, polynomialSign e (word i) * x i (word i)
  have hflip (e : Fin m → Bool) : F (signFlip j e) = -F e := by
    have h (i : I) : polynomialSign (signFlip j e) (word i) * x i (word i) =
        (if word i = j then (-1 : ℂ) else 1) * (polynomialSign e (word i) * x i (word i)) := by
      rw [signFlip_apply, mul_assoc]
    simp_rw [F, h, prod_mul_distrib]
    rw [← Finset.prod_filter, prod_const]
    have hO : Odd (countLabel word j) := Nat.not_even_iff_odd.mp hodd
    rw [show ((univ : Finset I).filter fun i => word i = j).card = countLabel word j from rfl,
      hO.neg_one_pow, neg_one_mul]
  have h := (signFlip j).sum_comp F
  simp_rw [hflip, sum_neg_distrib] at h
  change (∑ e, F e) = 0
  linear_combination (-1 / 2 : ℂ) * h

private theorem good_word_support_card {I : Type*} [Fintype I] {m q : ℕ}
    (hI : Fintype.card I = 2 * q) (word : I → Fin m)
    (hg : ∀ j, Even (countLabel word j)) :
    ((univ : Finset I).image word).card ≤ q := by
  classical
  let S := (univ : Finset I).image word
  have hsum : (∑ j ∈ S, countLabel word j) = 2 * q := by
    change (∑ j ∈ (univ : Finset I).image word,
      ((univ : Finset I).filter fun i => word i = j).card) = _
    rw [← card_eq_sum_card_image word (univ : Finset I)]
    exact hI
  have htwo (j : Fin m) (hj : j ∈ S) : 2 ≤ countLabel word j := by
    obtain ⟨i, _, hi⟩ := mem_image.mp hj
    have hp : 0 < countLabel word j := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨k, hk⟩ := hg j
    omega
  have hle : (∑ _ ∈ S, 2) ≤ 2 * q := (sum_le_sum htwo).trans_eq hsum
  have hle' : 2 * S.card ≤ 2 * q := by simpa [Nat.mul_comm] using hle
  exact Nat.le_of_mul_le_mul_left hle' (by decide)

private theorem good_word_card {I : Type*} [Fintype I] [DecidableEq I] {m q : ℕ}
    (hm : 0 < m) (hI : Fintype.card I = 2 * q) :
    ((univ : Finset (I → Fin m)).filter fun word => ∀ j, Even (countLabel word j)).card ≤
      q ^ (2 * q) * m ^ q := by
  classical
  let g : (I → Fin q) × (Fin q → Fin m) → (I → Fin m) := fun a i => a.2 (a.1 i)
  have hsub : ((univ : Finset (I → Fin m)).filter fun word => ∀ j, Even (countLabel word j))
      ⊆ univ.image g := by
    intro word hw
    let S := (univ : Finset I).image word
    have hS := good_word_support_card hI word (mem_filter.mp hw).2
    let η : S ↪ Fin q := S.equivFin.toEmbedding.trans (Fin.castLEEmb hS)
    let D : Fin q → Fin m := fun k =>
      if h : ∃ a : S, η a = k then (Classical.choose h : S).val else ⟨0, hm⟩
    let a (i : I) : S := ⟨word i, mem_image_of_mem _ (mem_univ i)⟩
    have hD (b : S) : D (η b) = b.val := by
      have h : ∃ c : S, η c = η b := ⟨b, rfl⟩
      have he := η.injective (Classical.choose_spec h)
      simpa only [D, dite_eq_left h] using congrArg Subtype.val he
    exact mem_image.mpr ⟨(fun i => η (a i), D), mem_univ _, funext fun i => hD (a i)⟩
  refine (card_le_card hsub).trans (card_image_le.trans_eq ?_)
  simp [Fintype.card_pi, hI]

private theorem signed_tensor_bound {I : Type*} [Fintype I] [DecidableEq I] {m q : ℕ}
    (hm : 0 < m) (hI : Fintype.card I = 2 * q) (x : I → Fin m → ℂ)
    (hx : ∀ i j, ‖x i j‖ = 1) :
    ‖∑ e : Fin m → Bool, ∏ i, ∑ j, polynomialSign e j * x i j‖ ≤
      (Fintype.card (Fin m → Bool) : ℝ) * ((m : ℝ) ^ q * (q : ℝ) ^ (2 * q)) := by
  classical
  let G := (univ : Finset (I → Fin m)).filter fun word => ∀ j, Even (countLabel word j)
  let F (word : I → Fin m) := ∑ e : Fin m → Bool, ∏ i, polynomialSign e (word i) * x i (word i)
  have he : (∑ e : Fin m → Bool, ∏ i, ∑ j, polynomialSign e j * x i j) = ∑ word ∈ G, F word := by
    simp_rw [Fintype.prod_sum]
    rw [sum_comm]
    symm
    apply sum_subset (filter_subset _ _)
    intro word hw hn
    have h' : ¬ ∀ j, Even (countLabel word j) := fun he => hn (mem_filter.mpr ⟨hw, he⟩)
    obtain ⟨j, hj⟩ := not_forall.mp h'
    exact odd_word_cancels x word j hj
  rw [he]
  have hb (word : I → Fin m) : ‖F word‖ ≤ Fintype.card (Fin m → Bool) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_prod, norm_polynomialSign, hx]
  calc
    _ ≤ ∑ word ∈ G, ‖F word‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ G, (Fintype.card (Fin m → Bool) : ℝ) := sum_le_sum fun word _ => hb word
    _ = (G.card : ℝ) * (Fintype.card (Fin m → Bool) : ℝ) := by simp
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm]
      exact_mod_cast good_word_card (I := I) hm hI

/-- The (2q)-th moment averaged over sign choices is controlled by the
number of words having even multiplicity in every label. -/
theorem finite_sign_moment (m q : ℕ) (hm : 0 < m) (z : Fin m → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    (∑ e : Fin m → Bool, ‖∑ j, polynomialSign e j * z j‖ ^ (2 * q)) ≤
      (Fintype.card (Fin m → Bool) : ℝ) * ((m : ℝ) ^ q * (q : ℝ) ^ (2 * q)) := by
  classical
  let x : (Fin q ⊕ Fin q) → Fin m → ℂ := Sum.elim (fun _ j => z j) (fun _ j => star (z j))
  have hx (i : Fin q ⊕ Fin q) (j : Fin m) : ‖x i j‖ = 1 := by cases i <;> simp [x, hz]
  have h := signed_tensor_bound hm (show Fintype.card (Fin q ⊕ Fin q) = 2 * q by simp; omega) x hx
  have he (e : Fin m → Bool) : (∏ i, ∑ j, polynomialSign e j * x i j) =
      ((‖∑ j, polynomialSign e j * z j‖ ^ (2 * q) : ℝ) : ℂ) := by
    rw [Fintype.prod_sum_type]
    simp only [x, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin]
    have hs (j : Fin m) : star (polynomialSign e j) = polynomialSign e j := by
      cases h : e j <;> simp [polynomialSign, h]
    let v : ℂ := ∑ j, polynomialSign e j * z j
    have hconj : (∑ j, polynomialSign e j * star (z j)) = star v := by
      simp [v, star_sum, star_mul, hs, mul_comm]
    change v ^ q * _ = _
    rw [hconj, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, ← pow_mul]
  simp_rw [he] at h
  have hnn : 0 ≤ ∑ e : Fin m → Bool, ‖∑ j, polynomialSign e j * z j‖ ^ (2 * q) :=
    sum_nonneg fun _ _ => by positivity
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at h
  exact h

/-- If a grid has fewer than (4^q) points, one choice of signs controls
all grid values at once. -/
theorem exists_signs_on_grid {G : Type*} [Fintype G] (m q : ℕ)
    (hm : 0 < m) (hq : 0 < q) (z : G → Fin m → ℂ)
    (hz : ∀ g j, ‖z g j‖ = 1) (hG : Fintype.card G < 4 ^ q) :
    ∃ e : Fin m → Bool, ∀ g, ‖∑ j, polynomialSign e j * z g j‖ <
      2 * Real.sqrt (m : ℝ) * q := by
  classical
  let T : ℝ := 2 * Real.sqrt (m : ℝ) * q
  have hT : 0 < T := by dsimp [T]; positivity
  by_contra hn
  push Not at hn
  let f (e : Fin m → Bool) (g : G) : ℝ :=
    ‖∑ j, polynomialSign e j * z g j‖ ^ (2 * q)
  have hsum (e : Fin m → Bool) : T ^ (2 * q) ≤ ∑ g, f e g := by
    obtain ⟨g, hg⟩ := hn e
    have h1 : T ^ (2 * q) ≤ f e g := pow_le_pow_left₀ hT.le hg _
    have h2 : f e g ≤ ∑ i, f e i :=
      single_le_sum (f := f e) (fun i _ => by dsimp [f]; positivity) (mem_univ g)
    exact h1.trans h2
  have hc := sum_le_sum (fun e (_ : e ∈ (univ : Finset (Fin m → Bool))) => hsum e)
  rw [sum_comm] at hc
  have hu := sum_le_sum (fun g (_ : g ∈ (univ : Finset G)) => finite_sign_moment m q hm (z g) (hz g))
  have htotal := hc.trans hu
  simp only [sum_const, card_univ, nsmul_eq_mul] at htotal
  have he : T ^ (2 * q) = (4 : ℝ) ^ q * ((m : ℝ) ^ q * (q : ℝ) ^ (2 * q)) := by
    dsimp [T]
    rw [mul_pow, mul_pow, pow_mul (2 : ℝ), pow_mul (Real.sqrt (m : ℝ)), Real.sq_sqrt (by positivity)]
    norm_num
    ring
  rw [he] at htotal
  have hm' : 0 < (m : ℝ) ^ q * (q : ℝ) ^ (2 * q) := by positivity
  have hc' : 0 < (Fintype.card (Fin m → Bool) : ℝ) := by positivity
  have hg' : (Fintype.card G : ℝ) < (4 : ℝ) ^ q := by exact_mod_cast hG
  have hf := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hg' hc') hm'
  ring_nf at htotal hf
  linarith

end

end L19
