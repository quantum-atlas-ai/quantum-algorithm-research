import QuantumAlgorithmResearch.NonlinearFourierBaxter.Mass
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Paths

open scoped BigOperators
open Finset

namespace L19

noncomputable section

def inputMass (w : Weight) (r : ℤ → ℂ) (n : ℤ) : ℝ := ‖r n‖ * w.value n

def inputTail (w : Weight) (r : ℤ → ℂ) (D : ℝ) : ℝ :=
  ∑' n : ℤ, restrict (D < ((|n| : ℤ) : ℝ)) (inputMass w r n)

def outputMass (w : Weight) (x : ℤ → ℂ) (P : ℤ → Prop) (n : ℤ) : ℝ :=
  restrict (P n) (‖x n‖ * w.value n)

def amplitude (r : ℤ → ℂ) {k : ℕ} (t : Word k) : ℂ :=
  ∏ i : Fin (2 * k + 1), if i.val % 2 = 0 then r (t i) else star (r (t i))

theorem norm_amplitude (r : ℤ → ℂ) {k : ℕ} (t : Word k) :
    ‖amplitude r t‖ = ∏ i, ‖r (t i)‖ := by
  unfold amplitude
  rw [norm_prod]
  apply prod_congr rfl
  intro i _
  split <;> simp

theorem inputMass_nonneg (w : Weight) (r : ℤ → ℂ) (n : ℤ) : 0 ≤ inputMass w r n :=
  mul_nonneg (norm_nonneg _) (w.nonneg _)

private theorem amplitude_le (w : Weight) (r : ℤ → ℂ) {k : ℕ} (t : Word k) :
    ‖amplitude r t‖ * w.value (score t) ≤ mass (inputMass w r) t := by
  unfold mass inputMass
  rw [norm_amplitude, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (w.score_le t) (prod_nonneg fun _ _ => norm_nonneg _)

def pathTerm (r : ℤ → ℂ) (k : ℕ) (n : ℤ) (t : Word k) : ℂ := by
  classical
  exact if score t = n ∧ GoodAt t 0 then amplitude r t else 0

/-- The degree-(2k+1) coefficient from the admissible-word expansion. -/
def degreeCoeff (r : ℤ → ℂ) (k : ℕ) (n : ℤ) : ℂ := ∑' t, pathTerm r k n t

/-- The Neumann coefficient evaluated as a sum over projected row/column paths. -/
theorem degreeCoeff_eq_projected_sum (r : ℤ → ℂ) (k : ℕ) (n : ℤ) :
    degreeCoeff r k n = by
      classical
      exact ∑' t : Word k,
        if row t k = n ∧ (∀ h < k, 0 < column t (h + 1)) ∧ (∀ h < k, row t h ≤ n)
        then amplitude r t else 0 := by
  classical
  apply tsum_congr
  intro t
  have hs : score t = row t k := score_eq_prefix t
  by_cases he : row t k = n
  · simp [pathTerm, hs, he, goodAt_zero_iff_projected_paths]
  · simp [pathTerm, hs, he]

private theorem norm_pathTerm_mul (w : Weight) (r : ℤ → ℂ) (k : ℕ) (n : ℤ)
    (t : Word k) :
    ‖pathTerm r k n t‖ * w.value n ≤
      restrict (score t = n ∧ GoodAt t 0) (mass (inputMass w r) t) := by
  classical
  by_cases h : score t = n ∧ GoodAt t 0
  · obtain ⟨he, hg⟩ := h
    subst n
    rw [pathTerm, ite_eq_left ⟨rfl, hg⟩, restrict_of_true ⟨rfl, hg⟩]
    exact amplitude_le w r t
  · simp [pathTerm, h]

private theorem summable_norm_pathTerm (w : Weight) (r : ℤ → ℂ)
    (hr : Summable (inputMass w r)) (k : ℕ) (n : ℤ) :
    Summable fun t : Word k => ‖pathTerm r k n t‖ := by
  have hs := (sum_mass hr (inputMass_nonneg w r) (2 * k + 1)).1
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun t => ?_
  calc
    _ = ‖pathTerm r k n t‖ * 1 := by rw [mul_one]
    _ ≤ ‖pathTerm r k n t‖ * w.value n :=
      mul_le_mul_of_nonneg_left (w.one_le _) (norm_nonneg _)
    _ ≤ _ := norm_pathTerm_mul w r k n t
    _ ≤ _ := restrict_le (mass_nonneg (inputMass_nonneg w r) t)

private theorem sum_buckets {ι β : Type*} (bucket : ι → β) {f : ι → ℝ}
    (hf : Summable f) (hn : ∀ t, 0 ≤ f t) :
    (Summable fun n : β => ∑' t, restrict (bucket t = n) (f t)) ∧
      (∑' n : β, ∑' t, restrict (bucket t = n) (f t)) = ∑' t, f t := by
  classical
  let g : ι × β → ℝ := fun a => restrict (bucket a.1 = a.2) (f a.1)
  have hrow (t : ι) : HasSum (fun n => g (t, n)) (f t) := by
    have h := hasSum_ite_eq (bucket t) (f t)
    exact h.congr fun n => by simp [g, restrict, eq_comm]
  have hg : Summable g :=
    (summable_prod_of_nonneg (fun a => restrict_nonneg (hn a.1))).2
      ⟨fun t => (hrow t).summable, hf.congr fun t => (hrow t).tsum_eq.symm⟩
  let eg := Equiv.prodComm β ι
  have hflip : Summable (g ∘ eg) := eg.summable_iff.mpr hg
  refine ⟨hflip.prod, ?_⟩
  change (∑' n : β, ∑' t : ι, (g ∘ eg) (n, t)) = _
  rw [← hflip.tsum_prod, show (∑' a, (g ∘ eg) a) = ∑' a, g a from eg.tsum_eq g, hg.tsum_prod]
  exact tsum_congr fun t => (hrow t).tsum_eq

/-- General output-window bound before taking the product union bound. -/
theorem degreeCoeff_bound (w : Weight) (r : ℤ → ℂ) (hr : Summable (inputMass w r))
    (k : ℕ) (P : ℤ → Prop) (E : Word k → Prop)
    (hE : ∀ j t, E (rotate j t) ↔ E t) (hP : ∀ t, P (score t) → E t) :
    Summable (outputMass w (degreeCoeff r k) P) ∧
      (∑' n, outputMass w (degreeCoeff r k) P n) ≤
        (∑' t, restrict (E t) (mass (inputMass w r) t)) / ((2 * k + 1 : ℕ) : ℝ) := by
  classical
  let u := inputMass w r
  let f : Word k → ℝ := fun t => restrict (E t ∧ GoodAt t 0) (mass u t)
  have hfn (t : Word k) : 0 ≤ f t := restrict_nonneg (mass_nonneg (inputMass_nonneg w r) t)
  have hfs : Summable f :=
    summable_restrict (sum_mass hr (inputMass_nonneg w r) _).1 (mass_nonneg (inputMass_nonneg w r)) _
  have hb := sum_buckets score hfs hfn
  have hp (n : ℤ) : outputMass w (degreeCoeff r k) P n ≤
      ∑' t, restrict (score t = n) (f t) := by
    by_cases hpn : P n
    · rw [outputMass, restrict_of_true hpn, degreeCoeff]
      have hs := summable_norm_pathTerm w r hr k n
      calc
        _ ≤ (∑' t, ‖pathTerm r k n t‖) * w.value n :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (w.nonneg _)
        _ = ∑' t, ‖pathTerm r k n t‖ * w.value n := tsum_mul_right.symm
        _ ≤ _ := (hs.mul_right _).tsum_le_tsum (fun t => ?_)
          (summable_restrict hfs hfn _)
      by_cases he : score t = n ∧ GoodAt t 0
      · have ht := hP t (he.1 ▸ hpn)
        simpa [f, u, he.1, he.2, ht] using norm_pathTerm_mul w r k n t
      · simp [pathTerm, he, restrict_nonneg (hfn t)]
    · rw [outputMass, restrict_of_false hpn]
      exact tsum_nonneg fun t => restrict_nonneg (hfn t)
  have ha (n : ℤ) : 0 ≤ outputMass w (degreeCoeff r k) P n :=
    restrict_nonneg (mul_nonneg (norm_nonneg _) (w.nonneg _))
  have hs := hb.1.of_nonneg_of_le ha hp
  refine ⟨hs, (hs.tsum_le_tsum hp hb.1).trans ?_⟩
  rw [hb.2]
  exact rotation_average hr (inputMass_nonneg w r) E hE

theorem degreeCoeff_total (w : Weight) (r : ℤ → ℂ) (hr : Summable (inputMass w r)) (k : ℕ) :
    Summable (outputMass w (degreeCoeff r k) (fun _ => True)) ∧
      (∑' n, outputMass w (degreeCoeff r k) (fun _ => True) n) ≤
        (∑' n, inputMass w r n) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  simpa only [restrict_of_true trivial, (sum_mass hr (inputMass_nonneg w r) _).2] using
    degreeCoeff_bound w r hr k (fun _ => True) (fun _ => True)
      (fun _ _ => Iff.rfl) (fun _ _ => trivial)

private theorem anyCoord_rotate {k : ℕ} (p : ℤ → Prop) (j : Fin (2 * k + 1)) (t : Word k) :
    (∃ a : Fin (2 * k + 1), p (rotate j t a)) ↔ (∃ a : Fin (2 * k + 1), p (t a)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨j + a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a - j, ?_⟩
    simpa [rotate, add_sub_assoc, add_comm j a] using ha

private theorem tail_has_large_coord {k : ℕ} (t : Word k) (N : ℝ)
    (ht : N < ((|score t| : ℤ) : ℝ)) :
    ∃ j : Fin (2 * k + 1), N / ((2 * k + 1 : ℕ) : ℝ) < ((|t j| : ℤ) : ℝ) := by
  let l : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hl : 0 < l := by dsimp [l]; positivity
  let D := N / l
  by_contra h
  have hu (j : Fin (2 * k + 1)) : ((|t j| : ℤ) : ℝ) ≤ D :=
    le_of_not_gt fun hj => h ⟨j, hj⟩
  have hs : ((|score t| : ℤ) : ℝ) ≤ ∑ j : Fin (2 * k + 1), ((|t j| : ℤ) : ℝ) := by
    exact_mod_cast abs_score_le t
  have hs' : (∑ j : Fin (2 * k + 1), ((|t j| : ℤ) : ℝ)) ≤ ∑ _ : Fin (2 * k + 1), D :=
    sum_le_sum fun j _ => hu j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs'
  change _ ≤ l * D at hs'
  have hld : l * D = N := mul_div_cancel₀ _ hl.ne'
  linarith

private theorem sum_anyCoord {u : ℤ → ℝ} (hu : Summable u) (hn : ∀ n, 0 ≤ u n)
    (k : ℕ) (p : ℤ → Prop) :
    (∑' t : Word k, restrict (∃ j : Fin (2 * k + 1), p (t j)) (mass u t)) ≤
      ((2 * k + 1 : ℕ) : ℝ) * ((∑' n, u n) ^ (2 * k) * (∑' n, restrict (p n) (u n))) := by
  classical
  let E (t : Word k) := ∃ j : Fin (2 * k + 1), p (t j)
  let f (j : Fin (2 * k + 1)) (t : Word k) := restrict (p (t j)) (mass u t)
  have hs := (sum_mass hu hn (2 * k + 1)).1
  have ht (j : Fin (2 * k + 1)) : Summable (f j) :=
    summable_restrict hs (mass_nonneg hn) _
  have hpoint (t : Word k) : restrict (E t) (mass u t) ≤ ∑ j, f j t := by
    by_cases h : E t
    · obtain ⟨j, hj⟩ := h
      have hfj : f j t = mass u t := restrict_of_true hj _
      rw [restrict_of_true (show E t from ⟨j, hj⟩), ← hfj]
      exact single_le_sum (f := fun i => f i t)
        (fun i _ => restrict_nonneg (mass_nonneg hn t)) (mem_univ j)
    · rw [restrict_of_false h]
      exact sum_nonneg fun i _ => restrict_nonneg (mass_nonneg hn t)
  have hbound := (summable_restrict hs (mass_nonneg hn) E).tsum_le_tsum hpoint
    (summable_finSum univ f fun j _ => ht j)
  rw [Summable.tsum_finsetSum (fun j _ => ht j)] at hbound
  have hcoord (j : Fin (2 * k + 1)) := sum_mass_coord hu hn k j p
  change _ ≤ ∑ j, (∑' t, f j t) at hbound
  simp only [show ∀ j, (∑' t, f j t) =
    (∑' n, u n) ^ (2 * k) * (∑' n, restrict (p n) (u n)) from hcoord,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  exact hbound

theorem degreeCoeff_tail (w : Weight) (r : ℤ → ℂ) (hr : Summable (inputMass w r))
    (k : ℕ) (N : ℝ) :
    Summable (outputMass w (degreeCoeff r k) (fun n => N < ((|n| : ℤ) : ℝ))) ∧
      (∑' n, outputMass w (degreeCoeff r k) (fun n => N < ((|n| : ℤ) : ℝ)) n) ≤
        (∑' n, inputMass w r n) ^ (2 * k) * inputTail w r (N / ((2 * k + 1 : ℕ) : ℝ)) := by
  let p : ℤ → Prop := fun n => N / ((2 * k + 1 : ℕ) : ℝ) < ((|n| : ℤ) : ℝ)
  let E : Word k → Prop := fun t => ∃ j : Fin (2 * k + 1), p (t j)
  have hd := degreeCoeff_bound w r hr k (fun n => N < ((|n| : ℤ) : ℝ)) E
    (anyCoord_rotate p) (fun t => tail_has_large_coord t N)
  refine ⟨hd.1, hd.2.trans ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < ((2 * k + 1 : ℕ) : ℝ))).2
  rw [mul_comm _ ((2 * k + 1 : ℕ) : ℝ)]
  exact sum_anyCoord hr (inputMass_nonneg w r) k p

end

end L19
