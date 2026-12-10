import QuantumAlgorithmResearch.NonlinearFourierBaxter.Pinned

open scoped BigOperators
open Finset

namespace L19

noncomputable section

private def wordCoord {l : ℕ} (t : Fin l → ℤ) (i : ℕ) : ℤ :=
  if h : i < l then t ⟨i, h⟩ else 0

private def wordPrefix {l : ℕ} (t : Fin l → ℤ) (d : ℕ) : ℤ :=
  ∑ i ∈ range d, signed i (wordCoord t i)

private def allowed (n : ℤ) (d : ℕ) (x : ℤ) : Prop :=
  if d % 2 = 0 then 0 < x else x ≤ n

private instance (n : ℤ) (d : ℕ) (x : ℤ) : Decidable (allowed n d x) := by
  unfold allowed
  split <;> infer_instance

private def coeffAt (r : ℤ → ℂ) (i : ℕ) (x : ℤ) : ℂ :=
  if i % 2 = 0 then r x else star (r x)

private def pathEntry (r : ℤ → ℂ) (n j : ℤ) {l : ℕ} (t : Fin l → ℤ) : ℂ := by
  classical
  exact if wordPrefix t l = j ∧ (∀ d, 0 < d → d ≤ l → allowed n d (wordPrefix t d))
    then ∏ i : Fin l, coeffAt r i (t i) else 0

private def forward (r : ℤ → ℂ) (n : ℤ) : ℕ → ℤ → ℂ
  | 0 => e₀
  | l + 1 =>
    if l % 2 = 0 then cutT r n (forward r n l)
    else project (fun j => 0 < j) (convolve (reflect r) (forward r n l))

private theorem signed_even (l : ℕ) (x : ℤ) (he : l % 2 = 0) : signed l x = x := by
  simp [signed, he]

private theorem signed_odd (l : ℕ) (x : ℤ) (he : l % 2 ≠ 0) : signed l x = -x := by
  simp [signed, he]

private theorem forward_rec (r : ℤ → ℂ) (n j : ℤ) (l : ℕ) :
    forward r n (l + 1) j =
      if allowed n (l + 1) j then
        ∑' x : ℤ, coeffAt r l x * forward r n l (j - signed l x)
      else 0 := by
  classical
  by_cases h : l % 2 = 0
  · have h' : (l + 1) % 2 ≠ 0 := by omega
    simp only [forward, h, ite_true, cutT, project, convolve, allowed, h', ite_false,
      coeffAt, signed_even _ _ h]
    split <;> simp_all
  · have h' : (l + 1) % 2 = 0 := by omega
    simp only [forward, h, ite_false, project, convolve, allowed, h', ite_true,
      coeffAt, signed_odd _ _ h]
    congr 1
    let f : ℤ → ℂ := fun x => reflect r x * forward r n l (j - x)
    exact ((Equiv.neg ℤ).tsum_eq f).symm.trans (tsum_congr fun x => by simp [f, reflect])

private theorem prefix_snoc {l : ℕ} (t : Fin l → ℤ) (x : ℤ) {d : ℕ} (hd : d ≤ l) :
    wordPrefix (Fin.snoc t x) d = wordPrefix t d := by
  apply sum_congr rfl
  intro i hi
  have h : i < l := (mem_range.mp hi).trans_le hd
  have h' : i < l + 1 := by omega
  simp only [wordCoord, h, h', dite_true]
  apply congrArg (signed i)
  change Fin.snoc (α := fun _ => ℤ) t x (⟨i, h⟩ : Fin l).castSucc = t ⟨i, h⟩
  exact Fin.snoc_castSucc (α := fun _ => ℤ) x t ⟨i, h⟩

private theorem pathEntry_snoc (r : ℤ → ℂ) (n j x : ℤ) {l : ℕ} (t : Fin l → ℤ) :
    pathEntry r n j (Fin.snoc t x) =
      if allowed n (l + 1) j then coeffAt r l x * pathEntry r n (j - signed l x) t
      else 0 := by
  classical
  have hend : wordPrefix (Fin.snoc t x) (l + 1) = wordPrefix t l + signed l x := by
    simp only [wordPrefix, sum_range_succ, wordCoord, Nat.lt_succ_self, dite_true]
    rw [show (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) = Fin.last l from rfl, Fin.snoc_last]
    congr 1
    exact prefix_snoc t x le_rfl
  have he : wordPrefix (Fin.snoc t x) (l + 1) = j ↔ wordPrefix t l = j - signed l x := by
    rw [hend, eq_sub_iff_add_eq]
  have hp : (∏ i : Fin (l + 1), coeffAt r i (Fin.snoc (α := fun _ => ℤ) t x i)) =
      coeffAt r l x * ∏ i : Fin l, coeffAt r i (t i) := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
  have hcond :
      (wordPrefix (Fin.snoc t x) (l + 1) = j ∧
        ∀ d, 0 < d → d ≤ l + 1 → allowed n d (wordPrefix (Fin.snoc t x) d)) ↔
      (allowed n (l + 1) j ∧ wordPrefix t l = j - signed l x ∧
        ∀ d, 0 < d → d ≤ l → allowed n d (wordPrefix t d)) := by
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨?_, he.mp hj, fun d hd hle => ?_⟩
      · rw [← hj]
        exact h _ (by omega) le_rfl
      · rw [← prefix_snoc t x hle]
        exact h d hd (by omega)
    · rintro ⟨ha, hj, h⟩
      refine ⟨he.mpr hj, fun d hd hle => ?_⟩
      by_cases hdl : d ≤ l
      · simpa only [prefix_snoc t x hdl] using h d hd hdl
      · have hlast : d = l + 1 := by omega
        subst d
        rwa [he.mpr hj]
  simp only [pathEntry, hcond, hp]
  by_cases ha : allowed n (l + 1) j
  · rw [ite_eq_left ha]
    by_cases hb : wordPrefix t l = j - signed l x ∧
        ∀ d, 0 < d → d ≤ l → allowed n d (wordPrefix t d)
    · rw [ite_eq_left (And.intro ha hb), ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, mul_zero]
  · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]

private theorem summable_unweighted (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) : Summable fun i => ‖r i‖ :=
  hr.of_nonneg_of_le (fun _ => norm_nonneg _) fun i =>
    le_mul_of_one_le_right (norm_nonneg _) (w.one_le i)

private theorem summable_pathEntry (r : ℤ → ℂ) (hr : Summable fun i => ‖r i‖)
    (n j : ℤ) (l : ℕ) : Summable fun t : Fin l → ℤ => ‖pathEntry r n j t‖ := by
  refine (sum_mass hr (fun i => norm_nonneg (r i)) l).1.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun t => ?_
  classical
  have h (i : Fin l) : ‖coeffAt r i (t i)‖ = ‖r (t i)‖ := by
    by_cases hi : i.val % 2 = 0 <;> simp [coeffAt, hi]
  unfold pathEntry
  split
  · rw [norm_prod]
    simp only [mass, h, le_refl]
  · exact (norm_zero (E := ℂ)).le.trans (mass_nonneg (fun _ => norm_nonneg _) _)

private theorem forward_paths (r : ℤ → ℂ) (hr : Summable fun i => ‖r i‖)
    (n : ℤ) (l : ℕ) (j : ℤ) :
    forward r n l j = ∑' t : Fin l → ℤ, pathEntry r n j t := by
  classical
  induction l generalizing j with
  | zero =>
    have he (t : Fin 0 → ℤ) : pathEntry r n j t = e₀ j := by
      by_cases hj : j = 0
      · subst j
        simp [pathEntry, wordPrefix, e₀]
      · simp [pathEntry, wordPrefix, e₀, hj, Ne.symm hj]
    simp [forward, he, tsum_fintype]
  | succ l ih =>
    let e := Fin.snocEquiv (fun _ : Fin (l + 1) => ℤ)
    have h := (e.summable_iff.mpr (summable_pathEntry r hr n j (l + 1))).of_norm
    rw [← e.tsum_eq (pathEntry r n j)]
    change _ = ∑' p, pathEntry r n j (e p)
    rw [h.tsum_prod, forward_rec]
    split <;> rename_i ha
    · apply tsum_congr
      intro x
      rw [ih, ← tsum_mul_left]
      apply tsum_congr
      intro t
      change _ = pathEntry r n j (Fin.snoc t x)
      rw [pathEntry_snoc, ite_eq_left ha]
    · have hzero (x : ℤ) (t : Fin l → ℤ) : pathEntry r n j (e (x, t)) = 0 := by
        change pathEntry r n j (Fin.snoc t x) = _
        rw [pathEntry_snoc, ite_eq_right ha]
      simp only [hzero, tsum_zero]

private theorem forward_even (r : ℤ → ℂ) (n : ℤ) (k : ℕ) :
    forward r n (2 * k) = (cutC r n)^[k] e₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, forward, forward,
      Function.iterate_succ_apply']
    simp [ih, cutC]

private theorem prefix_signedPrefix {k : ℕ} (t : Word k) {d : ℕ} (hd : d ≤ 2 * k + 1) :
    wordPrefix t d = signedPrefix t d := by
  apply sum_congr rfl
  intro i hi
  have h := (mem_range.mp hi).trans_le hd
  simp [wordCoord, atNat, h, Nat.mod_eq_of_lt h]

private theorem allowed_iff_paths {k : ℕ} (t : Word k) (n : ℤ) :
    (∀ d, 0 < d → d ≤ 2 * k + 1 → allowed n d (wordPrefix t d)) ↔
      (∀ h < k, 0 < column t (h + 1)) ∧ (∀ h < k, row t h ≤ n) ∧ row t k ≤ n := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · have hb : 2 * (i + 1) ≤ 2 * k + 1 := by omega
      simpa [allowed, prefix_signedPrefix t hb, column] using h (2 * (i + 1)) (by omega) hb
    · have hb : 2 * i + 1 ≤ 2 * k + 1 := by omega
      have hn : (2 * i + 1) % 2 ≠ 0 := by omega
      simpa [allowed, hn, prefix_signedPrefix t hb, row] using h (2 * i + 1) (by omega) hb
    · have hn : (2 * k + 1) % 2 ≠ 0 := by omega
      simpa [allowed, hn, prefix_signedPrefix t le_rfl, row] using h (2 * k + 1) (by omega) le_rfl
  · rintro ⟨hc, hr, hn⟩ d hp hd
    rw [allowed, prefix_signedPrefix t hd]
    split <;> rename_i h
    · have he : d = 2 * (d / 2 - 1 + 1) := by omega
      rw (occs := .pos [1]) [he]
      exact hc _ (by omega)
    · have he : d = 2 * (d / 2) + 1 := by omega
      by_cases hl : d / 2 < k
      · rw (occs := .pos [1]) [he]
        exact hr _ hl
      · have hl' : d = 2 * k + 1 := by omega
        rwa [hl']

/-- The terminal coefficient of the actual projected convolution iterate equals
the projected-word coefficient of the same degree. -/
theorem cutT_iterate_cutC_apply (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) (n : ℤ) (k : ℕ) :
    cutT r n ((cutC r n)^[k] e₀) n = degreeCoeff r k n := by
  classical
  rw [← forward_even, ← show forward r n (2 * k + 1) = cutT r n (forward r n (2 * k)) by
    simp [forward], forward_paths r (summable_unweighted w r hr), degreeCoeff_eq_projected_sum]
  apply tsum_congr
  intro t
  simp only [pathEntry, prefix_signedPrefix t le_rfl,
    show signedPrefix t (2 * k + 1) = row t k from rfl, allowed_iff_paths]
  by_cases h : row t k = n <;> simp [h, coeffAt, amplitude]

/-- In the open weighted Wiener unit ball the unique pinned solution has
terminal coefficient equal to the original L19 alternating word series. -/
theorem pinned_exists_inverseWord (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) (hm : wienerNorm w r < 1) (n : ℤ) :
    ∃! X : ℤ → ℂ, WienerSummable w X ∧
      X = e₀ - cutC r n X ∧
      wienerNorm w X ≤ (1 - wienerNorm w r ^ 2)⁻¹ ∧
      cutT r n X n = inverseWord r n := by
  obtain ⟨X, hX, heq, hnorm, hsum⟩ := pinned_exists_iterate w r hr hm n
  refine ⟨X, ⟨hX, heq, hnorm, ?_⟩, fun Y hY =>
    pinned_unique w r Y X n hr hY.1 hX hm hY.2.1 heq⟩
  simpa only [cutT_iterate_cutC_apply w r hr n, inverseWord] using hsum

end

end L19
