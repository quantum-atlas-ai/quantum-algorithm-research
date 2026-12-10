import QuantumAlgorithmResearch.NonlinearFourierBaxter.Words

open scoped BigOperators
open Finset

namespace L19

noncomputable section

def restrict (p : Prop) (x : ℝ) : ℝ := by
  classical
  exact if p then x else 0

@[simp] theorem restrict_of_true {p : Prop} (h : p) (x : ℝ) : restrict p x = x := by
  simp [restrict, h]

@[simp] theorem restrict_of_false {p : Prop} (h : ¬p) (x : ℝ) : restrict p x = 0 := by
  simp [restrict, h]

theorem restrict_nonneg {p : Prop} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ restrict p x := by
  by_cases h : p <;> simp [h, hx]

theorem restrict_le {p : Prop} {x : ℝ} (hx : 0 ≤ x) : restrict p x ≤ x := by
  by_cases h : p <;> simp [h, hx]

theorem summable_restrict {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hn : ∀ i, 0 ≤ f i) (p : ι → Prop) : Summable fun i => restrict (p i) (f i) :=
  hf.of_nonneg_of_le (fun i => restrict_nonneg (hn i)) fun i => restrict_le (hn i)

theorem summable_finSum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (h : ∀ j ∈ s, Summable (f j)) : Summable (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simpa only [sum_insert hj] using
      (h j (mem_insert_self j s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem sum_mass {u : ℤ → ℝ} (hu : Summable u) (hn : ∀ n, 0 ≤ u n) (l : ℕ) :
    (Summable fun t : Fin l → ℤ => mass u t) ∧
      (∑' t : Fin l → ℤ, mass u t) = (∑' n, u n) ^ l := by
  induction l with
  | zero =>
    exact ⟨Summable.of_finite, by simp [mass, tsum_fintype]⟩
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l + 1) => ℤ)
    let f : ℤ × (Fin l → ℤ) → ℝ := fun p => u p.1 * mass u p.2
    have he (p : ℤ × (Fin l → ℤ)) : mass u (e p) = f p := by
      simp [mass, f, e, Fin.prod_univ_succ]
    have hf : Summable f := hu.mul_of_nonneg ih.1 hn (mass_nonneg hn)
    constructor
    · exact e.summable_iff.mp (hf.congr fun p => (he p).symm)
    · rw [← e.tsum_eq (mass u), tsum_congr he, hf.tsum_prod]
      simp only [f, tsum_mul_left, ih.2, tsum_mul_right, pow_succ']

theorem sum_mass_coord {u : ℤ → ℝ} (hu : Summable u) (hn : ∀ n, 0 ≤ u n)
    (k : ℕ) (j : Fin (2 * k + 1)) (p : ℤ → Prop) :
    (∑' t : Word k, restrict (p (t j)) (mass u t)) =
      (∑' n, u n) ^ (2 * k) * (∑' n, restrict (p n) (u n)) := by
  let f : Word k → ℝ := fun t => restrict (p (t 0)) (mass u t)
  calc
    _ = ∑' t, f (rotationEquiv j t) := by
      apply tsum_congr
      intro t
      change restrict (p (t j)) (mass u t) =
        restrict (p (rotate j t 0)) (mass u (rotate j t))
      rw [mass_rotate]
      simp [rotate]
    _ = ∑' t, f t := (rotationEquiv j).tsum_eq f
    _ = _ := by
      let e := Fin.consEquiv (fun _ : Fin (2 * k + 1) => ℤ)
      let g : ℤ × (Fin (2 * k) → ℤ) → ℝ :=
        fun a => restrict (p a.1) (u a.1) * mass u a.2
      have he (a : ℤ × (Fin (2 * k) → ℤ)) : f (e a) = g a := by
        by_cases h : p a.1 <;> simp [f, g, e, mass, Fin.prod_univ_succ, h]
      have hg : Summable g :=
        (summable_restrict hu hn p).mul_of_nonneg (sum_mass hu hn _).1
          (fun a => restrict_nonneg (hn a)) (mass_nonneg hn)
      rw [← e.tsum_eq f, tsum_congr he, hg.tsum_prod]
      simp only [g, tsum_mul_left, (sum_mass hu hn _).2, tsum_mul_right, mul_comm]

theorem rotation_average {u : ℤ → ℝ} (hu : Summable u) (hn : ∀ n, 0 ≤ u n)
    {k : ℕ} (e : Word k → Prop) (he : ∀ j t, e (rotate j t) ↔ e t) :
    (∑' t : Word k, restrict (e t ∧ GoodAt t 0) (mass u t)) ≤
      (∑' t : Word k, restrict (e t) (mass u t)) / ((2 * k + 1 : ℕ) : ℝ) := by
  classical
  let f : Fin (2 * k + 1) → Word k → ℝ :=
    fun j t => restrict (e t ∧ GoodAt t j) (mass u t)
  have hs (j : Fin (2 * k + 1)) : Summable (f j) :=
    summable_restrict (sum_mass hu hn _).1 (mass_nonneg hn) _
  have hj (j : Fin (2 * k + 1)) : (∑' t, f j t) = ∑' t, f 0 t := by
    rw [← (rotationEquiv j).tsum_eq (f 0)]
    apply tsum_congr
    intro t
    have hrot : rotationEquiv j t = rotate j t := rfl
    simp [f, hrot, he, goodAt_rotate, mass_rotate]
  have hpoint (t : Word k) : (∑ j, f j t) ≤ restrict (e t) (mass u t) := by
    by_cases hg : ∃ j, GoodAt t j
    · obtain ⟨j, hjg⟩ := hg
      rw [Finset.sum_eq_single j]
      · by_cases ht : e t <;> simp [f, ht, hjg]
      · intro i _ hi
        have hng : ¬ GoodAt t i := fun h => hi (goodAt_unique t h hjg)
        simp [f, hng]
      · simp
    · push Not at hg
      simp [f, hg, restrict_nonneg (mass_nonneg hn t)]
  have hbound := (summable_restrict (sum_mass hu hn _).1 (mass_nonneg hn) e)
  have h := Summable.tsum_le_tsum hpoint (summable_finSum _ f fun j _ => hs j) hbound
  rw [Summable.tsum_finsetSum (fun j _ => hs j)] at h
  simp only [hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)

end

end L19
