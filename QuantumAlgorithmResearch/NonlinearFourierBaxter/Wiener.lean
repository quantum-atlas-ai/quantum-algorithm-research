import QuantumAlgorithmResearch.NonlinearFourierBaxter.Bounds

namespace L19

noncomputable section

def wienerNorm (w : Weight) (a : ℤ → ℂ) : ℝ := ∑' n, inputMass w a n

def convolve (a b : ℤ → ℂ) (n : ℤ) : ℂ := ∑' j, a j * b (n - j)

private def convolutionReindex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private theorem productMajorant_summable (w : Weight) (a b : ℤ → ℂ)
    (ha : Summable (inputMass w a)) (hb : Summable (inputMass w b)) :
    Summable fun p : ℤ × ℤ => inputMass w a p.2 * inputMass w b (p.1 - p.2) :=
  convolutionReindex.summable_iff.mpr
    (ha.mul_of_nonneg hb (inputMass_nonneg w a) (inputMass_nonneg w b))

private theorem productMass_le (w : Weight) (a b : ℤ → ℂ) (n j : ℤ) :
    ‖a j * b (n - j)‖ * w.value n ≤ inputMass w a j * inputMass w b (n - j) := by
  rw [norm_mul, inputMass, inputMass, mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simpa using w.add j (n - j)

theorem summable_convolution_terms (w : Weight) (a b : ℤ → ℂ)
    (ha : Summable (inputMass w a)) (hb : Summable (inputMass w b)) (n : ℤ) :
    Summable fun j => ‖a j * b (n - j)‖ := by
  refine ((productMajorant_summable w a b ha hb).prod_factor n).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun j => ?_
  exact (le_mul_of_one_le_right (norm_nonneg _) (w.one_le n)).trans (productMass_le w a b n j)

theorem convolve_bound (w : Weight) (a b : ℤ → ℂ)
    (ha : Summable (inputMass w a)) (hb : Summable (inputMass w b)) :
    Summable (inputMass w (convolve a b)) ∧
      wienerNorm w (convolve a b) ≤ wienerNorm w a * wienerNorm w b := by
  let f (p : ℤ × ℤ) := inputMass w a p.1 * inputMass w b p.2
  let g := f ∘ convolutionReindex
  have hg : Summable g := productMajorant_summable w a b ha hb
  have hf : Summable f := convolutionReindex.summable_iff.mp hg
  have hpoint (n : ℤ) : inputMass w (convolve a b) n ≤ ∑' j, g (n, j) := by
    have h := summable_convolution_terms w a b ha hb n
    calc
      _ ≤ (∑' j, ‖a j * b (n - j)‖) * w.value n :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm h) (w.nonneg _)
      _ = ∑' j, ‖a j * b (n - j)‖ * w.value n := tsum_mul_right.symm
      _ ≤ _ := (h.mul_right _).tsum_le_tsum (productMass_le w a b n) (hg.prod_factor n)
  have hs := hg.prod.of_nonneg_of_le (inputMass_nonneg w (convolve a b)) hpoint
  refine ⟨hs, (hs.tsum_le_tsum hpoint hg.prod).trans_eq ?_⟩
  rw [← hg.tsum_prod]
  change (∑' p, f (convolutionReindex p)) = _
  rw [convolutionReindex.tsum_eq f, hf.tsum_prod]
  simp only [f, wienerNorm, tsum_mul_left, tsum_mul_right]

def reflect (a : ℤ → ℂ) (n : ℤ) : ℂ := star (a (-n))

theorem reflect_mass (w : Weight) (a : ℤ → ℂ) (ha : Summable (inputMass w a)) :
    Summable (inputMass w (reflect a)) ∧ wienerNorm w (reflect a) = wienerNorm w a := by
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  have he (n : ℤ) : inputMass w (reflect a) n = inputMass w a (e n) := by
    simp [inputMass, reflect, e, w.neg]
  exact ⟨(e.summable_iff.mpr ha).congr fun n => (he n).symm,
    (tsum_congr he).trans (e.tsum_eq _)⟩

/-- The convolution part of the spectral-moment proof, applied to the
Fourier coefficients of a forward diagonal and its complex conjugate. -/
theorem spectral_product_bound (w : Weight) (a : ℤ → ℂ)
    (ha : Summable (inputMass w a)) :
    wienerNorm w (convolve a (reflect a)) ≤ wienerNorm w a ^ 2 := by
  have hr := reflect_mass w a ha
  simpa only [pow_two, hr.2] using (convolve_bound w a (reflect a) ha hr.1).2

def project (P : ℤ → Prop) (a : ℤ → ℂ) (n : ℤ) : ℂ := by
  classical
  exact if P n then a n else 0

theorem project_bound (w : Weight) (P : ℤ → Prop) (a : ℤ → ℂ)
    (ha : Summable (inputMass w a)) :
    Summable (inputMass w (project P a)) ∧
      wienerNorm w (project P a) ≤ wienerNorm w a := by
  have h (n : ℤ) : inputMass w (project P a) n ≤ inputMass w a n := by
    by_cases hp : P n
    · simp [inputMass, project, hp]
    · simpa [project, hp, inputMass] using inputMass_nonneg w a n
  have hs := ha.of_nonneg_of_le (inputMass_nonneg w _) h
  exact ⟨hs, hs.tsum_le_tsum h ha⟩

def cutT (r : ℤ → ℂ) (cut : ℤ) (a : ℤ → ℂ) : ℤ → ℂ :=
  project (fun n => n ≤ cut) (convolve r a)

def cutC (r : ℤ → ℂ) (cut : ℤ) (a : ℤ → ℂ) : ℤ → ℂ :=
  project (fun n => 0 < n) (convolve (reflect r) (cutT r cut a))

theorem cutT_bound (w : Weight) (r a : ℤ → ℂ) (cut : ℤ)
    (hr : Summable (inputMass w r)) (ha : Summable (inputMass w a)) :
    Summable (inputMass w (cutT r cut a)) ∧
      wienerNorm w (cutT r cut a) ≤ wienerNorm w r * wienerNorm w a := by
  have hc := convolve_bound w r a hr ha
  have hp := project_bound w (fun n => n ≤ cut) (convolve r a) hc.1
  exact ⟨hp.1, hp.2.trans hc.2⟩

theorem cutC_bound (w : Weight) (r a : ℤ → ℂ) (cut : ℤ)
    (hr : Summable (inputMass w r)) (ha : Summable (inputMass w a)) :
    Summable (inputMass w (cutC r cut a)) ∧
      wienerNorm w (cutC r cut a) ≤ wienerNorm w r ^ 2 * wienerNorm w a := by
  have ht := cutT_bound w r a cut hr ha
  have href := reflect_mass w r hr
  have hc := convolve_bound w (reflect r) (cutT r cut a) href.1 ht.1
  have hp := project_bound w (fun n => 0 < n) (convolve (reflect r) (cutT r cut a)) hc.1
  refine ⟨hp.1, hp.2.trans (hc.2.trans ?_)⟩
  rw [href.2, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht.2 (tsum_nonneg (inputMass_nonneg w r))

private theorem summable_sub (w : Weight) (a b : ℤ → ℂ)
    (ha : Summable (inputMass w a)) (hb : Summable (inputMass w b)) :
    Summable (inputMass w (a - b)) := by
  refine (ha.add hb).of_nonneg_of_le (inputMass_nonneg w _) fun n => ?_
  simp only [inputMass, Pi.sub_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (w.nonneg _)

private theorem convolve_sub (w : Weight) (r a b : ℤ → ℂ)
    (hr : Summable (inputMass w r)) (ha : Summable (inputMass w a))
    (hb : Summable (inputMass w b)) :
    convolve r (a - b) = convolve r a - convolve r b := by
  ext n
  have hs := (summable_convolution_terms w r a hr ha n).of_norm
  have ht := (summable_convolution_terms w r b hr hb n).of_norm
  simpa only [convolve, Pi.sub_apply, mul_sub] using hs.tsum_sub ht

private theorem project_sub (P : ℤ → Prop) (a b : ℤ → ℂ) :
    project P (a - b) = project P a - project P b := by
  ext n
  by_cases h : P n <;> simp [project, h]

private theorem cutC_sub (w : Weight) (r a b : ℤ → ℂ) (cut : ℤ)
    (hr : Summable (inputMass w r)) (ha : Summable (inputMass w a))
    (hb : Summable (inputMass w b)) :
    cutC r cut (a - b) = cutC r cut a - cutC r cut b := by
  have ht : cutT r cut (a - b) = cutT r cut a - cutT r cut b := by
    simp only [cutT, convolve_sub w r a b hr ha hb, project_sub]
  simp only [cutC, ht, convolve_sub w (reflect r) (cutT r cut a) (cutT r cut b)
    (reflect_mass w r hr).1 (cutT_bound w r a cut hr ha).1 (cutT_bound w r b cut hr hb).1,
    project_sub]

def e₀ (n : ℤ) : ℂ := if n = 0 then 1 else 0

theorem pinned_unique (w : Weight) (r x y : ℤ → ℂ) (cut : ℤ)
    (hr : Summable (inputMass w r)) (hx : Summable (inputMass w x))
    (hy : Summable (inputMass w y)) (hsub : wienerNorm w r < 1)
    (hxEq : x = e₀ - cutC r cut x) (hyEq : y = e₀ - cutC r cut y) :
    x = y := by
  have hxy := summable_sub w x y hx hy
  have he : x - y = -cutC r cut (x - y) := by
    rw [cutC_sub w r x y cut hr hx hy]
    have hp : x - y = (e₀ - cutC r cut x) - (e₀ - cutC r cut y) :=
      congrArg₂ (· - ·) hxEq hyEq
    rw [hp]
    abel
  have hm : 0 ≤ wienerNorm w r := tsum_nonneg (inputMass_nonneg w r)
  have hm2 : wienerNorm w r ^ 2 < 1 := by nlinarith
  have hv (a : ℤ → ℂ) : wienerNorm w (-a) = wienerNorm w a := by
    simp [wienerNorm, inputMass]
  have hle := (cutC_bound w r (x - y) cut hr hxy).2
  have hEq : wienerNorm w (x - y) = wienerNorm w (cutC r cut (x - y)) :=
    (congrArg (wienerNorm w) he).trans (hv _)
  have h0 : 0 ≤ wienerNorm w (x - y) := tsum_nonneg (inputMass_nonneg w _)
  have hz : wienerNorm w (x - y) = 0 := by
    rw [← hEq] at hle
    by_contra h
    have hp : 0 < wienerNorm w (x - y) := lt_of_le_of_ne h0 (Ne.symm h)
    exact (not_lt_of_ge hle) (by simpa using mul_lt_mul_of_pos_right hm2 hp)
  funext n
  have hcoord : inputMass w (x - y) n ≤ wienerNorm w (x - y) :=
    hxy.le_tsum n (fun j _ => inputMass_nonneg w _ j)
  rw [hz] at hcoord
  have habs : ‖x n - y n‖ ≤ 0 :=
    (le_mul_of_one_le_right (norm_nonneg _) (w.one_le n)).trans hcoord
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm habs (norm_nonneg _)))

end

end L19
