import QuantumAlgorithmResearch.NonlinearFourierBaxter.Cut
import QuantumAlgorithmResearch.NonlinearFourierBaxter.WienerSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace L19

noncomputable section

private theorem norm_boundary_le (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a)
    (z : Boundary) : ‖circleSeries a z‖ ≤ wienerNorm w a := by
  have h := ha.of_nonneg_of_le (g := fun j => ‖a j‖) (fun _ => norm_nonneg _) fun j =>
    le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  have he (j : ℤ) : ‖a j * fourier j z‖ = ‖a j‖ := by
    simp [fourier_apply, Circle.norm_coe]
  have hz := h.congr fun j => (he j).symm
  rw [circleSeries_apply _ h]
  refine (norm_tsum_le_tsum_norm hz).trans (hz.tsum_le_tsum ?_ ha)
  intro j
  rw [he j]
  exact le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)

private theorem analytic_power (a : ℤ → ℂ) (ha : ∀ j < 0, a j = 0) (k : ℕ) :
    (∀ j < 0, convolutionPower a k j = 0) ∧ convolutionPower a k 0 = a 0 ^ k := by
  induction k with
  | zero =>
    exact ⟨fun j hj => by simp [convolutionPower, e₀, hj.ne], by simp [convolutionPower, e₀]⟩
  | succ k hk =>
    constructor
    · intro j hj
      unfold convolutionPower convolve
      have he (i : ℤ) : a i * convolutionPower a k (j - i) = 0 := by
        by_cases hi : i < 0
        · rw [ha i hi, zero_mul]
        · rw [hk.1 _ (by omega), mul_zero]
      simp only [he, tsum_zero]
    · rw [convolutionPower, convolve, tsum_eq_single 0]
      · simp only [sub_zero, hk.2, pow_succ']
      · intro i hi
        by_cases hn : i < 0
        · rw [ha i hn, zero_mul]
        · rw [hk.1 _ (by omega), mul_zero]

private def exponentialTerm (a : ℤ → ℂ) (k : ℕ) : ℤ → ℂ :=
  (↑(Nat.factorial k) : ℂ)⁻¹ • convolutionPower a k

private def coefficientExp (a : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑' k, exponentialTerm a k j

private theorem coefficientExp_eval (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) :
    WienerSummable w (coefficientExp a) ∧
      ∀ z, circleSeries (coefficientExp a) z = Complex.exp (circleSeries a z) := by
  have ht (k : ℕ) := wiener_smul_mass w _ (convolutionPower_bound w a ha k).1
    (↑(Nat.factorial k) : ℂ)⁻¹
  have hs : Summable fun k => wienerNorm w (exponentialTerm a k) :=
    (Real.summable_pow_div_factorial (wienerNorm w a)).of_nonneg_of_le
    (fun k => show 0 ≤ wienerNorm w (exponentialTerm a k) from
      tsum_nonneg (inputMass_nonneg w (exponentialTerm a k))) fun k => by
      rw [exponentialTerm, (ht k).2, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (convolutionPower_bound w a ha k).2 (by positivity)
  obtain ⟨hE, he⟩ := wiener_series w (exponentialTerm a) (fun k => (ht k).1) hs
  refine ⟨hE, fun z => ?_⟩
  change circleSeries (fun j => ∑' k, exponentialTerm a k j) z = _
  rw [he, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro k
  rw [exponentialTerm, circleSeries_smul_apply w _ (convolutionPower_bound w a ha k).1,
    circleSeries_convolutionPower w a ha, div_eq_inv_mul]

private theorem coefficientExp_analytic (a : ℤ → ℂ) (ha : ∀ j < 0, a j = 0) :
    (∀ j < 0, coefficientExp a j = 0) ∧ coefficientExp a 0 = Complex.exp (a 0) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [coefficientExp, exponentialTerm, Pi.smul_apply, (analytic_power a ha _).1 j hj,
      smul_zero, tsum_zero]
  · rw [coefficientExp, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    apply tsum_congr
    intro k
    simp only [exponentialTerm, Pi.smul_apply, (analytic_power a ha k).2, smul_eq_mul,
      div_eq_inv_mul]

private def logarithmTerm (u : ℤ → ℂ) (k : ℕ) : ℤ → ℂ :=
  ((-1 : ℂ) ^ k / (k + 1 : ℕ)) • convolutionPower u (k + 1)

private theorem log_series (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (hm : wienerNorm w r < 1) :
    ∃ l : ℤ → ℂ, WienerSummable w l ∧
      ∀ z, circleSeries l z = (Real.log (1 + ‖circleSeries r z‖ ^ 2) : ℂ) := by
  let rstar := reflect r
  let u := convolve r rstar
  have hstar := reflect_mass w r hr
  have hu := convolve_bound w r rstar hr hstar.1
  have hu0 : 0 ≤ wienerNorm w u := tsum_nonneg (inputMass_nonneg w _)
  have hu1 : wienerNorm w u < 1 := by
    refine hu.2.trans_lt ?_
    change wienerNorm w r * wienerNorm w (reflect r) < 1
    rw [hstar.2]
    have hr0 : 0 ≤ wienerNorm w r := tsum_nonneg (inputMass_nonneg w r)
    nlinarith
  have ht (k : ℕ) := wiener_smul_mass w _ (convolutionPower_bound w u hu.1 (k + 1)).1
    ((-1 : ℂ) ^ k / (k + 1 : ℕ))
  have hs : Summable fun k => wienerNorm w (logarithmTerm u k) :=
    ((summable_geometric_of_lt_one hu0 hu1).mul_left (wienerNorm w u)).of_nonneg_of_le
    (fun k => show 0 ≤ wienerNorm w (logarithmTerm u k) from
      tsum_nonneg (inputMass_nonneg w (logarithmTerm u k))) fun k => by
      rw [logarithmTerm, (ht k).2, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        Complex.norm_natCast, ← pow_succ']
      apply (mul_le_mul_of_nonneg_left (convolutionPower_bound w u hu.1 (k + 1)).2
        (by positivity)).trans
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
  obtain ⟨hl, hEval⟩ := wiener_series w (logarithmTerm u) (fun k => (ht k).1) hs
  refine ⟨_, hl, fun z => ?_⟩
  rw [hEval]
  have hnorm : ‖circleSeries r z‖ < 1 := (norm_boundary_le w r hr z).trans_lt hm
  let x := ‖circleSeries r z‖ ^ 2
  have hx : |(-x)| < 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    dsimp [x]
    nlinarith [norm_nonneg (circleSeries r z)]
  have huEval : circleSeries u z = (x : ℂ) := by
    rw [show u = convolve r (reflect r) from rfl, circleSeries_convolve w _ _ hr hstar.1,
      ContinuousMap.mul_apply, circleSeries_reflect w r hr, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hx).neg.tsum_eq
  rw [neg_neg, sub_neg_eq_add] at hlog
  rw [← hlog, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [logarithmTerm, circleSeries_smul_apply w _ (convolutionPower_bound w u hu.1 (k + 1)).1,
    circleSeries_convolutionPower w u hu.1, huEval]
  change (-1 : ℂ) ^ k / (↑(k + 1 : ℕ) : ℂ) * (x : ℂ) ^ (k + 1) =
    ((-((-x) ^ (k + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ)
  push_cast
  rw [show -(x : ℂ) = -1 * (x : ℂ) by ring, mul_pow, pow_succ (-1 : ℂ)]
  ring

private theorem analytic_half (w : Weight) (l : ℤ → ℂ) (hl : WienerSummable w l)
    (he : ∀ z, circleSeries l z = star (circleSeries l z)) :
    ∃ h : ℤ → ℂ, WienerSummable w h ∧ (∀ j < 0, h j = 0) ∧
      (∃ c : ℝ, h 0 = c) ∧
      ∀ z, circleSeries h z + star (circleSeries h z) = -circleSeries l z := by
  have hsum (a : ℤ → ℂ) (ha : WienerSummable w a) : Summable fun j => ‖a j‖ :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  have href : reflect l = l := by
    funext j
    rw [← fourierCoeff_circleSeries _ (hsum _ (reflect_mass w l hl).1),
      ← fourierCoeff_circleSeries _ (hsum _ hl)]
    congr 1
    ext z
    rw [circleSeries_reflect w l hl, ← he]
  let h (j : ℤ) : ℂ := if j = 0 then -l 0 / 2 else if 0 < j then -l j else 0
  have hh : WienerSummable w h := hl.of_nonneg_of_le (inputMass_nonneg w _) fun j => by
    by_cases hj : j = 0
    · subst j
      simp only [h, ite_true, inputMass, norm_div, norm_neg]
      apply mul_le_mul_of_nonneg_right _ (w.nonneg _)
      norm_num
    · by_cases hp : 0 < j
      · simp [inputMass, h, hj, hp]
      · simp [inputMass, h, hj, hp, mul_nonneg, w.nonneg]
  have hcoef (j : ℤ) : h j + reflect h j = -l j := by
    have hr := congrFun href j
    by_cases hj : j = 0
    · subst j
      change star (l 0) = l 0 at hr
      simp [h, reflect, star_div₀, hr]
    · rcases lt_or_gt_of_ne hj with hn | hp
      · have hneg : -j ≠ 0 := neg_ne_zero.mpr hj
        simpa [h, reflect, hj, hn.not_gt, hneg, hn] using congrArg Neg.neg hr
      · have hneg : -j ≠ 0 := neg_ne_zero.mpr hj
        simp [h, reflect, hj, hp, hneg, hp.not_gt]
  refine ⟨h, hh, fun j hj => by simp [h, hj.ne, hj.not_gt], ?_, fun z => ?_⟩
  · refine ⟨(-l 0 / 2).re, ?_⟩
    have hr : star (l 0) = l 0 := by simpa [reflect] using congrFun href 0
    have hi := congrArg Complex.im hr
    have him : (l 0).im = 0 := by simp at hi; linarith
    apply Complex.ext <;> simp [h, him]
  · have heval (j : ℤ) : h j * fourier j z + reflect h j * fourier j z =
        -(l j * fourier j z) := by rw [← add_mul, hcoef, neg_mul]
    have hs (a : ℤ → ℂ) (ha : WienerSummable w a) :
        Summable fun j => a j * fourier j z := by
      apply Summable.of_norm
      simpa [norm_mul, fourier_apply, Circle.norm_coe] using hsum a ha
    rw [← circleSeries_reflect w h hh,
      circleSeries_apply _ (hsum _ hh), circleSeries_apply _ (hsum _ (reflect_mass w h hh).1),
      circleSeries_apply _ (hsum _ hl), ← (hs h hh).tsum_add (hs _ (reflect_mass w h hh).1)]
    simp only [heval, tsum_neg]

/-- The Wiener logarithm and analytic exponential construct the normalized
factor and its analytic inverse on the open weighted Wiener unit ball. -/
theorem wienerOuter_exists (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (hm : wienerNorm w r < 1) : Nonempty (WienerOuter w r) := by
  obtain ⟨l, hl, hlEval⟩ := log_series w r hr hm
  obtain ⟨h, hh, hpos, ⟨c, hc⟩, hhEval⟩ := analytic_half w l hl (fun z => by rw [hlEval]; simp)
  have hn := (wiener_smul_mass w h hh (-1)).1
  have hn' : WienerSummable w (-h) := by simpa using hn
  have hnegSupport (j : ℤ) (hj : j < 0) : (-h) j = 0 := by simp [hpos j hj]
  have hA := coefficientExp_eval w h hh
  have hI := coefficientExp_eval w (-h) hn'
  refine ⟨⟨coefficientExp h, coefficientExp (-h), hA.1, hI.1,
    (coefficientExp_analytic h hpos).1, (coefficientExp_analytic (-h) hnegSupport).1,
    ⟨Real.exp c, Real.exp_pos _, ?_⟩, ?_, ?_⟩⟩
  · rw [(coefficientExp_analytic h hpos).2, hc, Complex.ofReal_exp]
  · intro z
    have hneg : circleSeries (-h) z = -circleSeries h z := by
      simpa using circleSeries_smul_apply w h hh (-1) z
    rw [hI.2, hA.2, hneg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · intro z
    rw [circleSeries_convolve w r _ hr hA.1, ContinuousMap.mul_apply, hA.2, norm_mul, mul_pow]
    have hs : ‖Complex.exp (circleSeries h z)‖ ^ 2 =
        (1 + ‖circleSeries r z‖ ^ 2)⁻¹ := by
      apply Complex.ofReal_injective
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.exp_conj,
        ← Complex.exp_add, ← Complex.star_def, hhEval, hlEval, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by positivity), Complex.ofReal_inv]
    rw [hs]
    have hne : 1 + ‖circleSeries r z‖ ^ 2 ≠ 0 := by positivity
    field_simp

end

end L19
