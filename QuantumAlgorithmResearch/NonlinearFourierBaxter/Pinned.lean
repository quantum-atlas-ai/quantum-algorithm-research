import QuantumAlgorithmResearch.NonlinearFourierBaxter.Wiener
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach

namespace L19

noncomputable section

open scoped ENNReal

/-- The absolute summability of weighted Fourier coefficients. -/
abbrev WienerSummable (w : Weight) (a : ℤ → ℂ) := Summable (inputMass w a)

private abbrev CoeffL1 := lp (fun _ : ℤ => ℂ) (1 : ℝ≥0∞)

private theorem norm_coeffL1 (a : CoeffL1) : ‖a‖ = ∑' j, ‖a j‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by simp) a

private theorem w_ne_zero (w : Weight) (j : ℤ) : (w.value j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (w.one_le j)))

private def unpack (w : Weight) (a : CoeffL1) (j : ℤ) : ℂ := a j / w.value j

private theorem mass_unpack (w : Weight) (a : CoeffL1) (j : ℤ) :
    inputMass w (unpack w a) j = ‖a j‖ := by
  have hj : 0 < w.value j := zero_lt_one.trans_le (w.one_le j)
  rw [inputMass, unpack, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj,
    div_mul_cancel₀ _ hj.ne']

private theorem summable_unpack (w : Weight) (a : CoeffL1) :
    WienerSummable w (unpack w a) := by
  have h := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by simp)).mp (lp.memℓp a)
  refine h.congr fun i => ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, mass_unpack]

private def pack (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) : CoeffL1 :=
  ⟨fun j => a j * w.value j, memℓp_gen (by
    refine ha.congr fun i => ?_
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, w.nonneg, inputMass])⟩

private theorem unpack_pack (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) :
    unpack w (pack w a ha) = a := by
  funext j
  exact mul_div_cancel_right₀ _ (w_ne_zero w j)

private theorem norm_pack (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) :
    ‖pack w a ha‖ = wienerNorm w a := by
  calc
    ‖pack w a ha‖ = ∑' j, inputMass w (unpack w (pack w a ha)) j := by
      simp only [norm_coeffL1, mass_unpack]
    _ = wienerNorm w a := by rw [unpack_pack, wienerNorm]

private theorem norm_unpack (w : Weight) (a : CoeffL1) :
    wienerNorm w (unpack w a) = ‖a‖ := by
  simp only [wienerNorm, mass_unpack, norm_coeffL1]

private theorem unpack_add (w : Weight) (a b : CoeffL1) :
    unpack w (a + b) = unpack w a + unpack w b := by
  funext j
  simp [unpack, add_div]

private theorem unpack_smul (w : Weight) (c : ℂ) (a : CoeffL1) :
    unpack w (c • a) = c • unpack w a := by
  funext j
  simp [unpack, lp.coeFn_smul, mul_div_assoc, smul_eq_mul]

private theorem unpack_sub (w : Weight) (a b : CoeffL1) :
    unpack w (a - b) = unpack w a - unpack w b := by
  funext j
  simp [unpack, sub_div]

private theorem unpack_injective (w : Weight) : Function.Injective (unpack w) := by
  intro a b hab
  apply lp.ext
  funext j
  have h := congrFun hab j
  change a j / (w.value j : ℂ) = b j / (w.value j : ℂ) at h
  exact (div_left_inj' (w_ne_zero w j)).mp h

private theorem convolve_add_right (w : Weight) (r a b : ℤ → ℂ)
    (hr : WienerSummable w r) (ha : WienerSummable w a) (hb : WienerSummable w b) :
    convolve r (a + b) = convolve r a + convolve r b := by
  funext j
  simpa only [convolve, Pi.add_apply, mul_add] using
    (summable_convolution_terms w r a hr ha j).of_norm.tsum_add
      (summable_convolution_terms w r b hr hb j).of_norm

private theorem convolve_smul_right (r a : ℤ → ℂ) (c : ℂ) :
    convolve r (c • a) = c • convolve r a := by
  funext j
  simp only [convolve, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  apply tsum_congr
  intro i
  ring

private theorem project_add (P : ℤ → Prop) (a b : ℤ → ℂ) :
    project P (a + b) = project P a + project P b := by
  funext j
  by_cases h : P j <;> simp [project, h]

private theorem project_smul (P : ℤ → Prop) (c : ℂ) (a : ℤ → ℂ) :
    project P (c • a) = c • project P a := by
  funext j
  by_cases h : P j <;> simp [project, h]

private def cutTMap (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r) (n : ℤ) :
    CoeffL1 →L[ℂ] CoeffL1 :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        pack w (cutT r n (unpack w a)) (cutT_bound w r _ n hr (summable_unpack w a)).1
      map_add' := fun a b => unpack_injective w (by
        simp only [unpack_pack, unpack_add, cutT, convolve_add_right w r _ _ hr
          (summable_unpack w a) (summable_unpack w b), project_add])
      map_smul' := fun c a => unpack_injective w (by
        simp only [RingHom.id_apply, unpack_pack, unpack_smul, cutT, convolve_smul_right,
          project_smul]) }
    (wienerNorm w r) (fun a => by
      change ‖pack w (cutT r n (unpack w a))
        (cutT_bound w r _ n hr (summable_unpack w a)).1‖ ≤ _
      rw [norm_pack, ← norm_unpack w a]
      exact (cutT_bound w r _ n hr (summable_unpack w a)).2)

private theorem cutTMap_apply (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (n : ℤ) (a : CoeffL1) :
    unpack w (cutTMap w r hr n a) = cutT r n (unpack w a) :=
  unpack_pack _ _ (cutT_bound w r _ n hr (summable_unpack w a)).1

private def cutCMap (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r) (n : ℤ) :
    CoeffL1 →L[ℂ] CoeffL1 :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        pack w (cutC r n (unpack w a)) (cutC_bound w r _ n hr (summable_unpack w a)).1
      map_add' := fun a b => unpack_injective w (by
        have ha := (cutT_bound w r _ n hr (summable_unpack w a)).1
        have hb := (cutT_bound w r _ n hr (summable_unpack w b)).1
        have hT : cutT r n (unpack w a + unpack w b) =
            cutT r n (unpack w a) + cutT r n (unpack w b) := by
          simp only [cutT, convolve_add_right w r _ _ hr (summable_unpack w a)
            (summable_unpack w b), project_add]
        simp only [unpack_pack, unpack_add, cutC, hT, convolve_add_right w (reflect r) _ _
          (reflect_mass w r hr).1 ha hb, project_add])
      map_smul' := fun c a => unpack_injective w (by
        simp only [RingHom.id_apply, unpack_pack, unpack_smul, cutC, cutT,
          convolve_smul_right, project_smul]) }
    (wienerNorm w r ^ 2) (fun a => by
      change ‖pack w (cutC r n (unpack w a))
        (cutC_bound w r _ n hr (summable_unpack w a)).1‖ ≤ _
      rw [norm_pack, ← norm_unpack w a]
      exact (cutC_bound w r _ n hr (summable_unpack w a)).2)

private theorem cutCMap_apply (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (n : ℤ) (a : CoeffL1) :
    unpack w (cutCMap w r hr n a) = cutC r n (unpack w a) :=
  unpack_pack _ _ (cutC_bound w r _ n hr (summable_unpack w a)).1

private theorem norm_cutCMap_apply (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (n : ℤ) (a : CoeffL1) : ‖cutCMap w r hr n a‖ ≤ wienerNorm w r ^ 2 * ‖a‖ := by
  rw [← norm_unpack w (cutCMap w r hr n a), cutCMap_apply, ← norm_unpack w a]
  exact (cutC_bound w r _ n hr (summable_unpack w a)).2

private def evalCoeff (w : Weight) (j : ℤ) : CoeffL1 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => unpack w a j
      map_add' := fun a b => congrFun (unpack_add w a b) j
      map_smul' := fun c a => congrFun (unpack_smul w c a) j }
    1 (fun a => by
      change ‖unpack w a j‖ ≤ 1 * ‖a‖
      rw [one_mul, ← norm_unpack w a]
      exact (le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)).trans
        ((summable_unpack w a).le_tsum j fun i _ => inputMass_nonneg w _ i))

private def delta : CoeffL1 := lp.single 1 0 1

private theorem unpack_delta (w : Weight) : unpack w delta = e₀ := by
  funext j
  by_cases h : j = 0
  · subst j
    simp [unpack, delta, e₀, w.zero]
  · simp [unpack, delta, lp.single_apply, e₀, h]

private def neumannTerm (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r) (n : ℤ) :
    ℕ → CoeffL1
  | 0 => delta
  | k + 1 => -(cutCMap w r hr n (neumannTerm w r hr n k))

/-- The absolutely convergent Neumann series solves the weighted pinned equation.
The terminal coefficient is the alternating sum of the actual operator iterates. -/
theorem pinned_exists_iterate (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) (hm : wienerNorm w r < 1) (n : ℤ) :
    ∃ X : ℤ → ℂ, WienerSummable w X ∧
      X = e₀ - cutC r n X ∧
      wienerNorm w X ≤ (1 - wienerNorm w r ^ 2)⁻¹ ∧
      cutT r n X n = ∑' k : ℕ, (-1 : ℂ) ^ k * cutT r n ((cutC r n)^[k] e₀) n := by
  let v := neumannTerm w r hr n
  let m := wienerNorm w r
  let C := cutCMap w r hr n
  let f := (evalCoeff w n).comp (cutTMap w r hr n)
  have hm0 : 0 ≤ m := tsum_nonneg (inputMass_nonneg w r)
  have hm2 : m ^ 2 < 1 := by dsimp [m] at *; nlinarith
  have hnorm (k : ℕ) : ‖v k‖ ≤ (m ^ 2) ^ k := by
    induction k with
    | zero => simp [v, neumannTerm, delta, lp.norm_single]
    | succ k hk =>
      rw [show v (k + 1) = -(C (v k)) from rfl, norm_neg, pow_succ']
      exact (norm_cutCMap_apply w r hr n (v k)).trans
        (mul_le_mul_of_nonneg_left hk (sq_nonneg m))
  have hgeo := hasSum_geometric_of_lt_one (sq_nonneg m) hm2
  have hn := hgeo.summable.of_nonneg_of_le (fun k => norm_nonneg (v k)) hnorm
  have hs := hn.of_norm
  let x := ∑' k, v k
  have hx : x = delta - C x := by
    have htail : (∑' k, v (k + 1)) = -(C x) := by
      simp only [show ∀ k, v (k + 1) = -(C (v k)) from fun _ => rfl, tsum_neg]
      rw [C.map_tsum hs]
    have h := hs.sum_add_tsum_nat_add 1
    change (∑ k ∈ Finset.range 1, v k) + (∑' k, v (k + 1)) = x at h
    rw [Finset.sum_range_one, htail] at h
    exact (sub_eq_add_neg delta (C x)).trans h |>.symm
  have he (k : ℕ) : unpack w (v k) = (-1 : ℂ) ^ k • (cutC r n)^[k] e₀ := by
    induction k with
    | zero => simpa [v, neumannTerm] using unpack_delta w
    | succ k hk =>
      rw [show v (k + 1) = -(C (v k)) from rfl, ← neg_one_smul ℂ (C (v k)),
        unpack_smul, cutCMap_apply, hk, Function.iterate_succ_apply', pow_succ']
      simp only [cutC, cutT, convolve_smul_right, project_smul, mul_smul]
  refine ⟨unpack w x, summable_unpack w x, ?_, ?_, ?_⟩
  · calc
      unpack w x = unpack w (delta - C x) := congrArg (unpack w) hx
      _ = _ := by rw [unpack_sub, unpack_delta, cutCMap_apply]
  · rw [norm_unpack]
    exact (norm_tsum_le_tsum_norm hn).trans
      ((hn.tsum_le_tsum hnorm hgeo.summable).trans_eq hgeo.tsum_eq)
  · have hf (a : CoeffL1) : f a = cutT r n (unpack w a) n :=
      congrFun (cutTMap_apply w r hr n a) n
    rw [← hf, f.map_tsum hs]
    apply tsum_congr
    intro k
    rw [hf, he]
    simp [cutT, convolve_smul_right, project_smul, smul_eq_mul]

end

end L19
