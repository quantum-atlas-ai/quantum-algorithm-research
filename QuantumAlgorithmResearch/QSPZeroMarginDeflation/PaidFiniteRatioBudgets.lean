import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioStages
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem paid_ratio_live_exp_values (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous.values=
      xs.map (fun x => gaussianSplitExp a x B b) := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous,
    gaussian_pi_split_array_previous,gaussian_extended_split_array_previous,gaussian_loop_scan_split_array_values]
  simp only [gaussian_optimized_split_core_value]

/-- All word premises of the later fee APIs are derived from the original input. -/
theorem paid_finite_ratio_actual_stage_budgets (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (paidFiniteRatioPlan d u t).value
    let A := paidFiniteRatioA d u t
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedFirst d p input).previous.previous.binary.run.values[j.val] (164*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedBins d p input).values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioNegativeValues d p input)[j.val] (128*A) ∧
      |(gaussianScalarDecode p.half (paidRatioNegativeValues d p input)[j.val]).re|≤((p.s+2:ℕ):ℝ)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values[j.val] (128*A)) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioProductValues d p input)[j.val] (293*A)) := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  have hc := paid_finite_ratio_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hk : p.k≤A := hc.2.2.2.2.1
  have ha : p.first≤32*A := hc.2.2.2.2.2.2.2.1
  have hq : p.log≤32*A := hc.2.2.2.2.2.2.2.2.1
  have hlast : p.last≤32*A := hc.2.2.2.2.2.2.2.2.2.2.1
  have hps : p.s=u := congrArg GaussianParameterValues.s (paid_finite_ratio_plan_value d u t)
  have hu : u+2≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hP1 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1 := by
    intro z hz
    exact (hP z hz).trans (sub_le_self _ (by positivity))
  have hpad : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedPadding d p input).values[j.val] (128*A) := by
    intro j
    have h := strict_retained_padding_bits d p input hP1 j
    exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
  have hf := (strict_retained_fft_output_bits p.first p.k (128*A) (strictRetainedPadding d p input).values hpad).1
  have hfirst : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedFirst d p input).previous.previous.binary.run.values[j.val] (164*A) := by
    intro j
    exact ⟨(hf j).1.trans (by omega),(hf j).2.trans (by omega)⟩
  have hp := paid_finite_ratio_actual_prefix_budget d u t input hP
  change ∀ j : Fin (2^p.k),
    GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (p.log+u+3) ∧
    GaussianScalarBits (strictRetainedThird d p input).previous.previous.binary.run.values[j.val] (128*A) ∧
    |(gaussianScalarDecode p.half (strictRetainedThird d p input).previous.previous.binary.run.values[j.val]).re|≤((u+2:ℕ):ℝ) at hp
  have hlog : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (128*A) := by
    intro j
    exact ⟨(hp j).1.1.trans (by omega),(hp j).1.2.trans (by omega)⟩
  -- The sharper log envelope, not its coarse 128A view, supplies the bins.
  have hsmallLog : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedLogs d p input).2.previous.values[j.val] (p.log+u+3) := fun j => (hp j).1
  have hsmallSecond := (strict_retained_fft_output_bits p.log p.k (p.log+u+3) (strictRetainedLogs d p input).2.previous.values hsmallLog).2
  have hsmallBins := strict_retained_half_bins_bits p.k (p.log+2*p.k+(p.log+u+3)+3)
    (strictRetainedSecond d p input).previous.previous.binary.run.values hsmallSecond
  have hbins : ∀ j : Fin (2^p.k), GaussianScalarBits (strictRetainedBins d p input).values[j.val] (128*A) := by
    intro j
    change GaussianScalarBits (gaussianBinaryHalfBins p.k
      (strictRetainedSecond d p input).previous.previous.binary.run.values).values[j.val] (128*A)
    rw [gaussian_binary_half_value]
    exact ⟨(hsmallBins j).1.trans (by omega),(hsmallBins j).2.trans (by omega)⟩
  have hneg : ∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioNegativeValues d p input)[j.val] (128*A) ∧
      |(gaussianScalarDecode p.half (paidRatioNegativeValues d p input)[j.val]).re|≤((p.s+2:ℕ):ℝ) := by
    intro j
    have he : (paidRatioNegativeValues d p input)[j.val]=strictFiniteRatioNegConj
        (strictRetainedThird d p input).previous.previous.binary.run.values[j.val] := by
      simp only [paidRatioNegativeValues,paidRatioNegativeRuns,Vector.getElem_map]
      exact paid_ratio_neg_value _
    rw [he]
    refine ⟨paid_ratio_neg_bits _ _ (hp j).2.1,?_⟩
    have hr := paid_ratio_neg_real p.half (u+2) _ (hp j).2.2
    simpa only [hps] using hr
  have hexp : ∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values[j.val] (128*A) := by
    intro j
    have hs := paid_ratio_split_value_bits p.half (p.s+2) p.last (paidRatioNegativeValues d p input)[j.val] (hneg j).2
    change GaussianScalarBits (gaussianExpLiveSplitArray p.half (p.s+2) p.last (paidRatioNegativeValues d p input)).previous.previous.previous.previous.previous.previous.values[j.val] (128*A)
    rw [paid_ratio_live_exp_values,Vector.getElem_map]
    have hbound : p.last+2*(p.s+2)+3≤128*A := by omega
    exact ⟨hs.1.trans hbound,hs.2.trans hbound⟩
  have hprod : ∀ j : Fin (2^p.k), GaussianScalarBits (paidRatioProductValues d p input)[j.val] (293*A) := by
    intro j
    simp only [paidRatioProductValues,paidRatioProductRuns,Vector.getElem_map,Vector.getElem_ofFn]
    have hw := paid_ratio_live_product_bits (164*A) (128*A) _ _ (hfirst j) (hexp j)
    exact ⟨hw.1.trans (by omega),hw.2.trans (by omega)⟩
  exact ⟨hpad,hfirst,hlog,hbins,hneg,hexp,hprod⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
