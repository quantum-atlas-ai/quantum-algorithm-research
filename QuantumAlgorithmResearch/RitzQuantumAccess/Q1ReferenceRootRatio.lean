import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightAlgebra
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option backward.isDefEq.respectTransparency false
/-! candidate: the inverse-reference-root ratio for the EXISTING
equal-fine-axis, single-transverse shifted-Schur model. The reference symbol
below is literally its two endpoint rows plus its weighted difference row.
Theorems here are real scalar algebra. Actual native-source readback/precision
guards and a paid root-producing word remain separate consumers.

Frozen for serial checking. No arbitrary aspect-ratio or two-transverse-shift claim is made.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootRatio

set_option autoImplicit false

noncomputable def numerator (R Y : ℝ) : ℝ :=
  3*R*(R-Y)*(4*R-Y)

noncomputable def denominator (R X Y : ℝ) : ℝ :=
  2*(2*q1ShiftedSchurEndpointNumerator R Y+
    q1ShiftedSchurDifferenceNumerator R X Y)

/-- The original unit-material reference symbol, with the original scaled
single-transverse tau. In particular the edge row includes 2*(1-X/R). -/
noncomputable def referenceSymbol (R X Y : ℝ) : ℝ :=
  let tau := q1ShiftedSchurScaledTau R Y
  2*(tau*(1+tau/12)/(1+tau/3))+
    ((1-tau/6)^2/(2*(1+tau/3)))*2*(1-X/R)

theorem denominator_pos (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    0<denominator R X Y := by
  unfold denominator
  exact mul_pos (by norm_num)
    (q1_shifted_schur_proxy_weight_sum_pos R X Y hR hX hY)

/-- A polynomial certificate for the sharp 5/16 upper bound. -/
theorem ratio_bound_certificate (R X Y : ℝ) :
    5*denominator R X Y-16*numerator R Y =
      108*R*(R-Y)*(R+Y)+10*q1ShiftedSchurDifferenceNumerator R X Y := by
  unfold denominator numerator q1ShiftedSchurEndpointNumerator
  ring

theorem ratio_bounds (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    0≤numerator R Y/denominator R X Y ∧
      numerator R Y/denominator R X Y≤5/16 ∧
      numerator R Y/denominator R X Y<1 := by
  have hd := denominator_pos R X Y hR hX hY
  have hRY : 0<R-Y := sub_pos.mpr hY.2
  have h4 : 0<4*R-Y := by linarith [hY.2]
  have hn : 0≤numerator R Y := by
    unfold numerator
    positivity
  have hsum : 0≤R+Y := by linarith [hY.1]
  have hrem : 0≤108*R*(R-Y)*(R+Y) := by positivity
  have hw := (q1_shifted_schur_proxy_weights_nonneg R X Y hR hX
    ⟨hY.1,hY.2.le⟩).2
  have hcross : 16*numerator R Y≤5*denominator R X Y := by
    have he := ratio_bound_certificate R X Y
    linarith
  have hub : numerator R Y/denominator R X Y≤5/16 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hcross]
  exact ⟨div_nonneg hn hd.le,hub,by linarith⟩

/-- The precise nonsaturation guard required by the existing fractional
greedy root graph. It concerns Num and Den themselves, not only a quotient. -/
theorem numerator_lt_denominator (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    numerator R Y<denominator R X Y := by
  have hd := denominator_pos R X Y hR hX hY
  have h := (div_lt_iff₀ hd).mp (ratio_bounds R X Y hR hX hY).2.2
  simpa only [one_mul] using h

/-- This is the existing WeightAlgebra readback, not a supplied reference
symbol or an inverse oracle. -/
theorem reference_symbol_readback (R X Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    referenceSymbol R X Y =
      (2*q1ShiftedSchurEndpointNumerator R Y+
        q1ShiftedSchurDifferenceNumerator R X Y)/
          q1ShiftedSchurCommonDen R Y := by
  exact q1_shifted_schur_reference_symbol_weight_sum R X Y hR hY

theorem reference_symbol_pos (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    0<referenceSymbol R X Y := by
  rw [reference_symbol_readback R X Y hR ⟨hY.1,hY.2.le⟩]
  exact div_pos (q1_shifted_schur_proxy_weight_sum_pos R X Y hR hX hY)
    (q1_shifted_schur_common_den_pos R Y hR ⟨hY.1,hY.2.le⟩)

private theorem tau_common_den (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    q1ShiftedSchurScaledTau R Y*q1ShiftedSchurCommonDen R Y =
      2*numerator R Y := by
  have h2 : 0<2*R+Y := by linarith [hY.1]
  have hn : R*2+Y ≠ 0 := by linarith [h2]
  unfold q1ShiftedSchurScaledTau q1ShiftedSchurCommonDen numerator
  field_simp [h2.ne',hn]
  ring

/-- The target squared mean is exactly Num/Den, including both the factor
two in Den and the retained R in Num. -/
theorem tau_reference_ratio (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    q1ShiftedSchurScaledTau R Y/(4*referenceSymbol R X Y) =
      numerator R Y/denominator R X Y := by
  let T := 2*q1ShiftedSchurEndpointNumerator R Y+
    q1ShiftedSchurDifferenceNumerator R X Y
  let D := q1ShiftedSchurCommonDen R Y
  have ht : 0<T := q1_shifted_schur_proxy_weight_sum_pos R X Y hR hX hY
  have hd : 0<D := q1_shifted_schur_common_den_pos R Y hR ⟨hY.1,hY.2.le⟩
  rw [reference_symbol_readback R X Y hR ⟨hY.1,hY.2.le⟩]
  change q1ShiftedSchurScaledTau R Y/(4*(T/D)) = numerator R Y/(2*T)
  have hc : q1ShiftedSchurScaledTau R Y/(4*(T/D)) =
      (q1ShiftedSchurScaledTau R Y*D)/(4*T) := by
    field_simp [ht.ne',hd.ne']
  rw [hc]
  have he : q1ShiftedSchurScaledTau R Y*D=2*numerator R Y :=
    tau_common_den R Y hR ⟨hY.1,hY.2.le⟩
  rw [he]
  field_simp [ht.ne']
  ring

theorem reference_root_mean_square (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    (Real.sqrt (q1ShiftedSchurScaledTau R Y/referenceSymbol R X Y)/2)^2 =
      numerator R Y/denominator R X Y := by
  have ht := (q1_shifted_schur_scaled_tau_range R Y hR ⟨hY.1,hY.2.le⟩).1
  have hs := reference_symbol_pos R X Y hR hX hY
  calc
    (Real.sqrt (q1ShiftedSchurScaledTau R Y/referenceSymbol R X Y)/2)^2 =
        q1ShiftedSchurScaledTau R Y/(4*referenceSymbol R X Y) := by
      rw [div_pow,Real.sq_sqrt (div_nonneg ht hs.le)]
      field_simp [hs.ne']
      ring
    _ = numerator R Y/denominator R X Y := tau_reference_ratio R X Y hR hX hY

/-- The positive amplitude, not merely its square, is the fractional root
that the native unsigned root graph must approximate. -/
theorem reference_root_mean (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    Real.sqrt (q1ShiftedSchurScaledTau R Y/referenceSymbol R X Y)/2 =
      Real.sqrt (numerator R Y/denominator R X Y) := by
  have hs := reference_root_mean_square R X Y hR hX hY
  have hp := (ratio_bounds R X Y hR hX hY).1
  have hsq := Real.sq_sqrt hp
  have hl : 0 ≤ Real.sqrt (q1ShiftedSchurScaledTau R Y/referenceSymbol R X Y)/2 :=
    div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hr := Real.sqrt_nonneg (numerator R Y/denominator R X Y)
  nlinarith only [hs,hsq,hl,hr]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootRatio
