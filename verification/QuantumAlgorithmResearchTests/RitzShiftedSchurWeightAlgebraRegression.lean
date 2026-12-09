import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPositiveGuard
set_option backward.isDefEq.respectTransparency false
/- Independent strict consumers. Literal
full public types, actual native source casts, and singular/positive boundaries.
No extra limits, axioms, native_decide, numerical promises or source inputs. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
set_option autoImplicit false

private theorem expected_den : ∀ (R Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R), 0<q1ShiftedSchurCommonDen R Y := q1_shifted_schur_common_den_pos

private theorem expected_tau : ∀ (R Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R),
    q1ShiftedSchurScaledTau R Y = 6*(1-Y/R)/(2+Y/R) := q1_shifted_schur_scaled_tau_recipe

private theorem expected_range : ∀ (R Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R),
    0≤q1ShiftedSchurScaledTau R Y ∧ q1ShiftedSchurScaledTau R Y≤12 :=
  q1_shifted_schur_scaled_tau_range

private theorem expected_beta : ∀ (R Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R),
    1-q1ShiftedSchurScaledTau R Y/6 = (R+2*Y)/(2*R+Y) := q1_shifted_schur_scaled_beta

private theorem expected_endpoint : ∀ (R Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R),
    let tau := q1ShiftedSchurScaledTau R Y
    tau*(1+tau/12)/(1+tau/3) =
      q1ShiftedSchurEndpointNumerator R Y/q1ShiftedSchurCommonDen R Y :=
  q1_shifted_schur_endpoint_squared_weight

private theorem expected_difference : ∀ (R X Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R),
    let tau := q1ShiftedSchurScaledTau R Y
    ((1-tau/6)^2/(2*(1+tau/3)))*2*(1-X/R) =
      q1ShiftedSchurDifferenceNumerator R X Y/q1ShiftedSchurCommonDen R Y :=
  q1_shifted_schur_difference_squared_weight

private theorem expected_sum : ∀ (R X Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y≤R),
    let tau := q1ShiftedSchurScaledTau R Y
    2*(tau*(1+tau/12)/(1+tau/3)) +
      ((1-tau/6)^2/(2*(1+tau/3)))*2*(1-X/R) =
      (2*q1ShiftedSchurEndpointNumerator R Y+
        q1ShiftedSchurDifferenceNumerator R X Y)/q1ShiftedSchurCommonDen R Y :=
  q1_shifted_schur_reference_symbol_weight_sum

private theorem expected_nonnegative : ∀ (R X Y : ℝ) (_hR : 0<R)
    (_hX : -R≤X ∧ X≤R) (_hY : -R≤Y ∧ Y≤R),
    0≤q1ShiftedSchurEndpointNumerator R Y ∧
      0≤q1ShiftedSchurDifferenceNumerator R X Y := q1_shifted_schur_proxy_weights_nonneg

private theorem expected_positive_sum : ∀ (R X Y : ℝ) (_hR : 0<R)
    (_hX : -R≤X ∧ X≤R) (_hY : -R≤Y ∧ Y<R),
    0<2*q1ShiftedSchurEndpointNumerator R Y+
      q1ShiftedSchurDifferenceNumerator R X Y := q1_shifted_schur_proxy_weight_sum_pos

private theorem expected_constant_probability : ∀ (R Y : ℝ) (_hR : 0<R)
    (_hY : -R≤Y ∧ Y<R),
    q1ShiftedSchurDifferenceNumerator R R Y=0 ∧
    q1ShiftedSchurEndpointNumerator R Y/
      (2*q1ShiftedSchurEndpointNumerator R Y+
        q1ShiftedSchurDifferenceNumerator R R Y)=1/2 :=
  q1_shifted_schur_positive_constant_probabilities

private theorem expected_zero_constant : ∀ R : ℝ,
    q1ShiftedSchurEndpointNumerator R R=0 ∧
      q1ShiftedSchurDifferenceNumerator R R R=0 := q1_shifted_schur_zero_constant_weights

private theorem expected_beta_zero : ∀ R X : ℝ,
    q1ShiftedSchurDifferenceNumerator R X (-R/2)=0 := q1_shifted_schur_beta_zero_boundary

-- This actual source-to-real bridge must have no positivity/approximation
-- hypotheses, no supplied X/Y/tau, and no supplied weight-word promise.
private theorem expected_produced_casts : ∀ (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ),
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*A^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    let input := q1NodalGreenInput N k l (0,e)
    (q1ShiftedSchurProducedWeight N N.size q 0 input : ℝ) =
      q1ShiftedSchurEndpointNumerator (R:ℝ) (Y:ℝ) ∧
    (q1ShiftedSchurProducedWeight N N.size q 1 input : ℝ) =
      q1ShiftedSchurDifferenceNumerator (R:ℝ) (X:ℝ) (Y:ℝ) ∧
    (q1ShiftedSchurProducedDelta N N.size q 0 input : ℝ) = (R:ℝ)+2*(Y:ℝ) :=
  q1_shifted_schur_produced_scaled_numerators

-- A positive denominator does not imply a positive normalization total:
-- all clipped proxy bounds hold here, and the endpoint fraction is 0, not 1/2.
example : 0 < q1ShiftedSchurCommonDen 1 1 ∧
    2*q1ShiftedSchurEndpointNumerator 1 1+
      q1ShiftedSchurDifferenceNumerator 1 1 1=0 ∧
    q1ShiftedSchurEndpointNumerator 1 1 /
      (2*q1ShiftedSchurEndpointNumerator 1 1+
        q1ShiftedSchurDifferenceNumerator 1 1 1) ≠ 1/2 := by
  norm_num [q1ShiftedSchurCommonDen,q1ShiftedSchurEndpointNumerator,
    q1ShiftedSchurDifferenceNumerator]

-- Actual source: N=1,k=l=0,e=1,q=0. Positive transverse Nyquist survives
-- longitudinal k0. Native graph casts are W0=24,W2=0,delta=-1.
private theorem actual_n1_positive_source :
    (q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1)) : ℝ)=24 ∧
    (q1ShiftedSchurProducedWeight 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,1)) : ℝ)=0 ∧
    (q1ShiftedSchurProducedDelta 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1)) : ℝ)= -1 := by
  have h0 : q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1))=24 ∧
      q1ShiftedSchurProducedDelta 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1))= -1 :=
    q1_shifted_schur_produced_literal_values 1 0 0 1 0 0
  have h1 : q1ShiftedSchurProducedWeight 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,1))=0 ∧
      q1ShiftedSchurProducedDelta 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,1))= -1 :=
    q1_shifted_schur_produced_literal_values 1 0 0 1 0 1
  exact ⟨by exact_mod_cast h0.1,by exact_mod_cast h1.1,by exact_mod_cast h0.2⟩

example :
    let E : ℝ := (q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1)) : ℝ)
    let D : ℝ := (q1ShiftedSchurProducedWeight 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,1)) : ℝ)
    0 < 2*E+D ∧ E/(2*E+D)=1/2 ∧ D/(2*E+D)=0 := by
  dsimp only
  rw [actual_n1_positive_source.1,actual_n1_positive_source.2.1]
  norm_num

-- The two equal endpoint channels each consume the same positive probability.
example : q1ShiftedSchurScaledTau 1 (-1)=12 ∧
    q1ShiftedSchurDifferenceNumerator 1 1 (-1)=0 ∧
    q1ShiftedSchurEndpointNumerator 1 (-1)/
      (2*q1ShiftedSchurEndpointNumerator 1 (-1)+
        q1ShiftedSchurDifferenceNumerator 1 1 (-1))=1/2 := by
  norm_num [q1ShiftedSchurScaledTau,q1ShiftedSchurEndpointNumerator,
    q1ShiftedSchurDifferenceNumerator]

-- tau6: beta/delta zero, but both endpoint rows remain positive.
example : q1ShiftedSchurScaledTau 2 (-1)=6 ∧
    (2:ℝ)+2*(-1)=0 ∧ q1ShiftedSchurDifferenceNumerator 2 (-2) (-1)=0 ∧
    q1ShiftedSchurEndpointNumerator 2 (-1)/q1ShiftedSchurCommonDen 2 (-1)=3 := by
  norm_num [q1ShiftedSchurScaledTau,q1ShiftedSchurEndpointNumerator,
    q1ShiftedSchurDifferenceNumerator,q1ShiftedSchurCommonDen]

-- tau12: signed beta/delta is negative, yet W2 and the difference squared
-- weight are positive. No negative sign may be attached to sqrt(W2).
example : q1ShiftedSchurScaledTau 1 (-1)=12 ∧ (1:ℝ)+2*(-1)<0 ∧
    1-q1ShiftedSchurScaledTau 1 (-1)/6 = -1 ∧
    q1ShiftedSchurDifferenceNumerator 1 (-1) (-1)=2 ∧
    q1ShiftedSchurDifferenceNumerator 1 (-1) (-1)/q1ShiftedSchurCommonDen 1 (-1)=2/5 := by
  norm_num [q1ShiftedSchurScaledTau,q1ShiftedSchurDifferenceNumerator,q1ShiftedSchurCommonDen]

-- At zero transverse literal frequency, the actual source is singular at
-- longitudinal k0 too. Retaining delta=3 does not rescue a zero reference sum.
example :
    (q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,0)) : ℝ)=0 ∧
    (q1ShiftedSchurProducedWeight 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,0)) : ℝ)=0 ∧
    (q1ShiftedSchurProducedDelta 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,0)) : ℝ)=3 := by
  have h0 : q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,0))=0 ∧
      q1ShiftedSchurProducedDelta 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,0))=3 :=
    q1_shifted_schur_produced_literal_values 1 0 0 0 0 0
  have h1 : q1ShiftedSchurProducedWeight 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,0))=0 ∧
      q1ShiftedSchurProducedDelta 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,0))=3 :=
    q1_shifted_schur_produced_literal_values 1 0 0 0 0 1
  exact ⟨by exact_mod_cast h0.1,by exact_mod_cast h1.1,by exact_mod_cast h0.2⟩

-- Literal quantitative periodic gap, including upper-half frequencies.
private theorem expected_periodic_cosine_gap : ∀ (M : ℕ) [NeZero M]
    (nu : Fin M) (_hne : nu≠0),
    8/(M:ℝ)^2 ≤ 1-q1PeriodicCos M nu := q1_frequency_periodic_one_sub_cos_lower

private theorem expected_actual_y_guard : ∀ (N : ℕ) [NeZero N]
    (l : Fin N) (e : Fin 2) (q : ℕ) (_hne : q1AliasIndex N e l≠0)
    (_hprecision : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) < 2/(N:ℝ)^2),
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    Y<R := q1_shifted_schur_actual_y_lt_scale_of_precision

private theorem expected_mesh_precision : ∀ n Q : ℕ,
    let q := Q+2*n+4
    2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) < 2/((2^n:ℕ):ℝ)^2 :=
  q1_shifted_schur_dyadic_gap_precision

private theorem expected_actual_dyadic_y_guard : ∀ (n Q : ℕ)
    (l : Fin (2^n)) (e : Fin 2) (_hne : q1AliasIndex (2^n) e l≠0),
    let q := Q+2*n+4
    let B := q1AngleCosineNumerator (2^n) l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    Y<R := q1_shifted_schur_actual_dyadic_y_lt_scale

-- These consumers select actual nonzero fine transverse labels without
-- evaluating expensive native angle recurrences. The upper-alias label 7
-- is close to cosine +1 and must be covered as well as lower-alias label 1.
example (Q : ℕ) :
    let q := Q+2*2+4
    let B := q1AngleCosineNumerator 4 (3 : Fin 4) q q q
    (2:ℤ)^q*(1-2*(if (1:Fin 2)=1 then 1 else 0))*B < (2:ℤ)^(2*q) :=
  q1_shifted_schur_actual_dyadic_y_lt_scale 2 Q 3 1 (by decide)

example (Q : ℕ) :
    let q := Q+2*2+4
    let B := q1AngleCosineNumerator 4 (1 : Fin 4) q q q
    (2:ℤ)^q*(1-2*(if (0:Fin 2)=1 then 1 else 0))*B < (2:ℤ)^(2*q) :=
  q1_shifted_schur_actual_dyadic_y_lt_scale 2 Q 1 0 (by decide)

-- N=1 still has a nonzero fine transverse Nyquist alias e=1,l=0.
example (Q : ℕ) :
    let q := Q+2*0+4
    let B := q1AngleCosineNumerator 1 (0 : Fin 1) q q q
    (2:ℤ)^q*(1-2*(if (1:Fin 2)=1 then 1 else 0))*B < (2:ℤ)^(2*q) :=
  q1_shifted_schur_actual_dyadic_y_lt_scale 0 Q 0 1 (by decide)

example : q1AliasIndex 1 (0:Fin 2) (0:Fin 1)=0 := by decide

-- Final closure uses actual clipped source ranges and actual produced
-- integers, rather than receiving any proxy value or positivity promise.
private theorem expected_actual_scaled_ranges : ∀ (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ),
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*A^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    0<R ∧ (-R≤X ∧ X≤R) ∧ (-R≤Y ∧ Y≤R) :=
  q1_shifted_schur_actual_scaled_source_ranges

private theorem expected_actual_produced_nonnegative : ∀ (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ),
    let input := q1NodalGreenInput N k l (0,e)
    0≤q1ShiftedSchurProducedWeight N N.size q 0 input ∧
      0≤q1ShiftedSchurProducedWeight N N.size q 1 input :=
  q1_shifted_schur_actual_produced_weights_nonneg

private theorem expected_actual_produced_total_positive : ∀ (n Q : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) (_hne : q1AliasIndex (2^n) e l≠0),
    let q := Q+2*n+4
    let input := q1NodalGreenInput (2^n) k l (0,e)
    0<2*q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0 input+
      q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1 input :=
  q1_shifted_schur_actual_dyadic_produced_total_pos

-- One-cell coarse longitudinal mesh with k=0 and e=1 transverse Nyquist:
-- positivity includes the longitudinal constant, at every requested Q.
example (Q : ℕ) :
    let q := Q+2*0+4
    let input := q1NodalGreenInput 1 0 0 (0,1)
    0<2*q1ShiftedSchurProducedWeight 1 1 q 0 input+
      q1ShiftedSchurProducedWeight 1 1 q 1 input :=
  q1_shifted_schur_actual_dyadic_produced_total_pos 0 Q 0 0 1 (by decide)

-- Also consume the n=1 stage at longitudinal k=0; no giant q-value execution.
example (Q : ℕ) :
    let q := Q+2*1+4
    let input := q1NodalGreenInput 2 0 0 (0,1)
    0<2*q1ShiftedSchurProducedWeight 2 2 q 0 input+
      q1ShiftedSchurProducedWeight 2 2 q 1 input :=
  q1_shifted_schur_actual_dyadic_produced_total_pos 1 Q 0 0 1 (by decide)

-- Upper alias nu=7 on a fine 8-node transverse axis, with longitudinal
-- constant k=0: the near-positive-cosine endpoint still has positive total.
example (Q : ℕ) :
    let q := Q+2*2+4
    let input := q1NodalGreenInput 4 0 3 (0,1)
    0<2*q1ShiftedSchurProducedWeight 4 3 q 0 input+
      q1ShiftedSchurProducedWeight 4 3 q 1 input :=
  q1_shifted_schur_actual_dyadic_produced_total_pos 2 Q 0 3 1 (by decide)

-- Nonnegative weights at any q do not require the positive guard; e=0,l=0
-- is permitted here and should not accidentally require a nonzero transverse label.
example (q : ℕ) :
    let input := q1NodalGreenInput 1 0 0 (0,0)
    0≤q1ShiftedSchurProducedWeight 1 1 q 0 input ∧
      0≤q1ShiftedSchurProducedWeight 1 1 q 1 input :=
  q1_shifted_schur_actual_produced_weights_nonneg 1 0 0 0 q

#print axioms q1_shifted_schur_actual_scaled_source_ranges
#print axioms q1_shifted_schur_actual_produced_weights_nonneg
#print axioms q1_shifted_schur_actual_dyadic_produced_total_pos

#print axioms q1_frequency_periodic_one_sub_cos_lower
#print axioms q1_shifted_schur_actual_y_lt_scale_of_precision
#print axioms q1_shifted_schur_dyadic_gap_precision
#print axioms q1_shifted_schur_actual_dyadic_y_lt_scale

#print axioms q1_shifted_schur_common_den_pos
#print axioms q1_shifted_schur_scaled_tau_recipe
#print axioms q1_shifted_schur_scaled_tau_range
#print axioms q1_shifted_schur_scaled_beta
#print axioms q1_shifted_schur_endpoint_squared_weight
#print axioms q1_shifted_schur_difference_squared_weight
#print axioms q1_shifted_schur_reference_symbol_weight_sum
#print axioms q1_shifted_schur_proxy_weights_nonneg
#print axioms q1_shifted_schur_proxy_weight_sum_pos
#print axioms q1_shifted_schur_positive_constant_probabilities
#print axioms q1_shifted_schur_zero_constant_weights
#print axioms q1_shifted_schur_beta_zero_boundary
#print axioms q1_shifted_schur_produced_scaled_numerators
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
