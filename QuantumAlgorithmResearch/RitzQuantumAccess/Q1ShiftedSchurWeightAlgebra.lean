import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-! Actual shifted-Schur reference weights and denominator algebra.

This is the equal-fine-axis 2D stage: the transverse axis has 2N nodes and
its literal full cosine is y=Y/R. The coarse longitudinal cosine is x=X/R.
It neither covers arbitrary aspect ratios nor sums of two transverse shifts.
The expressions below are precisely the real casts of the produced integer
W0/W2 after q1_shifted_schur_produced_literal_values. No phase or normalization
circuit is asserted. The companion Q1ShiftedSchurPositiveGuard proves Y<R from the
actual nonzero transverse frequency and a mesh-dependent native error guard.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
set_option autoImplicit false

noncomputable def q1ShiftedSchurScaledTau (R Y : ℝ) : ℝ := 6*(R-Y)/(2*R+Y)
noncomputable def q1ShiftedSchurCommonDen (R Y : ℝ) : ℝ := R*(2*R+Y)*(4*R-Y)
noncomputable def q1ShiftedSchurEndpointNumerator (R Y : ℝ) : ℝ :=
  3*R*(R-Y)*(5*R+Y)
noncomputable def q1ShiftedSchurDifferenceNumerator (R X Y : ℝ) : ℝ :=
  (R+2*Y)^2*(R-X)

private theorem scaled_den_factors (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) : 0<2*R+Y ∧ 0<4*R-Y := by
  constructor <;> linarith [hY.1,hY.2]

/-- The denominator retained for the reference symbol and inverse-root mean
is positive even at tau=0 and when the beta numerator vanishes. -/
theorem q1_shifted_schur_common_den_pos (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) : 0<q1ShiftedSchurCommonDen R Y := by
  have h := scaled_den_factors R Y hR hY
  exact mul_pos (mul_pos hR h.1) h.2

/-- The scaled recipe is exactly the original single-transverse shift. -/
theorem q1_shifted_schur_scaled_tau_recipe (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    q1ShiftedSchurScaledTau R Y = 6*(1-Y/R)/(2+Y/R) := by
  have h2 := (scaled_den_factors R Y hR hY).1
  have hn : 2+Y/R ≠ 0 := by
    have he : 2+Y/R = (2*R+Y)/R := by field_simp [hR.ne']
    rw [he]
    exact (div_pos h2 hR).ne'
  unfold q1ShiftedSchurScaledTau
  field_simp [hR.ne',h2.ne',hn]

/-- There is one transverse fine direction, hence tau is at most 12 here. -/
theorem q1_shifted_schur_scaled_tau_range (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    0≤q1ShiftedSchurScaledTau R Y ∧ q1ShiftedSchurScaledTau R Y≤12 := by
  have h2 := (scaled_den_factors R Y hR hY).1
  constructor
  · exact div_nonneg (by nlinarith [hY.2]) h2.le
  · unfold q1ShiftedSchurScaledTau
    apply (div_le_iff₀ h2).mpr
    linarith [hY.1]

/-- The signed delta really is the beta numerator; its positive denominator
is 2R+Y. It is not an additional phase on sqrt(s1). -/
theorem q1_shifted_schur_scaled_beta (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    1-q1ShiftedSchurScaledTau R Y/6 = (R+2*Y)/(2*R+Y) := by
  have h2 := (scaled_den_factors R Y hR hY).1
  unfold q1ShiftedSchurScaledTau
  have hn : R*2+Y ≠ 0 := by nlinarith
  field_simp [h2.ne',hn]
  ring

/-- Common-denominator identity for either physical endpoint squared row. -/
theorem q1_shifted_schur_endpoint_squared_weight (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    let tau := q1ShiftedSchurScaledTau R Y
    tau*(1+tau/12)/(1+tau/3) =
      q1ShiftedSchurEndpointNumerator R Y/q1ShiftedSchurCommonDen R Y := by
  have hh := scaled_den_factors R Y hR hY
  have ha : 1+q1ShiftedSchurScaledTau R Y/3 = (4*R-Y)/(2*R+Y) := by
    unfold q1ShiftedSchurScaledTau
    have hn : R*2+Y ≠ 0 := by nlinarith [hh.1]
    field_simp [hh.1.ne',hn]
    ring
  dsimp only
  rw [ha]
  unfold q1ShiftedSchurScaledTau q1ShiftedSchurEndpointNumerator q1ShiftedSchurCommonDen
  have hn : R*2+Y ≠ 0 := by nlinarith [hh.1]
  have hp : R*Y*2+R^2*8-Y^2 ≠ 0 := by
    have hpos := mul_pos hh.1 hh.2
    nlinarith
  field_simp [hR.ne',hh.1.ne',hh.2.ne',hn,hp]; ring

/-- The difference channel includes its actual |z-1|²=2(1-x) factor.
W2/den is a row weight, not the coefficient s1 of the whole edge matrix. -/
theorem q1_shifted_schur_difference_squared_weight (R X Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    let tau := q1ShiftedSchurScaledTau R Y
    ((1-tau/6)^2/(2*(1+tau/3)))*2*(1-X/R) =
      q1ShiftedSchurDifferenceNumerator R X Y/q1ShiftedSchurCommonDen R Y := by
  have hh := scaled_den_factors R Y hR hY
  have ha : 1+q1ShiftedSchurScaledTau R Y/3 = (4*R-Y)/(2*R+Y) := by
    unfold q1ShiftedSchurScaledTau
    have hn : R*2+Y ≠ 0 := by nlinarith [hh.1]
    field_simp [hh.1.ne',hn]
    ring
  dsimp only
  rw [q1_shifted_schur_scaled_beta R Y hR hY,ha]
  unfold q1ShiftedSchurDifferenceNumerator q1ShiftedSchurCommonDen
  have hn : R*2+Y ≠ 0 := by nlinarith [hh.1]
  have hp : R*Y*2+R^2*8-Y^2 ≠ 0 := by
    have hpos := mul_pos hh.1 hh.2
    nlinarith
  field_simp [hR.ne',hh.1.ne',hh.2.ne',hn,hp]

/-- The actual unit-material reference symbol is the sum of all three row
weights. Canceling their denominator for PREP does not discard it for X. -/
theorem q1_shifted_schur_reference_symbol_weight_sum (R X Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y≤R) :
    let tau := q1ShiftedSchurScaledTau R Y
    2*(tau*(1+tau/12)/(1+tau/3)) +
      ((1-tau/6)^2/(2*(1+tau/3)))*2*(1-X/R) =
      (2*q1ShiftedSchurEndpointNumerator R Y+
        q1ShiftedSchurDifferenceNumerator R X Y)/q1ShiftedSchurCommonDen R Y := by
  dsimp only
  rw [q1_shifted_schur_endpoint_squared_weight R Y hR hY,
    q1_shifted_schur_difference_squared_weight R X Y hR hY]
  ring

/-- Proxy weights are nonnegative on the clipped source range. -/
theorem q1_shifted_schur_proxy_weights_nonneg (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y≤R) :
    0≤q1ShiftedSchurEndpointNumerator R Y ∧
      0≤q1ShiftedSchurDifferenceNumerator R X Y := by
  unfold q1ShiftedSchurEndpointNumerator q1ShiftedSchurDifferenceNumerator
  constructor
  · have hRY : 0≤R-Y := by linarith [hY.2]
    have h5 : 0≤5*R+Y := by linarith [hY.1]
    positivity
  · exact mul_nonneg (sq_nonneg _) (by linarith [hX.2])

/-- Actual positive-shift normalization still needs Y<R. Clipping bounds
alone permit Y=R and both weights zero at longitudinal k0. -/
theorem q1_shifted_schur_proxy_weight_sum_pos (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    0<2*q1ShiftedSchurEndpointNumerator R Y+
      q1ShiftedSchurDifferenceNumerator R X Y := by
  have h0 : 0<q1ShiftedSchurEndpointNumerator R Y := by
    unfold q1ShiftedSchurEndpointNumerator
    have hRY : 0<R-Y := sub_pos.mpr hY.2
    have h5 : 0<5*R+Y := by linarith [hY.1]
    positivity
  have h2 := (q1_shifted_schur_proxy_weights_nonneg R X Y hR hX ⟨hY.1,hY.2.le⟩).2
  linarith

/-- Literal positive longitudinal k0 has two endpoint channels, each with
probability 1/2. It cannot be an invalid constant dummy. -/
theorem q1_shifted_schur_positive_constant_probabilities (R Y : ℝ) (hR : 0<R)
    (hY : -R≤Y ∧ Y<R) :
    q1ShiftedSchurDifferenceNumerator R R Y=0 ∧
    q1ShiftedSchurEndpointNumerator R Y/
      (2*q1ShiftedSchurEndpointNumerator R Y+
        q1ShiftedSchurDifferenceNumerator R R Y)=1/2 := by
  have h0 : 0<q1ShiftedSchurEndpointNumerator R Y := by
    unfold q1ShiftedSchurEndpointNumerator
    have hRY : 0<R-Y := sub_pos.mpr hY.2
    have h5 : 0<5*R+Y := by linarith [hY.1]
    positivity
  have h2 : q1ShiftedSchurDifferenceNumerator R R Y=0 := by
    simp [q1ShiftedSchurDifferenceNumerator]
  refine ⟨h2,?_⟩
  rw [h2,add_zero]
  field_simp [h0.ne']

/-- At tau=0 the joint k0 proxy really has zero total reference symbol. -/
theorem q1_shifted_schur_zero_constant_weights (R : ℝ) :
    q1ShiftedSchurEndpointNumerator R R=0 ∧
      q1ShiftedSchurDifferenceNumerator R R R=0 := by
  simp [q1ShiftedSchurEndpointNumerator,q1ShiftedSchurDifferenceNumerator]

/-- At tau=6, Y=-R/2: the beta difference channel is zero, endpoints remain.
This is a scalar identity, not permission to drop any positive-shift input. -/
theorem q1_shifted_schur_beta_zero_boundary (R X : ℝ) :
    q1ShiftedSchurDifferenceNumerator R X (-R/2)=0 := by
  unfold q1ShiftedSchurDifferenceNumerator
  ring

/-- Explicit consumer of the actual native source readback: these real
polynomials are the produced integer weights, rather than arbitrary supplied
numerators. The preceding denominator and row identities therefore apply to
this very source once its clipped cosine bounds are instantiated. -/
theorem q1_shifted_schur_produced_scaled_numerators (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) :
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
    (q1ShiftedSchurProducedDelta N N.size q 0 input : ℝ) = (R:ℝ)+2*(Y:ℝ) := by
  have h0 := q1_shifted_schur_produced_literal_values N k l e q (0 : Fin 2)
  have h1 := q1_shifted_schur_produced_literal_values N k l e q (1 : Fin 2)
  dsimp only at h0 h1 ⊢
  refine ⟨?_,?_,?_⟩
  · rw [h0.1]
    simp only [ite_true]
    unfold q1ShiftedSchurEndpointNumerator
    push_cast
    ring
  · rw [h1.1]
    simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false]
    unfold q1ShiftedSchurDifferenceNumerator
    push_cast
    ring
  · rw [h0.2]
    push_cast
    ring

end QuantumAlgorithmResearch.RitzQuantumAccess
