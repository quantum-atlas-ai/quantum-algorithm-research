import QuantumAlgorithmResearch.DenseHistory.MidpointQuadrature
import QuantumAlgorithmResearch.DenseHistory.SincClockBounds
/-! The continuous scaled sinc window and its literal midpoint clock.
The local orbit regularity is an input here and is derived for Hermitian
Hamiltonians in the physical consumer. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def sincPower (m : ℕ) (u : ℝ) : ℝ := (Real.sinc u)^(2*m)

def clockTime (S u : ℝ) : ℝ := S*(4*u-2)/2

def staticIntegrand (a : Dynamics E) (m : ℕ) (S : ℝ) (x : E) (u : ℝ) : E :=
  sincPower m (4*u-2) • a.flow (clockTime S u) x

def primitiveIntegrand (a : Dynamics E) (m : ℕ) (S : ℝ) (x : E) (u v : ℝ) : E :=
  (-(4*u-2)/2 * sincPower m (4*u-2)) • a.flow (v*clockTime S u) x

def continuousFilteredClock (a : Dynamics E) (m : ℕ) (g T S : ℝ) (x : E) : E :=
  g • (T • (∫ u in (0 : ℝ)..1, staticIntegrand a m S x u) +
    S • (a.flow T (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primitiveIntegrand a m S x u v) -
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primitiveIntegrand a m S x u v)))

/-- At the paper's `S=4m/Δ`, `g=4/A_m`, this is exactly its normalized sinc kernel. -/
def scaledSincKernel (m : ℕ) (g S s : ℝ) : ℝ :=
  g/(2*S) * sincPower m (2*s/S)

omit [CompleteSpace E] in
theorem staticIntegrand_continuous (a : Dynamics E) (m : ℕ) (S : ℝ) (x : E) :
    Continuous (staticIntegrand a m S x) := by
  change Continuous (fun u => (Real.sinc (4*u-2))^(2*m) • a.flow (S*(4*u-2)/2) x)
  exact ((Real.continuous_sinc.comp (by fun_prop)).pow _).smul
    ((a.continuous_orbit x).comp (by fun_prop))

omit [CompleteSpace E] in
theorem primitiveIntegrand_continuous (a : Dynamics E) (m : ℕ) (S : ℝ) (x : E) :
    Continuous (primitiveIntegrand a m S x).uncurry := by
  apply Continuous.smul
  · exact (by fun_prop : Continuous (fun p : ℝ × ℝ => -(4*p.1-2)/2)).mul
      ((Real.continuous_sinc.comp (by fun_prop)).pow _)
  · exact (a.continuous_orbit x).comp (by dsimp [clockTime]; fun_prop)

theorem scaledSincKernel_continuous (m : ℕ) (g S : ℝ) :
    Continuous (scaledSincKernel m g S) :=
  continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).pow _)

omit [CompleteSpace E] in
/-- Scaling the inner integral is valid at positive, negative and zero time. -/
theorem timeIntegral_unit (a : Dynamics E) (s : ℝ) (x : E) :
    a.timeIntegral s x = s • ∫ v in (0 : ℝ)..1, a.flow (v*s) x := by
  simpa [Dynamics.timeIntegral] using
    (intervalIntegral.smul_integral_comp_mul_right (fun t => a.flow t x) s
      (a := (0 : ℝ)) (b := 1)).symm

omit [CompleteSpace E] in
private theorem scaled_window_integral (m : ℕ) (g S : ℝ) (hS : S ≠ 0) (F : ℝ → E) :
    (∫ s in -S..S, scaledSincKernel m g S s • F s) =
      g • ∫ u in (0 : ℝ)..1, sincPower m (4*u-2) • F (clockTime S u) := by
  have h := intervalIntegral.smul_integral_comp_mul_sub
    (fun s => scaledSincKernel m g S s • F s) (2*S) S
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_sub, mul_one, show 2*S-S = S by ring] at h
  rw [← h, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [scaledSincKernel, smul_smul, smul_smul]
  have hc : 2*(2*S*u-S)/S = 4*u-2 := by field_simp; ring
  have ht : 2*S*u-S = clockTime S u := by dsimp [clockTime]; ring
  rw [hc, ht]
  congr 1
  field_simp

omit [CompleteSpace E] in
theorem windowFilter_scaledSinc (a : Dynamics E) (m : ℕ) (g S : ℝ) (hS : S ≠ 0) (x : E) :
    a.windowFilter (scaledSincKernel m g S) S x =
      g • ∫ u in (0 : ℝ)..1, staticIntegrand a m S x u :=
  scaled_window_integral m g S hS (fun s => a.flow s x)

omit [CompleteSpace E] in
theorem windowPrimitive_scaledSinc (a : Dynamics E) (m : ℕ) (g S : ℝ) (hS : S ≠ 0) (x : E) :
    a.windowPrimitive (scaledSincKernel m g S) S x =
      (g*S) • ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primitiveIntegrand a m S x u v := by
  rw [Dynamics.windowPrimitive, scaled_window_integral m g S hS,
    ← neg_smul, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [timeIntegral_unit]
  simp only [primitiveIntegrand, intervalIntegral.integral_smul, smul_smul]
  congr 1
  dsimp [clockTime]
  ring

omit [CompleteSpace E] in
/-- The continuous clock is the original constructed window estimate, not a new target. -/
theorem windowEstimate_scaledSinc (a : Dynamics E) (m : ℕ) (g T S : ℝ)
    (hS : S ≠ 0) (x : E) :
    a.windowEstimate (scaledSincKernel m g S) T S x =
      continuousFilteredClock a m g T S x := by
  rw [Dynamics.windowEstimate, windowFilter_scaledSinc a m g S hS,
    windowPrimitive_scaledSinc a m g S hS]
  simp only [continuousFilteredClock, map_smul]
  module

omit [CompleteSpace E] in
/-- Literal one-clock sum in the current implementation. -/
theorem static_midpointMean (a : Dynamics E) (N m : ℕ) (S : ℝ) (x : E) :
    midpointMean N (staticIntegrand a m S x) =
      signal (sincWeight N m) (fun j => a.flow (staticTime N S j) x) := by
  simp only [midpointMean, signal, Fintype.card_fin, staticIntegrand, sincPower,
    sincWeight, symmetricMidpoint, staticTime, clockTime]

omit [CompleteSpace E] in
/-- Literal two-clock sum in the current implementation, including its minus sign. -/
theorem primitive_midpointMean (a : Dynamics E) (N m : ℕ) (S : ℝ) (x : E) :
    midpointMean₂ N (primitiveIntegrand a m S x) =
      signal (primitiveWeight N (sincWeight N m)) (fun j => a.flow (primitiveTime N S j) x) := by
  simp only [midpointMean₂, midpointMean, signal, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type, Finset.smul_sum,
    primitiveIntegrand, primitiveWeight, sincWeight, symmetricMidpoint,
    primitiveTime, staticTime, clockTime, sincPower, neg_div, smul_smul, mul_assoc]

omit [CompleteSpace E] in
/-- Linearity identifies the evolved primitive signal with the implementation's shifted times. -/
theorem filteredClock_midpoint (a : Dynamics E) (N m : ℕ) (g T S : ℝ) (x : E) :
    filteredClock a N m g T S x =
      g • (T • midpointMean N (staticIntegrand a m S x) +
        S • (a.flow T (midpointMean₂ N (primitiveIntegrand a m S x)) -
          midpointMean₂ N (primitiveIntegrand a m S x))) := by
  rw [static_midpointMean, primitive_midpointMean]
  simp only [filteredClock, weightedFilteredClock, signal, map_smul, map_sum, ← a.flow_add]

omit [CompleteSpace E] in
private theorem weighted_orbit_difference (a : Dynamics E) (x : E) (α : ℝ)
    (hflow : ∀ s t, ‖a.flow s x-a.flow t x‖ ≤ 2*α*‖x‖*|s-t|)
    (r q s t : ℝ) :
    ‖r • a.flow s x-q • a.flow t x‖ ≤
      |r-q| *‖x‖ + |q| *(2*α*‖x‖*|s-t|) := by
  have hid : r • a.flow s x-q • a.flow t x =
      (r-q) • a.flow s x + q • (a.flow s x-a.flow t x) := by module
  rw [hid]
  calc
    _ ≤ ‖(r-q) • a.flow s x‖ + ‖q • (a.flow s x-a.flow t x)‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
      · exact a.norm_le s x
      · exact hflow s t

private theorem sincPower_abs (m : ℕ) (u : ℝ) : |sincPower m u| ≤ 1 := by
  rw [sincPower, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

private theorem symmetric_abs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |4*u-2| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith [hu.1, hu.2]

private theorem clockTime_abs (S u : ℝ) (hS : 0 ≤ S) (hu : u ∈ Icc (0 : ℝ) 1) :
    |clockTime S u| ≤ S := by
  rw [clockTime, abs_div, abs_mul, abs_of_nonneg hS, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (symmetric_abs u hu) hS
  linarith

private theorem clockTime_difference (S u v : ℝ) (hS : 0 ≤ S) :
    |clockTime S u-clockTime S v| = 2*S*|u-v| := by
  rw [show clockTime S u-clockTime S v = (2*S)*(u-v) by dsimp [clockTime]; ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*S)]

private theorem sincPower_unit_difference (m : ℕ) (u v : ℝ) :
    |sincPower m (4*u-2)-sincPower m (4*v-2)| ≤ 4*m*|u-v| := by
  have h := sinc_power_lipschitz_bound m (4*u-2) (4*v-2)
  rw [show (4*u-2)-(4*v-2) = 4*(u-v) by ring, abs_mul] at h
  norm_num at h
  dsimp [sincPower]
  nlinarith

omit [CompleteSpace E] in
theorem staticIntegrand_lipschitz (a : Dynamics E) (m : ℕ) (S α : ℝ)
    (hS : 0 ≤ S) (hα : 0 ≤ α) (x : E)
    (hflow : ∀ s t, ‖a.flow s x-a.flow t x‖ ≤ 2*α*‖x‖*|s-t|) (u v : ℝ) :
    ‖staticIntegrand a m S x u-staticIntegrand a m S x v‖ ≤
      ((4*m+4*α*S)*‖x‖)*|u-v| := by
  apply (weighted_orbit_difference a x α hflow _ _ _ _).trans
  rw [clockTime_difference S u v hS]
  calc
    _ ≤ (4*m*|u-v|)*‖x‖ + 1*(2*α*‖x‖*(2*S*|u-v|)) := by
      gcongr
      · exact sincPower_unit_difference m u v
      · exact sincPower_abs m (4*v-2)
    _ = _ := by ring

private def primitiveCoefficient (m : ℕ) (u : ℝ) : ℝ :=
  -(4*u-2)/2 * sincPower m (4*u-2)

private theorem primitiveCoefficient_abs (m : ℕ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    |primitiveCoefficient m u| ≤ 1 := by
  rw [primitiveCoefficient, abs_mul, abs_div, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : |4*u-2|/2 ≤ 1 := by linarith [symmetric_abs u hu]
  simpa only [one_mul] using mul_le_mul hc (sincPower_abs m (4*u-2))
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

private theorem primitiveCoefficient_difference (m : ℕ) (u v : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    |primitiveCoefficient m u-primitiveCoefficient m v| ≤ (4*m+2)*|u-v| := by
  have hid : primitiveCoefficient m u-primitiveCoefficient m v =
      (-(4*u-2)/2)*(sincPower m (4*u-2)-sincPower m (4*v-2)) +
        (-2*(u-v))*sincPower m (4*v-2) := by dsimp [primitiveCoefficient]; ring
  rw [hid]
  have hc : |-(4*u-2)/2| ≤ 1 := by
    rw [abs_div, abs_neg]
    norm_num
    linarith [symmetric_abs u hu]
  have hd : |-2*(u-v)| = 2*|u-v| := by rw [abs_mul]; norm_num
  have hA := mul_le_mul hc (sincPower_unit_difference m u v)
    (abs_nonneg (sincPower m (4*u-2)-sincPower m (4*v-2))) (by norm_num : (0 : ℝ) ≤ 1)
  have hB := mul_le_mul_of_nonneg_left (sincPower_abs m (4*v-2)) (abs_nonneg (-2*(u-v)))
  calc
    |(-(4*u-2)/2)*(sincPower m (4*u-2)-sincPower m (4*v-2)) +
        (-2*(u-v))*sincPower m (4*v-2)| ≤
      |-(4*u-2)/2| *|sincPower m (4*u-2)-sincPower m (4*v-2)| +
        |-2*(u-v)| *|sincPower m (4*v-2)| := by
      simpa only [abs_mul] using abs_add_le
        ((-(4*u-2)/2)*(sincPower m (4*u-2)-sincPower m (4*v-2)))
        ((-2*(u-v))*sincPower m (4*v-2))
    _ ≤ 1*(4*m*|u-v|)+(2*|u-v|)*1 := by
      simpa only [hd] using add_le_add hA hB
    _ = _ := by ring

omit [CompleteSpace E] in
theorem primitiveIntegrand_lipschitz_left (a : Dynamics E) (m : ℕ) (S α : ℝ)
    (hS : 0 ≤ S) (hα : 0 ≤ α) (x : E)
    (hflow : ∀ s t, ‖a.flow s x-a.flow t x‖ ≤ 2*α*‖x‖*|s-t|)
    (u u' v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖primitiveIntegrand a m S x u v-primitiveIntegrand a m S x u' v‖ ≤
      ((4*m+2+4*α*S)*‖x‖)*|u-u'| := by
  have hv0 : 0 ≤ v := hv.1
  apply (weighted_orbit_difference a x α hflow _ _ _ _).trans
  change |primitiveCoefficient m u-primitiveCoefficient m u'| *‖x‖ +
    |primitiveCoefficient m u'| *(2*α*‖x‖*|v*clockTime S u-v*clockTime S u'|) ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hv.1, clockTime_difference S u u' hS]
  calc
    _ ≤ ((4*m+2)*|u-u'|)*‖x‖+1*(2*α*‖x‖*(1*(2*S*|u-u'|))) := by
      gcongr
      · exact primitiveCoefficient_difference m u u' hu
      · exact primitiveCoefficient_abs m u' hu'
      · exact hv.2
    _ = _ := by ring

omit [CompleteSpace E] in
theorem primitiveIntegrand_lipschitz_right (a : Dynamics E) (m : ℕ) (S α : ℝ)
    (hS : 0 ≤ S) (hα : 0 ≤ α) (x : E)
    (hflow : ∀ s t, ‖a.flow s x-a.flow t x‖ ≤ 2*α*‖x‖*|s-t|)
    (u v v' : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖primitiveIntegrand a m S x u v-primitiveIntegrand a m S x u v'‖ ≤
      (2*α*S*‖x‖)*|v-v'| := by
  change ‖primitiveCoefficient m u • a.flow (v*clockTime S u) x-
    primitiveCoefficient m u • a.flow (v'*clockTime S u) x‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1*(2*α*‖x‖*|v*clockTime S u-v'*clockTime S u|) := by
      gcongr
      · exact primitiveCoefficient_abs m u hu
      · exact hflow _ _
    _ ≤ 1*(2*α*‖x‖*(|v-v'| *S)) := by
      rw [← sub_mul, abs_mul]
      gcongr
      exact clockTime_abs S u hS hu
    _ = _ := by ring

omit [CompleteSpace E] in
private theorem combination_error (a : Dynamics E) (g T S δ : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (D P D' P' : E)
    (hD : ‖D-D'‖ ≤ δ) (hP : ‖P-P'‖ ≤ δ) :
    ‖g • (T • D+S • (a.flow T P-P)) - g • (T • D'+S • (a.flow T P'-P'))‖ ≤
      g*(T+2*S)*δ := by
  have hid : g • (T • D+S • (a.flow T P-P)) - g • (T • D'+S • (a.flow T P'-P')) =
      g • (T • (D-D')+S • (a.flow T (P-P')-(P-P'))) := by rw [map_sub]; module
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  calc
    _ ≤ g*(T*‖D-D'‖+S*(‖a.flow T (P-P')‖+‖P-P'‖)) := by
      apply mul_le_mul_of_nonneg_left _ hg
      apply (norm_add_le _ _).trans
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, abs_of_nonneg hS]
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ hS
      exact norm_sub_le _ _
    _ ≤ g*(T*δ+S*(δ+δ)) := by
      gcongr
      exact (a.norm_le T (P-P')).trans hP
    _ = _ := by ring

/-- Explicit midpoint error for the same three signals as the finite clock implementation. -/
theorem continuousFilteredClock_midpoint_error (a : Dynamics E) (N m : ℕ) (hN : 0 < N)
    (g T S α : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hα : 0 ≤ α) (x : E)
    (hflow : ∀ s t, ‖a.flow s x-a.flow t x‖ ≤ 2*α*‖x‖*|s-t|) :
    ‖continuousFilteredClock a m g T S x-filteredClock a N m g T S x‖ ≤
      g*(T+2*S)*((m+1+2*α*S)/N*‖x‖) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := midpointMean_error (staticIntegrand a m S x)
    (staticIntegrand_continuous a m S x) N hN ((4*m+4*α*S)*‖x‖)
    (fun u _ v _ => staticIntegrand_lipschitz a m S α hS hα x hflow u v)
  have hP := midpointMean₂_error (primitiveIntegrand a m S x)
    (primitiveIntegrand_continuous a m S x) N hN
    ((4*m+2+4*α*S)*‖x‖) (2*α*S*‖x‖)
    (fun u hu u' hu' v hv => primitiveIntegrand_lipschitz_left a m S α hS hα x hflow u u' v hu hu' hv)
    (fun u hu v _ v' _ => primitiveIntegrand_lipschitz_right a m S α hS hα x hflow u v v' hu)
  have hD' : ((4*m+4*α*S)*‖x‖)/(4*N) ≤ (m+1+2*α*S)/N*‖x‖ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    nlinarith [mul_nonneg (mul_nonneg hα hS) (norm_nonneg x), norm_nonneg x]
  have hP' : (((4*m+2+4*α*S)*‖x‖)+(2*α*S*‖x‖))/(4*N) ≤ (m+1+2*α*S)/N*‖x‖ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    nlinarith [mul_nonneg (mul_nonneg hα hS) (norm_nonneg x), norm_nonneg x]
  rw [filteredClock_midpoint, continuousFilteredClock]
  exact combination_error a g T S _ hg hT hS _ _ _ _ (hD.trans hD') (hP.trans hP')

omit [CompleteSpace E] in
private theorem signal_weight_error {C : Type*} [Fintype C] [Nonempty C]
    (w w' : C → ℝ) (F : C → E) (δ R : ℝ) (hδ : 0 ≤ δ) (_hR : 0 ≤ R)
    (hw : ∀ j, |w j-w' j| ≤ δ) (hF : ∀ j, ‖F j‖ ≤ R) :
    ‖signal w F-signal w' F‖ ≤ δ*R := by
  apply uniformMean_error
  intro j
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hw j) (hF j) (norm_nonneg _) hδ

omit [CompleteSpace E] in
/-- Pointwise coefficient error is charged to all three actual finite signals. -/
theorem weightedFilteredClock_weight_error (a : Dynamics E) (N : ℕ) (hN : 0 < N)
    (w w' : Fin N → ℝ) (g T S δ : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hS : 0 ≤ S) (hδ : 0 ≤ δ) (x : E) (hw : ∀ j, |w j-w' j| ≤ δ) :
    ‖weightedFilteredClock a N w g T S x-weightedFilteredClock a N w' g T S x‖ ≤
      g*(T+2*S)*(δ*‖x‖) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hpw (j : Fin N × Fin N) : |primitiveWeight N w j-primitiveWeight N w' j| ≤ δ := by
    rw [primitiveWeight, primitiveWeight, ← mul_sub, abs_mul, abs_neg, abs_div]
    have hu := symmetricMidpoint_abs N hN j.1
    calc
      _ ≤ 1*δ := by
        apply mul_le_mul _ (hw j.1) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        norm_num
        linarith
      _ = δ := one_mul δ
  have hD := signal_weight_error w w' (fun j => a.flow (staticTime N S j) x)
    δ ‖x‖ hδ (norm_nonneg x) hw (fun j => a.norm_le _ x)
  have hP := signal_weight_error (primitiveWeight N w) (primitiveWeight N w')
    (fun j => a.flow (primitiveTime N S j) x) δ ‖x‖ hδ (norm_nonneg x) hpw (fun j => a.norm_le _ x)
  have h := combination_error a g T S (δ*‖x‖) hg hT hS _ _ _ _ hD hP
  simpa only [weightedFilteredClock, signal, map_smul, map_sum, ← a.flow_add] using h

omit [CompleteSpace E] in
/-- Uniform finite signal size, without postselection or a density-vector representation. -/
theorem signal_norm {C : Type*} [Fintype C] [Nonempty C]
    (w : C → ℝ) (F : C → E) (R : ℝ) (hR : 0 ≤ R)
    (hw : ∀ j, |w j| ≤ 1) (hF : ∀ j, ‖F j‖ ≤ R) : ‖signal w F‖ ≤ R := by
  simpa [signal] using signal_error w F (fun _ => 0) R hR hw (by simpa using hF)

omit [CompleteSpace E] in
/-- Normalizer perturbation for the ideal finite clock, retaining the observable norm. -/
theorem filteredClock_normalizer_error (a : Dynamics E) (N m : ℕ) (hN : 0 < N)
    (g γ T S : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S) (x : E) :
    ‖filteredClock a N m γ T S x-filteredClock a N m g T S x‖ ≤
      |g-γ| *(T+2*S)*‖x‖ := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hD := signal_norm (sincWeight N m) (fun j => a.flow (staticTime N S j) x)
    ‖x‖ (norm_nonneg x) (sincWeight_abs N m) (fun j => a.norm_le _ x)
  have hP := signal_norm (primitiveWeight N (sincWeight N m))
    (fun j => a.flow (primitiveTime N S j) x) ‖x‖ (norm_nonneg x)
    (primitiveWeight_abs N hN _ (sincWeight_abs N m)) (fun j => a.norm_le _ x)
  have hQ := signal_norm (primitiveWeight N (sincWeight N m))
    (fun j => a.flow (T+primitiveTime N S j) x) ‖x‖ (norm_nonneg x)
    (primitiveWeight_abs N hN _ (sincWeight_abs N m)) (fun j => a.norm_le _ x)
  rw [filteredClock, filteredClock, weightedFilteredClock, weightedFilteredClock,
    ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm γ g]
  calc
    _ ≤ |g-γ| *(T*‖signal (sincWeight N m) (fun j => a.flow (staticTime N S j) x)‖+
        S*(‖signal (primitiveWeight N (sincWeight N m)) (fun j => a.flow (T+primitiveTime N S j) x)‖+
          ‖signal (primitiveWeight N (sincWeight N m)) (fun j => a.flow (primitiveTime N S j) x)‖)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (norm_add_le _ _).trans
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, abs_of_nonneg hS]
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ hS
      exact norm_sub_le _ _
    _ ≤ |g-γ| *(T*‖x‖+S*(‖x‖+‖x‖)) := by gcongr
    _ = _ := by ring

/-- All deterministic discretization terms for the actual polynomial clock.
No quadrature conclusion is assumed. Kernel normalization and stationarity are independent. -/
theorem scaledSinc_polynomialClock_error (a : Dynamics E) (N m d : ℕ) (hN : 0 < N)
    (hd : Odd d) (γ g T S α : ℝ) (hγ : 0 ≤ γ) (hγg : γ ≤ g)
    (hT : 0 ≤ T) (hS : 0 < S) (hα : 0 ≤ α) (x : E)
    (hflow : ∀ s t, ‖a.flow s x-a.flow t x‖ ≤ 2*α*‖x‖*|s-t|) :
    ‖a.windowEstimate (scaledSincKernel m γ S) T S x-polynomialClock a N m d g T S x‖ ≤
      ((g-γ)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
        ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖x‖ := by
  have hg := hγ.trans hγg
  have hmid := continuousFilteredClock_midpoint_error a N m hN γ T S α hγ hT
    hS.le hα x hflow
  rw [← windowEstimate_scaledSinc a m γ T S (ne_of_gt hS)] at hmid
  have hnorm := filteredClock_normalizer_error a N m hN g γ T S hT hS.le x
  rw [abs_of_nonneg (sub_nonneg.mpr hγg)] at hnorm
  have hpoly := weightedFilteredClock_weight_error a N hN (sincWeight N m)
    (polynomialWeight N m d) g T S
    ((2*m : ℕ)*((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))) hg hT hS.le (by positivity) x
    (fun j => by rw [abs_sub_comm]; exact polynomialWeight_error N m d hN hd j)
  have htri := (norm_sub_le_norm_sub_add_norm_sub
    (a.windowEstimate (scaledSincKernel m γ S) T S x)
    (filteredClock a N m γ T S x) (polynomialClock a N m d g T S x)).trans
    (add_le_add hmid ((norm_sub_le_norm_sub_add_norm_sub
      (filteredClock a N m γ T S x) (filteredClock a N m g T S x)
      (polynomialClock a N m d g T S x)).trans (add_le_add hnorm hpoly)))
  apply htri.trans
  calc
    _ ≤ g*(T+2*S)*((m+1+2*α*S)/N*‖x‖)+
      ((g-γ)*(T+2*S)*‖x‖+g*(T+2*S)*((2*m : ℕ)*
        ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))*‖x‖)) := by
      gcongr
    _ = _ := by ring

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
