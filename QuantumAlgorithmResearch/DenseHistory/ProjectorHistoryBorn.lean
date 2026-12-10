import Qatlib.Concepts.OperatorAccess.EncodedAccess
import Qatlib.Concepts.InstrumentCore.PovmBridge.MeasurementNetwork
import Qatlib.Concepts.SpectralReadout.PhaseReadout.BornPerturbation
import QuantumAlgorithmResearch.DenseHistory.FilteredClockAccuracy
import QuantumAlgorithmResearch.DenseHistory.BohrGapFilter
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Ideal history's complete projector-block Born event.  This is a mathematical
comparison state, not a free implementation of Hamiltonian evolution. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.ProjectorHistoryBorn

open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {A E I C : Type} [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C]

theorem singleton_effect (U : Matrix (A × I) (A × I) ℂ) (a : A) :
    outcomeEffect U a {a} =
      (compress (encodingFiber a) U (encodingFiber a))ᴴ *
        compress (encodingFiber a) U (encodingFiber a) := by
  have hc : outcomeKraus U a a = compress (encodingFiber a) U (encodingFiber a) := by
    ext i j
    rw [compress_encodingFiber_eq]
    rfl
  simp only [outcomeEffect, Finset.sum_singleton, hc]

/-- A normalization-one projector block gives the expectation of Pi, rather
than its square only because Pi is self-adjoint and idempotent. -/
theorem projector_block_born (Pi : Matrix I I ℂ)
    (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (henc : ProjectedUnitaryEncoding Pi U (encodingFiber a) (encodingFiber a))
    (hstar : Piᴴ = Pi) (hsq : Pi * Pi = Pi) (v : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.MeasureProb (U *ᵥ (encodingFiber a *ᵥ v)) {x | x.1 = a} =
      (Qatlib.Foundations.PureStateMath.Inner v (Pi *ᵥ v)).re := by
  have h := outcomeEffect_born U a {a} v
  simpa only [Finset.mem_singleton, singleton_effect, henc.encoded, hstar, hsq] using h

noncomputable def idealOutput (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (V : C → Matrix I I ℂ) (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) : Qatlib.Foundations.PureStateMath.QState (C × (E × (A × I))) :=
  fun x => Uniform C x.1 *
    (U *ᵥ (encodingFiber a *ᵥ (V x.1 *ᵥ (fun i => psi (x.2.1,i))))) x.2.2

theorem purified_expectation (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) (K : Matrix I I ℂ) :
    Matrix.trace (purifiedDensity psi * K) =
      ∑ r : E, Qatlib.Foundations.PureStateMath.Inner (fun i => psi (r,i)) (K *ᵥ (fun i => psi (r,i))) := by
  rw [Matrix.trace_mul_comm, purifiedDensity_sum, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Qatlib.Concepts.InstrumentCore.PovmBridge.trace_mul_outerProduct]

omit [DecidableEq I] in
theorem evolution_quadratic (V K : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner (V *ᵥ v) (K *ᵥ (V *ᵥ v)) = Qatlib.Foundations.PureStateMath.Inner v ((Vᴴ * K * V) *ᵥ v) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]

omit [DecidableEq C] in
/-- The whole ancilla-success event sums every clock, purifier and data
coordinate. No branch is normalized or conditioned upon. -/
theorem idealOutput_born (Pi : Matrix I I ℂ)
    (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (henc : ProjectedUnitaryEncoding Pi U (encodingFiber a) (encodingFiber a))
    (hstar : Piᴴ = Pi) (hsq : Pi * Pi = Pi)
    (V : C → Matrix I I ℂ) (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (idealOutput U a V psi) {x | x.2.2.1 = a} =
      (Fintype.card C : ℝ)⁻¹ * ∑ c : C,
        (Matrix.trace (purifiedDensity psi * ((V c)ᴴ * Pi * V c))).re := by
  have hw (c : C) : ‖Uniform C c‖ ^ 2 = (Fintype.card C : ℝ)⁻¹ :=
    bornProb_uniform c
  have hmass (c : C) (r : E) :
      (∑ b : A, ∑ i : I, if b = a then
        ‖Uniform C c * (U *ᵥ (encodingFiber a *ᵥ
          (V c *ᵥ (fun j => psi (r,j))))) (b,i)‖ ^ 2 else 0) =
        (Fintype.card C : ℝ)⁻¹ *
          (Qatlib.Foundations.PureStateMath.Inner (fun i => psi (r,i))
            (((V c)ᴴ * Pi * V c) *ᵥ (fun i => psi (r,i)))).re := by
    simp only [norm_mul, mul_pow, hw]
    have hb := projector_block_born Pi U a henc hstar hsq
      (V c *ᵥ (fun i => psi (r,i)))
    rw [evolution_quadratic] at hb
    simpa only [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.mul_sum, mul_ite, mul_zero] using
      congrArg (fun z : ℝ => (Fintype.card C : ℝ)⁻¹ * z) hb
  simp only [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Finset.sum_filter, Fintype.sum_prod_type,
    idealOutput]
  simp_rw [hmass]
  simp only [← Finset.mul_sum, purified_expectation, Complex.re_sum]

omit [DecidableEq E] in
theorem idealOutput_normalized [Nonempty C]
    (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (hU : U ∈ Matrix.unitaryGroup (A × I) ℂ)
    (V : C → Matrix I I ℂ) (hV : ∀ c, V c ∈ Matrix.unitaryGroup I ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) :
    Qatlib.Foundations.PureStateMath.Normalized (idealOutput U a V psi) := by
  have hu : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry U := by simpa only [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, Matrix.star_eq_conjTranspose] using hU.1
  have hv (c : C) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (V c) := by
    simpa only [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, Matrix.star_eq_conjTranspose] using (hV c).1
  have hs (c : C) (r : E) :
      (∑ b : A, ∑ i : I, ‖(U *ᵥ (encodingFiber a *ᵥ
        (V c *ᵥ (fun j => psi (r,j))))) (b,i)‖^2) =
        ∑ i : I, ‖psi (r,i)‖^2 := by
    have he := congrArg (fun z : ℝ => z^2)
      ((isometry_mulVec_norm hu (encodingFiber a *ᵥ (V c *ᵥ (fun j => psi (r,j))))).trans
        ((isometry_mulVec_norm (encodingFiber_isIsometry a) (V c *ᵥ (fun j => psi (r,j)))).trans
          (isometry_mulVec_norm (hv c) (fun j => psi (r,j)))))
    simpa only [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type] using he
  change (∑ x : C × (E × (A × I)), ‖idealOutput U a V psi x‖^2) = 1
  simp only [idealOutput, norm_mul, mul_pow, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hs]
  have hp : (∑ r : E, ∑ i : I, ‖psi (r,i)‖^2) = 1 := by
    simpa only [Qatlib.Foundations.PureStateMath.Normalized, Fintype.sum_prod_type] using hpsi
  rw [hp]
  simpa only [mul_one, Qatlib.Foundations.PureStateMath.Normalized] using
    (normalized_uniform (I := C) Fintype.card_pos)

theorem whole_event_error [Nonempty C]
    (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (hU : U ∈ Matrix.unitaryGroup (A × I) ℂ)
    (V : C → Matrix I I ℂ) (hV : ∀ c, V c ∈ Matrix.unitaryGroup I ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (actual : Qatlib.Foundations.PureStateMath.QState (C × (E × (A × I)))) (hactual : Qatlib.Foundations.PureStateMath.Normalized actual)
    (delta : ℝ)
    (herr : ‖toEuclidean_fromVec (actual - idealOutput U a V psi)‖ ≤ delta) :
    |Qatlib.Foundations.PureStateMath.MeasureProb actual {x | x.2.2.1 = a} -
      Qatlib.Foundations.PureStateMath.MeasureProb (idealOutput U a V psi) {x | x.2.2.1 = a}| ≤ 2*delta :=
  (measureProb_sub_le_two_mul_l2 actual (idealOutput U a V psi) _ hactual
    (idealOutput_normalized U a hU V hV psi hpsi)).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))

end QuantumAlgorithmResearch.DenseHistory.ProjectorHistoryBorn

namespace QuantumAlgorithmResearch.DenseHistory.ProjectorHistoryBorn

open Qatlib Matrix MeasureTheory
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

variable {I E A : Type} [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]

noncomputable def physicalReadout (H O rho : Matrix I I ℂ) (t : ℝ) : ℝ :=
  (Matrix.trace (O * (HamiltonianEvolution H t * rho * (HamiltonianEvolution H t)ᴴ))).re

theorem physicalReadout_heisenberg (H O rho : Matrix I I ℂ) (t : ℝ) :
    physicalReadout H O rho t =
      (Matrix.trace (((HamiltonianEvolution H t)ᴴ * O * HamiltonianEvolution H t) * rho)).re := by
  have he := Matrix.trace_mul_cycle' O (HamiltonianEvolution H t * rho)
    (HamiltonianEvolution H t)ᴴ
  exact congrArg Complex.re (by simpa only [Matrix.mul_assoc] using he)

theorem physicalReadout_eq_flow (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O rho : Matrix I I ℂ) (t : ℝ) :
    physicalReadout H O rho t =
      (Matrix.trace ((FilteredEvolution.hamiltonianDynamics H hH).flow t O * rho)).re := by
  have ha : (HamiltonianEvolution H t)ᴴ = HamiltonianEvolution H (-t) := by
    simp [HamiltonianEvolution, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      hH.eq, RCLike.star_def]
  rw [physicalReadout_heisenberg, ha, FilteredEvolution.hamiltonianDynamics_eq_evolution]

theorem physicalReadout_continuous (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O rho : Matrix I I ℂ) (hrho : rho.PosSemidef) (htr : Matrix.trace rho = 1) :
    Continuous (physicalReadout H O rho) := by
  have he : physicalReadout H O rho = fun t =>
      FilteredEvolution.densityReadoutCLM rho hrho htr
        ((FilteredEvolution.hamiltonianDynamics H hH).flow t O) :=
    funext (physicalReadout_eq_flow H hH O rho)
  rw [he]
  exact (FilteredEvolution.densityReadoutCLM rho hrho htr).continuous.comp
    ((FilteredEvolution.hamiltonianDynamics H hH).continuous_orbit O)

theorem physicalReadout_lipschitz (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O rho : Matrix I I ℂ) (hrho : rho.PosSemidef) (htr : Matrix.trace rho = 1)
    (alpha : ℝ) (halpha : ‖H‖ ≤ alpha) (s t : ℝ) :
    |physicalReadout H O rho s - physicalReadout H O rho t| ≤
      2 * alpha * ‖O‖ * |s-t| := by
  rw [physicalReadout_eq_flow H hH, physicalReadout_eq_flow H hH]
  exact (FilteredEvolution.density_readout_error _ _ rho hrho htr).trans
    (FilteredEvolution.hamiltonian_flow_lipschitz H hH O alpha halpha s t)

theorem midpoint_quadrature (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O rho : Matrix I I ℂ) (hrho : rho.PosSemidef) (htr : Matrix.trace rho = 1)
    (alpha T : ℝ) (halpha : ‖H‖ ≤ alpha) (hT : 0 ≤ T)
    (N : ℕ) (hN : 0 < N) :
    |(∫ t in (0:ℝ)..T, physicalReadout H O rho t) -
      T * FilteredEvolution.Clock.midpointMean N (fun u => physicalReadout H O rho (T*u))| ≤
      alpha * ‖O‖ * T^2 / (2*N) := by
  let f := fun u : ℝ => physicalReadout H O rho (T*u)
  have hc : Continuous f := (physicalReadout_continuous H hH O rho hrho htr).comp
    (continuous_const.mul continuous_id)
  have hl : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖f s-f t‖ ≤ (2*alpha*‖O‖*T)*|s-t| := by
    intro s _ t _
    have he := physicalReadout_lipschitz H hH O rho hrho htr alpha halpha (T*s) (T*t)
    simpa only [f, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hT,
      mul_assoc] using he
  have hb := FilteredEvolution.Clock.midpointMean_error f hc N hN (2*alpha*‖O‖*T) hl
  have hi : (∫ t in (0:ℝ)..T, physicalReadout H O rho t) =
      T * ∫ u in (0:ℝ)..1, f u := by
    have he := intervalIntegral.smul_integral_comp_mul_right
      (physicalReadout H O rho) T (a := (0:ℝ)) (b := 1)
    simpa only [mul_zero, mul_one, smul_eq_mul, mul_comm, f] using he.symm
  rw [hi, ← mul_sub, abs_mul, abs_of_nonneg hT]
  calc
    _ ≤ T * ((2*alpha*‖O‖*T)/(4*N)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hb) hT
    _ = _ := by ring

/-- Original physical integral versus the actual supplied projector block
on ideal midpoint histories. The density is the same supplied purification's
marginal; the only caller contract for the measurement is its actual block. -/
theorem midpoint_born_quadrature (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (Pi : Matrix I I ℂ) (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (henc : ProjectedUnitaryEncoding Pi U (encodingFiber a) (encodingFiber a))
    (hstar : Piᴴ = Pi) (hsq : Pi * Pi = Pi)
    (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (alpha T : ℝ) (halpha : ‖H‖ ≤ alpha) (hT : 0 ≤ T)
    (N : ℕ) (hN : 0 < N) :
    |(∫ t in (0:ℝ)..T, physicalReadout H Pi (purifiedDensity psi) t) -
      T * Qatlib.Foundations.PureStateMath.MeasureProb (idealOutput U a
        (fun j : Fin N => HamiltonianEvolution H
          (T * FilteredEvolution.Clock.midpoint N j)) psi) {x | x.2.2.1 = a}| ≤
      alpha * ‖Pi‖ * T^2 / (2*N) := by
  have htr : Matrix.trace (purifiedDensity psi) = 1 := by
    rw [purifiedDensity_trace]
    change (∑ x : E × I, ‖psi x‖^2) = 1 at hpsi
    exact_mod_cast hpsi
  have hb : Qatlib.Foundations.PureStateMath.MeasureProb (idealOutput U a
        (fun j : Fin N => HamiltonianEvolution H
          (T * FilteredEvolution.Clock.midpoint N j)) psi) {x | x.2.2.1 = a} =
      FilteredEvolution.Clock.midpointMean N
        (fun u => physicalReadout H Pi (purifiedDensity psi) (T*u)) := by
    rw [idealOutput_born Pi U a henc hstar hsq]
    simp only [FilteredEvolution.Clock.midpointMean, Fintype.card_fin, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [physicalReadout_heisenberg, Matrix.trace_mul_comm]
  rw [hb]
  exact midpoint_quadrature H hH Pi (purifiedDensity psi)
    (purifiedDensity_posSemidef psi) htr alpha T halpha hT N hN

/-- Conditional implementation bridge: the actual simulator must establish
its complete-state error against this same ideal history. The resulting
systematic bias is charged once at the actual Born probability. -/
theorem approximate_history_integral_error (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (Pi : Matrix I I ℂ) (U : Matrix (A × I) (A × I) ℂ) (a : A)
    (henc : ProjectedUnitaryEncoding Pi U (encodingFiber a) (encodingFiber a))
    (hstar : Piᴴ = Pi) (hsq : Pi * Pi = Pi)
    (psi : Qatlib.Foundations.PureStateMath.QState (E × I)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (alpha T : ℝ) (halpha : ‖H‖ ≤ alpha) (hT : 0 ≤ T)
    (N : ℕ) (hN : 0 < N)
    (actual : Qatlib.Foundations.PureStateMath.QState (Fin N × (E × (A × I)))) (hactual : Qatlib.Foundations.PureStateMath.Normalized actual)
    (delta : ℝ)
    (herr : ‖toEuclidean_fromVec (actual - idealOutput U a
      (fun j : Fin N => HamiltonianEvolution H
        (T * FilteredEvolution.Clock.midpoint N j)) psi)‖ ≤ delta) :
    |(∫ t in (0:ℝ)..T, physicalReadout H Pi (purifiedDensity psi) t) -
      T * Qatlib.Foundations.PureStateMath.MeasureProb actual {x | x.2.2.1 = a}| ≤
      alpha * ‖Pi‖ * T^2 / (2*N) + 2*T*delta := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let ideal := idealOutput U a (fun j : Fin N => HamiltonianEvolution H
    (T * FilteredEvolution.Clock.midpoint N j)) psi
  let S : Finset (Fin N × (E × (A × I))) := {x | x.2.2.1 = a}
  have he := whole_event_error U a henc.unitary
    (fun j : Fin N => HamiltonianEvolution H (T * FilteredEvolution.Clock.midpoint N j))
    (fun j => hamiltonianEvolution_unitary hH _) psi hpsi actual hactual delta herr
  have hq := midpoint_born_quadrature H hH Pi U a henc hstar hsq psi hpsi
    alpha T halpha hT N hN
  have hm : |T * Qatlib.Foundations.PureStateMath.MeasureProb ideal S - T * Qatlib.Foundations.PureStateMath.MeasureProb actual S| ≤ 2*T*delta := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hT, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left he hT).trans_eq (by ring)
  exact (abs_sub_le _ (T * Qatlib.Foundations.PureStateMath.MeasureProb ideal S) _).trans
    ((add_le_add hq hm).trans_eq (by ring))

end QuantumAlgorithmResearch.DenseHistory.ProjectorHistoryBorn
