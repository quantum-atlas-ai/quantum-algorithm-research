import QuantumAlgorithmResearch.CouplingWarmStart.Main
import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelity
import Qatlib.Concepts.MbqcFlow.FlowDecision.QuadraticTraceDistance
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.ReferenceError.DensityToRaw

/-!
# A coherent operator-warm input for the original coupling

The input certificate is the full positive-semidefinite inequality `ρ ≤ K D`,
not an inequality on diagonal populations. Generic spectral helpers stay private.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

private theorem outer_sandwich {N : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Fin N)) (A : Operator N) :
    outerProduct v * A * outerProduct v = (Qatlib.Foundations.PureStateMath.Inner v (A *ᵥ v)) • outerProduct v := by
  ext i j
  simp only [Matrix.mul_apply, outerProduct_apply, Matrix.smul_apply, smul_eq_mul,
    Qatlib.Foundations.PureStateMath.Inner, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change v i * star (v k) * A k l * (v l * star (v j)) =
    star (v k) * (A k l * v l) * (v i * star (v j))
  ring

private theorem pure_froot_sq {N : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Fin N)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (A : Operator N) (hA : A.PosSemidef) :
    Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot A (outerProduct v) ^ 2 =
      (Matrix.trace (outerProduct v * A)).re := by
  let Q := outerProduct v
  let a := (Qatlib.Foundations.PureStateMath.Inner v (A *ᵥ v)).re
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1
  have hac : Qatlib.Foundations.PureStateMath.Inner v (A *ᵥ v) = (a : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im, Qatlib.Foundations.PureStateMath.Inner,
        dotProduct, Pi.star_apply] using
        (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).2.symm
  have hQpos : Q.PosSemidef := outerProduct_posSemidef v
  have hQQ : Q * Q = Q := (isOrthogonalProjector_outerProduct hv).1
  have hQh : Qᴴ = Q := hQpos.isHermitian
  have hQtr : Matrix.trace Q = 1 := (isDensityOperator_outerProduct hv).2
  have hQsqrt : CFC.sqrt Q = Q := CFC.sqrt_unique hQQ hQpos.nonneg
  have hAh : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hAA : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hgram : (CFC.sqrt A * Q)ᴴ * (CFC.sqrt A * Q) = (a : ℂ) • Q := by
    calc
      _ = Q * (CFC.sqrt A * CFC.sqrt A) * Q := by
        simp only [Matrix.conjTranspose_mul, hQh, hAh, Matrix.mul_assoc]
      _ = Q * A * Q := by rw [hAA]
      _ = (a : ℂ) • Q := by rw [outer_sandwich, hac]
  have hroot : CFC.sqrt ((a : ℂ) • Q) = (Real.sqrt a : ℂ) • Q := by
    apply CFC.sqrt_unique
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQQ]
      congr 1
      exact_mod_cast Real.mul_self_sqrt ha0
    · exact (hQpos.smul (by exact_mod_cast Real.sqrt_nonneg a)).nonneg
  have hf : Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot A Q = Real.sqrt a := by
    unfold Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot Matrix.traceNorm
    rw [hQsqrt, hgram, hroot, Matrix.trace_smul, hQtr]
    simp
  rw [hf, Real.sq_sqrt ha0]
  exact congrArg Complex.re (trace_outerProduct_mul_eq_quadratic v A).symm

private theorem pure_trace_le_leakage {N : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Fin N))
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (A : Operator N) (hA : IsDensityOperator A) :
    Matrix.traceNorm (A - outerProduct v) / 2 ≤
      Real.sqrt (Matrix.trace ((1 - outerProduct v) * A)).re := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.traceDistance_le_sqrt_one_sub_froot_sq hA
    (isDensityOperator_outerProduct hv)
  rw [pure_froot_sq v hv A hA.1] at h
  simpa only [Qatlib.Concepts.MixedFidelity.FidelityMetric.traceDistance, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, hA.2, Complex.sub_re, Complex.one_re] using h

private theorem complement_trace_nonneg {N : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Fin N))
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (A : Operator N) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace ((1 - outerProduct v) * A)).re := by
  let P : Operator N := 1 - outerProduct v
  have hQh : (outerProduct v)ᴴ = outerProduct v := (outerProduct_posSemidef v).isHermitian
  have hQQ : outerProduct v * outerProduct v = outerProduct v :=
    (isOrthogonalProjector_outerProduct hv).1
  have hPh : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
  have hPP : P * P = P := by
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hQQ]
    abel
  have ht : Matrix.trace (P * A * P) = Matrix.trace (P * A) := by
    rw [Matrix.trace_mul_cycle, hPP]
  have hp := (hA.mul_mul_conjTranspose_same P).trace_nonneg
  rw [hPh, ht] at hp
  exact (Complex.nonneg_iff.mp hp).1

private theorem leakage_le_traceDistance {N : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Fin N))
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (A : Operator N) (hA : IsDensityOperator A) :
    (Matrix.trace ((1 - outerProduct v) * A)).re ≤
      Matrix.traceNorm (A - outerProduct v) / 2 := by
  have hQtr : Matrix.trace (outerProduct v) = 1 := (isDensityOperator_outerProduct hv).2
  have hQQ : outerProduct v * outerProduct v = outerProduct v :=
    (isOrthogonalProjector_outerProduct hv).1
  have ht : Matrix.trace (A - outerProduct v) = 0 := by
    rw [Matrix.trace_sub, hA.2, hQtr, sub_self]
  have h := abs_quadratic_re_le_half_traceNorm (A - outerProduct v) ht v hv
  rw [← trace_outerProduct_mul_eq_quadratic, Matrix.mul_sub, hQQ,
    Matrix.trace_sub, hQtr, Complex.sub_re, Complex.one_re] at h
  have hn := neg_le_abs ((Matrix.trace (outerProduct v * A)).re - 1)
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hA.2,
    Complex.sub_re, Complex.one_re]
  linarith

/-- Full operator warmness controls the actual projection error of the original
coupling. The stationary reference bound is derived from the same `C`, not assumed. -/
theorem operator_warm_coupling_projection_bound
    {N : ℕ} (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (K : ℝ) (hK : 0 ≤ K)
    (hwarm : ((K : ℂ) • stationaryDiagonal π - ρ).PosSemidef)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s) :
    (Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m ρ)).re ≤ K * s := by
  let σ := couplingIterate π C m (stationaryDiagonal π)
  have hv := stationaryAmplitude_normalized π (fun i => (hπ i).le) hπSum
  have hσ := couplingIterate_preservesDensity π hπ C hCP hstat m
    (stationaryDiagonal π) (stationaryDiagonal_density π (fun i => (hπ i).le) hπSum)
  have htail := stationary_diagonal_linear_trace_bound π hπ hπSum C hC hCP hstat m s hs hsurvival
  have hleak : (Matrix.trace ((1 - qsampleMatrix π) * σ)).re ≤ s := by
    have h := leakage_le_traceDistance (stationaryAmplitude π) hv σ hσ
    rw [← qsampleMatrix_eq_outerProduct] at h
    exact h.trans htail
  have hpos := (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.repeatedChannel (couplingChannel π hπ C hCP hstat) m).completelyPositive.positive hwarm
  rw [repeated_couplingChannel_eq] at hpos
  have hpos' : ((K : ℂ) • σ - couplingIterate π C m ρ).PosSemidef := by
    simpa only [σ, couplingIterate, map_sub, map_smul] using hpos
  have hp := complement_trace_nonneg (stationaryAmplitude π) hv _ hpos'
  rw [← qsampleMatrix_eq_outerProduct] at hp
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hp
  calc
    _ ≤ K * (Matrix.trace ((1 - qsampleMatrix π) * σ)).re := by linarith
    _ ≤ K * s := mul_le_mul_of_nonneg_left hleak hK

/-- Arbitrary coherent density input with a full operator-warmness
certificate converges under the prescribed source channel. No diagonal-only or
reference convergence premise is used. -/
theorem operator_warm_coupling_trace_bound
    {N : ℕ} (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (K : ℝ) (hK : 0 ≤ K)
    (hwarm : ((K : ℂ) • stationaryDiagonal π - ρ).PosSemidef)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (K * s) := by
  have hv := stationaryAmplitude_normalized π (fun i => (hπ i).le) hπSum
  have hσ := couplingIterate_preservesDensity π hπ C hCP hstat m ρ hρ
  have h := pure_trace_le_leakage (stationaryAmplitude π) hv _ hσ
  rw [← qsampleMatrix_eq_outerProduct] at h
  exact h.trans (Real.sqrt_le_sqrt
    (operator_warm_coupling_projection_bound π hπ hπSum C hC hCP hstat ρ K hK hwarm
      m s hs hsurvival))

/-- The same coherent warm reference, actual loaded density and imperfect calls.
This charges loading and every implemented call rather than assuming the output
already obeys the ideal convergence bound. -/
theorem operator_warm_implemented_bound
    {N : ℕ} (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (σ : Operator N) (hσ : IsDensityOperator σ) (K : ℝ) (hK : 0 ≤ K)
    (hwarm : ((K : ℂ) • stationaryDiagonal π - σ).PosSemidef)
    (S : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) (s η ηload : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s)
    (hload : Matrix.traceNorm (ρ - σ) / 2 ≤ ηload)
    (hstep : ∀ j < m, ∀ X : Operator N, IsDensityOperator X →
      Matrix.traceNorm ((S j).map X - couplingLift π C X) / 2 ≤ η) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S m).map ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (K * s) + ηload + (m : ℝ) * η := by
  have hi := operator_warm_coupling_trace_bound π hπ hπSum C hC hCP hstat σ hσ
    K hK hwarm m s hs hsurvival
  have he := Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun_halfTrace_error (couplingChannel π hπ C hCP hstat) S η m hstep ρ hρ
  rw [repeated_couplingChannel_eq] at he
  have hc := channel_hermitian_trace_contraction
    (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.repeatedChannel (couplingChannel π hπ C hCP hstat) m)
    (hρ.1.isHermitian.sub hσ.1.isHermitian)
  rw [map_sub, repeated_couplingChannel_eq, repeated_couplingChannel_eq] at hc
  have ht₁ := Matrix.traceNorm_add_le
    ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S m).map ρ - couplingIterate π C m ρ)
    (couplingIterate π C m ρ - qsampleMatrix π)
  have ht₂ := Matrix.traceNorm_add_le
    (couplingIterate π C m ρ - couplingIterate π C m σ)
    (couplingIterate π C m σ - qsampleMatrix π)
  rw [sub_add_sub_cancel] at ht₁ ht₂
  linarith

/-- The existing pure-target fidelity bridge specialized to this question's
actual qsample matrix. It does not assume convergence or an input certificate. -/
theorem coupling_qsample_trace_le_leakage {N : ℕ} (π : Fin N → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hπSum : ∑ i, π i = 1)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) :
    Matrix.traceNorm (ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (Matrix.trace ((1 - qsampleMatrix π) * ρ)).re := by
  have h := pure_trace_le_leakage (stationaryAmplitude π)
    (stationaryAmplitude_normalized π hπ hπSum) ρ hρ
  simpa only [qsampleMatrix_eq_outerProduct] using h

end QuantumAlgorithmResearch.CouplingWarmStart
