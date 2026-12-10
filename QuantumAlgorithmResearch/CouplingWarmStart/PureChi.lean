import QuantumAlgorithmResearch.CouplingWarmStart.ChiTrace
import Qatlib.Concepts.ChannelTheory.Naimark.ChannelStructureMeasurement
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Explicit centered parameters for pure inputs

All identities use the literal inverse stationary congruence and the Euclidean
continuous-linear-operator norm. No state-preparation or data-access oracle is
provided by these analytical identities.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {N : ℕ}
noncomputable section

private theorem euclidean_outer_norm (v : Fin N → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N) (outerProduct v)‖ =
      ∑ i, Complex.normSq (v i) := by
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hl : Matrix.toEuclideanLin (outerProduct v) =
      (InnerProductSpace.rankOne ℂ x x).toLinearMap := by
    apply Matrix.toEuclideanLin.symm.injective
    simpa only [LinearEquiv.symm_apply_apply, x, WithLp.ofLp_toLp, outerProduct,
      Matrix.vecMulVec, Pi.star_apply, starRingEnd_apply] using
      (InnerProductSpace.symm_toEuclideanLin_rankOne x x).symm
  have he : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N) (outerProduct v) =
      InnerProductSpace.rankOne ℂ x x := by
    ext1 z
    exact congrArg (fun f : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) => f z) hl
  rw [he, InnerProductSpace.norm_rankOne, ← pow_two, EuclideanSpace.norm_sq_eq]
  simp [x, Complex.sq_norm]

/-- Unweighting a pure matrix is the outer product of its unweighted vector. -/
theorem couplingUnweight_outerProduct (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingUnweight π (outerProduct ψ) =
      outerProduct (fun i => ψ i / stationaryAmplitude π i) := by
  ext i j
  simp [couplingUnweight, outerProduct_apply, stationaryWeight, stationaryAmplitude,
    map_div₀, div_mul_div_comm]

/-- The complete centered matrix of a pure input is itself a literal outer product. -/
theorem couplingCenteredInput_outerProduct (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingCenteredInput π (outerProduct ψ) =
      outerProduct (couplingCentering N *ᵥ (fun i => ψ i / stationaryAmplitude π i)) := by
  rw [couplingCenteredInput, couplingUnweight_outerProduct,
    Qatlib.Concepts.ChannelTheory.Naimark.outerProduct_mulVec]
  have hP : (couplingCentering N)ᴴ = couplingCentering N := couplingCentering_hermitian N
  rw [hP]

/-- A pure input's actual χ is the squared Euclidean length of its centered,
inverse-stationary vector. No normalization or positivity of π is needed here. -/
theorem couplingChi_outerProduct (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) =
      ∑ i, Complex.normSq ((couplingCentering N *ᵥ
        (fun j => ψ j / stationaryAmplitude π j)) i) := by
  rw [couplingChi, couplingCenteredInput_outerProduct, euclidean_outer_norm]

/-- A rank-at-most-one centered input has operator norm equal to its real trace. -/
theorem couplingChi_pure_trace (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) =
      (Matrix.trace (couplingCenteredInput π (outerProduct ψ))).re := by
  rw [couplingChi, couplingCenteredInput_outerProduct, euclidean_outer_norm]
  simp [Matrix.trace, Matrix.diag, outerProduct_apply, Complex.mul_conj]

/-- The explicit pure-input parameter. The algebraic identity also covers zero
stationary weights using Lean's zero-division convention. Physical consumers
retain strictly positive normalized π and a normalized ψ. -/
theorem couplingChi_pure_formula (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) =
      (∑ i, Complex.normSq (ψ i) / π i) -
        (N : ℝ)⁻¹ * Complex.normSq (∑ i, ψ i / (Real.sqrt (π i) : ℂ)) := by
  have hs : (∑ i, ∑ j, outerProduct ψ i j / stationaryWeight π i j) =
      (Complex.normSq (∑ i, ψ i / stationaryAmplitude π i) : ℂ) := by
    change (∑ i, ∑ j, couplingUnweight π (outerProduct ψ) i j) = _
    rw [couplingUnweight_outerProduct]
    simp only [outerProduct_apply]
    simp_rw [← Finset.mul_sum]
    rw [← map_sum, ← Finset.sum_mul, Complex.mul_conj]
  have ht := congrArg Complex.re (couplingCenteredInput_trace π hπ (outerProduct ψ))
  rw [hs, ← couplingChi_pure_trace] at ht
  have hn : (N : ℂ)⁻¹ = ((N : ℝ)⁻¹ : ℂ) := by simp
  simpa [hn, outerProduct_apply, Complex.mul_conj, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, stationaryAmplitude] using ht

/-- The explicit trace upper bound is exact for every pure matrix. -/
theorem couplingChi_pure_traceParameter (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) = couplingTraceParameter π (outerProduct ψ) := by
  rw [couplingChi_pure_trace, couplingCenteredInput_trace_re π hπ]

/-- A basis state can retain the worst inverse stationary-probability loss. -/
theorem couplingChi_basis_formula (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (x : Fin N) :
    couplingChi π (outerProduct (Qatlib.Foundations.PureStateMath.Ket x)) = (1 - (N : ℝ)⁻¹) / π x := by
  rw [couplingChi_pure_formula π hπ]
  simp [Qatlib.Foundations.PureStateMath.Ket, Complex.normSq_ofReal, Real.mul_self_sqrt (hπ x),
    ite_div]
  ring
/-- A normalized pure input has the explicit scalar initial-sensitive bound. -/
theorem coupling_pure_trace_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ψ : Fin N → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m (outerProduct ψ) - qsampleMatrix π) / 2 ≤
      Real.sqrt (((∑ i, Complex.normSq (ψ i) / π i) -
        (N : ℝ)⁻¹ * Complex.normSq (∑ i, ψ i / (Real.sqrt (π i) : ℂ))) * stationaryMeanSurvival π C m) := by
  have h := couplingChi_trace_bound π hπ hπSum P C hC hmarginal hCP hswap hstat
    (outerProduct ψ) (isDensityOperator_outerProduct hψ) m
  rwa [couplingChi_pure_formula π (fun i => (hπ i).le) ψ] at h

/-- A normalized pure input has the explicit scalar initial-sensitive bound. -/
theorem coupling_pure_trace_bound_of_survival
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ψ : Fin N → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (m : ℕ) (s : ℝ) (hsurvival : ∀ i j, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m (outerProduct ψ) - qsampleMatrix π) / 2 ≤
      Real.sqrt (((∑ i, Complex.normSq (ψ i) / π i) -
        (N : ℝ)⁻¹ * Complex.normSq (∑ i, ψ i / (Real.sqrt (π i) : ℂ))) * s) := by
  have h := couplingChi_trace_bound_of_survival π hπ hπSum P C hC hmarginal hCP hswap hstat
    (outerProduct ψ) (isDensityOperator_outerProduct hψ) m s hsurvival
  rwa [couplingChi_pure_formula π (fun i => (hπ i).le) ψ] at h


end
end QuantumAlgorithmResearch.CouplingWarmStart
