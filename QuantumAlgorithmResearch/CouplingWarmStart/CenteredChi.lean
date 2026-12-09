import QuantumAlgorithmResearch.CouplingWarmStart.CenteredSupport
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The Euclidean operator norm of the centered initial input

The public definition uses a continuous linear map on Euclidean space, so its
meaning is independent of the matrix norm scope at a use site.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {N : ℕ}
noncomputable section

local instance : CStarAlgebra (Operator N) where

/-- The literal Euclidean operator norm, including off-diagonal coherences. -/
def couplingChi (π : Fin N → ℝ) (ρ : Operator N) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N) (couplingCenteredInput π ρ)‖

theorem couplingChi_nonneg (π : Fin N → ℝ) (ρ : Operator N) :
    0 ≤ couplingChi π ρ := norm_nonneg _

theorem couplingCentering_idempotent (N : ℕ) :
    couplingCentering N * couplingCentering N = couplingCentering N := by
  cases N with
  | zero => ext i; exact Fin.elim0 i
  | succ k =>
    calc
      _ = couplingCentering (k+1) *
          (couplingDifferenceFrame k * couplingDifferenceCoordinates k) := by
        rw [couplingDifferenceFrame_coordinates]
      _ = (couplingCentering (k+1) * couplingDifferenceFrame k) *
          couplingDifferenceCoordinates k := by rw [Matrix.mul_assoc]
      _ = _ := by rw [couplingDifferenceFrame_centered, couplingDifferenceFrame_coordinates]

theorem couplingCentering_positive (N : ℕ) : (couplingCentering N).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (couplingCentering N)
  rwa [couplingCentering_hermitian, couplingCentering_idempotent] at h

theorem couplingCentering_complement_positive (N : ℕ) :
    ((1 : Operator N) - couplingCentering N).PosSemidef := by
  have he : ((1 : Operator N) - couplingCentering N)ᴴ *
      ((1 : Operator N) - couplingCentering N) = 1 - couplingCentering N := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, couplingCentering_hermitian,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      couplingCentering_idempotent]
    simp only [Matrix.one_mul]
    abel
  exact he ▸ Matrix.posSemidef_conjTranspose_mul_self _

theorem couplingCenteredInput_positive (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) : (couplingCenteredInput π ρ).PosSemidef := by
  have hp := (couplingUnweight_positive π ρ hρ).mul_mul_conjTranspose_same
    (couplingCentering N)
  have hP : (couplingCentering N)ᴴ = couplingCentering N := couplingCentering_hermitian N
  simpa only [couplingCenteredInput, hP] using hp

theorem couplingCenteredInput_centered (π : Fin N → ℝ) (ρ : Operator N) :
    couplingCentering N * couplingCenteredInput π ρ * couplingCentering N =
      couplingCenteredInput π ρ := by
  unfold couplingCenteredInput
  calc
    _ = (couplingCentering N * couplingCentering N) * couplingUnweight π ρ *
        (couplingCentering N * couplingCentering N) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [couplingCentering_idempotent]

private theorem scalar_one (κ : ℝ) :
    algebraMap ℝ (Operator N) κ = (κ : ℂ) • (1 : Operator N) := by
  ext i j
  simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

private theorem euclidean_norm_le_iff (A : Operator N) (hA : A.PosSemidef)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N) A‖ ≤ κ ↔ ((κ : ℂ) • (1 : Operator N) - A).PosSemidef := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  have h := CStarAlgebra.norm_le_iff_le_algebraMap A hκ hA.nonneg
  rw [scalar_one] at h
  exact h

/-- For positive inputs and a nonnegative cap, χ is exactly the raw centered
Loewner certificate. Neither an output error nor a norm bound is assumed. -/
theorem couplingChi_le_iff (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) (κ : ℝ) (hκ : 0 ≤ κ) :
    couplingChi π ρ ≤ κ ↔
      ((κ : ℂ) • couplingCentering N - couplingCenteredInput π ρ).PosSemidef := by
  have hp := couplingCenteredInput_positive π ρ hρ
  rw [couplingChi, euclidean_norm_le_iff _ hp κ hκ]
  constructor
  · intro h
    have hh := h.mul_mul_conjTranspose_same (couplingCentering N)
    have hP : (couplingCentering N)ᴴ = couplingCentering N := couplingCentering_hermitian N
    simpa only [hP, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
      couplingCentering_idempotent, couplingCenteredInput_centered] using hh
  · intro h
    have hc := (couplingCentering_complement_positive N).smul hκ
    have he : ((κ : ℂ) • couplingCentering N - couplingCenteredInput π ρ) +
        κ • ((1 : Operator N) - couplingCentering N) =
        (κ : ℂ) • (1 : Operator N) - couplingCenteredInput π ρ := by
      have hs (A : Operator N) : κ • A = (κ : ℂ) • A := by
        ext i j
        simp [Complex.real_smul]
      rw [hs, smul_sub]
      abel
    exact he ▸ h.add hc

/-- χ supplies its own centered certificate for every positive input. -/
theorem couplingChi_certificate (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) :
    ((couplingChi π ρ : ℂ) • couplingCentering N - couplingCenteredInput π ρ).PosSemidef :=
  (couplingChi_le_iff π ρ hρ _ (couplingChi_nonneg π ρ)).mp le_rfl

/-- A finite compressed certificate, retaining the nonorthogonal Gram I+J. -/
theorem couplingChi_le_iff_gram (k : ℕ) (π : Fin (k+1) → ℝ)
    (ρ : Operator (k+1)) (hρ : ρ.PosSemidef) (κ : ℝ) (hκ : 0 ≤ κ) :
    couplingChi π ρ ≤ κ ↔
      ((couplingDifferenceFrame k)ᴴ *
        ((κ : ℂ) • (1 : Operator (k+1)) - couplingUnweight π ρ) *
          couplingDifferenceFrame k).PosSemidef := by
  rw [couplingChi_le_iff π ρ hρ κ hκ]
  exact couplingDifferenceFrame_psd_iff k (couplingUnweight π ρ) κ

/-- The actual original channel projection error is bounded by χ times its
actual stationary-weighted survival; no output or certificate premise. -/
theorem couplingChi_projection_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : ρ.PosSemidef)
    (m : ℕ) :
    (Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m ρ)).re ≤
      couplingChi π ρ * stationaryMeanSurvival π C m :=
  centered_coupling_projection_bound π hπ hπSum P C hC hmarginal hCP hswap hstat
    ρ (couplingChi π ρ) (couplingChi_certificate π ρ hρ) m

/-- Full coherent half trace distance for the given CPTP coupling and any
density input, with its literal Euclidean centered parameter. -/
theorem couplingChi_trace_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingChi π ρ * stationaryMeanSurvival π C m) :=
  centered_coupling_trace_bound π hπ hπSum P C hC hmarginal hCP hswap hstat
    ρ hρ (couplingChi π ρ) (couplingChi_certificate π ρ hρ.1) m

/-- The same worst-pair survival envelope gives the initial-sensitive bound. -/
theorem couplingChi_trace_bound_of_survival
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) (s : ℝ) (hsurvival : ∀ i j, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingChi π ρ * s) :=
  centered_coupling_trace_bound_of_survival π hπ hπSum P C hC hmarginal hCP hswap hstat
    ρ hρ (couplingChi π ρ) (couplingChi_nonneg π ρ) (couplingChi_certificate π ρ hρ.1)
    m s hsurvival

end
end QuantumAlgorithmResearch.CouplingWarmStart
