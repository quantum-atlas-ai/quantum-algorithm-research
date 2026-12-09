import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceTraceNorm
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionCoherent
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# General Finite-Dimensional Reflection-Square Generators ($H^2 = P$) and Operational Trace-Norm Supremum

This module closes the remaining generality and operational trace-norm gaps for
`S4-OPEN-FRESH-DEVICE / G46`:

1. **General Finite-Dimensional Reflection-Square Generator $H$ on `Fin d` (`Hᴴ = H`, `H * H = P`)**:
   Defines `IsReflectionSquareGenerator H P`, the Euler-formula unitary response
   `genUnitary H P η = (1 - P) + cos(η) • P - (I * sin(η)) • H`, its adjoint and angle-addition /
   cross-product identities (`genUnitary_conjTranspose`, `genUnitary_mul`, `genUnitary_mul_neg`,
   `genUnitary_mem_unitaryGroup`), the fresh coherent-label Kraus step `genStepKraus` and isometric
   map `genQueryIso`, and their exact cross-Gram identities (`genStepKraus_cross`, `genQueryIso_cross`).

2. **Both Official `G46` Regimes for Arbitrary Finite-Dimensional `(H, P)` via Actual `queryRun`**:
   - **Regime 1 (`P = 1` on `Fin d`)**: Proves `gen_full_support_overlap_and_tv`, establishing that
     for every `T : ℕ`, causal control `ctrl`, and unit initial state `ψ₀`, the executed `queryRun`
     states have exact inner product `cos(ϕ - θ) ^ T`, every terminal finite `Instrument` has total
     variation distance at most `sqrt(1 - cos(ϕ - θ) ^ (2 * T))`, and trivial identity control with
     an explicit binary `Instrument` attains `sqrt(1 - cos(ϕ - θ) ^ (2 * T))`.
   - **Regime 2 (`ran(P) ≠ 0` and `ker(P) ≠ 0` on `Fin d`)**: Proves the universal overlap lower
     bound and terminal `Instrument` total variation upper bound `optimalCurve (cos(ϕ - θ)) T`
     (`gen_nontrivial_kernel_tv_upper`), the active/dark mixing-angle formula, and the explicit
     `T`-step causal `queryRun` control and binary `Instrument` attainment of
     `optimalCurve (cos(ϕ - θ)) T` (`gen_nontrivial_kernel_attainment`).

3. **Operational Trace-Norm Supremum Identity (`pure_instrument_tv_supremum_eq_sqrt_one_sub_sq`)**:
   Proves that for any two unit vectors `ψ φ : EuclideanSpace ℂ (Fin N)`, every finite
   `Instrument` has output total variation distance at most `sqrt(1 - ‖inner ℂ ψ φ‖ ^ 2)`,
   constructs an explicit attaining binary `Instrument Bool N 2` reaching exact equality
   `finiteTotalVariation = sqrt(1 - ‖inner ℂ ψ φ‖ ^ 2)`, and establishes the `sSup` identity.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceGeneralGenerator

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceAttainment FreshDeviceFeedback FreshDeviceKraus FreshDeviceReadout
open FreshDeviceHelstrom FreshDeviceTraceNorm
open FreshDeviceQubitAttainment (coeffPlus coeffMinus coefficient_data)
open scoped BigOperators InnerProductSpace Kronecker

/-! ## Basic Abbreviations for Total Variation, Optimal Curve, and Reference Runs -/

/-- Total variation distance (half $L^1$ distance) between two distributions on a finite type `O`. -/
abbrev finiteTotalVariation {O : Type*} [Fintype O] (p q : O → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ o : O, |p o - q o|

/-- The optimal sequential fresh-device discrimination curve `sqrt(1 - overlapFloor c T ^ 2)`. -/
abbrev optimalCurve (c : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (1 - (overlapFloor c T) ^ 2)

/-- Pure-state density matrix `|ψ⟩⟨ψ|` associated with a Euclidean vector `ψ : EuclideanSpace ℂ (Fin N)`. -/
abbrev pureState {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N)) : Operator N :=
  outerProduct ψ.ofLp

/-- Pure-state density matrix on `Fin D` obtained by relabeling a Euclidean vector on `Idx` along `e : Idx ≃ Fin D`. -/
abbrev indexedPureState {Idx : Type} [Fintype Idx] {D : ℕ}
    (e : Idx ≃ Fin D) (ψ : EuclideanSpace ℂ Idx) : Operator D :=
  outerProduct (relabelState e ψ.ofLp)

/-- Canonical pure-state density matrix on `Fin (Fintype.card Idx)` via `Fintype.equivFin Idx`. -/
def canonicalPureState {Idx : Type} [Fintype Idx]
    (ψ : EuclideanSpace ℂ Idx) : Operator (Fintype.card Idx) :=
  indexedPureState (Fintype.equivFin Idx) ψ

/-- Single-step fresh-label Hilbert space `EuclideanSpace ℂ (Bool × Fin d)`. -/
abbrev LabelSpace (d : ℕ) : Type :=
  EuclideanSpace ℂ (Bool × Fin d)

/-- Step-`step` Hilbert space with data `Fin d`, reference `Fin m`, and `step` retained Boolean flags. -/
abbrev ReferenceSpace (d m step : ℕ) : Type :=
  Space (Fin m) d step

/-- Causal common-control sequence on data `Fin d` and reference `Fin m`. -/
abbrev CoherentControl (d m : ℕ) : Type :=
  ∀ step : ℕ, ReferenceSpace d m step →ₗᵢ[ℂ] ReferenceSpace d m step

/-! ## Part 1: General Finite-Dimensional Reflection-Square Generator $H$ on `Fin d` -/

/-- A finite-dimensional Hermitian generator `H` whose square is a projection `P`
supporting `H` (`Hᴴ = H`, `H * H = P`, `H * P = H`). -/
structure IsReflectionSquareGenerator {d : ℕ} (H P : Matrix (Fin d) (Fin d) ℂ) : Prop where
  hH : Hᴴ = H
  hsq : H * H = P
  hHP : H * P = H

theorem proj_isHermitian {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : Pᴴ = P := by
  rw [← h.hsq, Matrix.conjTranspose_mul, h.hH]

theorem comm_proj {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : P * H = H := by
  calc
    P * H = (H * H) * H := by rw [h.hsq]
    _ = H * (H * H) := by rw [Matrix.mul_assoc]
    _ = H * P := by rw [h.hsq]
    _ = H := h.hHP

theorem proj_idem {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : P * P = P := by
  calc
    P * P = (H * H) * P := by rw [h.hsq]
    _ = H * (H * P) := by rw [Matrix.mul_assoc]
    _ = H * H := by rw [h.hHP]
    _ = P := h.hsq

theorem compl_isHermitian {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : (1 - P)ᴴ = 1 - P := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, proj_isHermitian h]

theorem compl_mul_proj {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : (1 - P) * P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, proj_idem h, sub_self]

theorem proj_mul_compl {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : P * (1 - P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, proj_idem h, sub_self]

theorem compl_mul_gen {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : (1 - P) * H = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, comm_proj h, sub_self]

theorem gen_mul_compl {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : H * (1 - P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, h.hHP, sub_self]

theorem compl_idem {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.mul_one, compl_mul_proj h, sub_zero]

/-- Euler-formula unitary response `exp(-i η H) = (1 - P) + cos(η) • P - (i sin(η)) • H` on `Fin d`. -/
def genUnitary {d : ℕ} (H P : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 - P) + ((Real.cos η : ℂ) • P) - ((Complex.I * (Real.sin η : ℂ)) • H)

theorem genUnitary_zero {d : ℕ} (H P : Matrix (Fin d) (Fin d) ℂ) :
    genUnitary H P 0 = 1 := by
  unfold genUnitary
  simp [Real.cos_zero, Real.sin_zero]

theorem genUnitary_conjTranspose {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (η : ℝ) :
    (genUnitary H P η)ᴴ = genUnitary H P (-η) := by
  unfold genUnitary
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    compl_isHermitian h, Matrix.conjTranspose_smul, proj_isHermitian h,
    Matrix.conjTranspose_smul, h.hH]
  have hcos : star (Real.cos η : ℂ) = (Real.cos (-η) : ℂ) := by
    rw [Real.cos_neg, Complex.star_def, Complex.conj_ofReal]
  have hsin : star (Complex.I * (Real.sin η : ℂ)) = Complex.I * (Real.sin (-η) : ℂ) := by
    rw [Real.sin_neg, Complex.ofReal_neg, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hcos, hsin]

private theorem three_term_mul {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (a₁ b₁ a₂ b₂ : ℂ) :
    ((1 - P) + a₁ • P - b₁ • H) * ((1 - P) + a₂ • P - b₂ • H) =
      (1 - P) + (a₁ * a₂ + b₁ * b₂) • P - (a₁ * b₂ + b₁ * a₂) • H := by
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    proj_idem h, comm_proj h, h.hHP, h.hsq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem genUnitary_mul {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (α β : ℝ) :
    genUnitary H P α * genUnitary H P β = genUnitary H P (α + β) := by
  unfold genUnitary
  rw [three_term_mul h]
  have hP : (Real.cos α : ℂ) * (Real.cos β : ℂ) +
      (Complex.I * (Real.sin α : ℂ)) * (Complex.I * (Real.sin β : ℂ)) =
      (Real.cos (α + β) : ℂ) := by
    rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    calc
      (Real.cos α : ℂ) * (Real.cos β : ℂ) +
          (Complex.I * (Real.sin α : ℂ)) * (Complex.I * (Real.sin β : ℂ))
        = (Real.cos α : ℂ) * (Real.cos β : ℂ) +
            Complex.I ^ 2 * ((Real.sin α : ℂ) * (Real.sin β : ℂ)) := by ring
      _ = (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ) := by
        rw [Complex.I_sq]; ring
  have hH : (Real.cos α : ℂ) * (Complex.I * (Real.sin β : ℂ)) +
      (Complex.I * (Real.sin α : ℂ)) * (Real.cos β : ℂ) =
      Complex.I * (Real.sin (α + β) : ℂ) := by
    rw [Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hP, hH]

theorem genUnitary_mul_neg {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (θ ϕ : ℝ) :
    (genUnitary H P θ)ᴴ * genUnitary H P ϕ =
      (1 - P) + ((Real.cos (ϕ - θ) : ℂ) • P) - ((Complex.I * (Real.sin (ϕ - θ) : ℂ)) • H) := by
  rw [genUnitary_conjTranspose h θ, genUnitary_mul h (-θ) ϕ, show -θ + ϕ = ϕ - θ by ring]
  rfl

theorem genUnitary_mem_unitaryGroup {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (η : ℝ) :
    genUnitary H P η ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    genUnitary_mul_neg h η η, sub_self]
  exact genUnitary_zero H P

/-- Post-calibration unitary branch `K * genUnitary H P (±η)` on `Fin d`. -/
def genBranch {d : ℕ} (H P K : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) (b : Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  K * genUnitary H P (if b then -η else η)

/-- General fresh coherent-label query step Kraus matrix on `Fin d` with known unitary `K`. -/
def genStepKraus {d : ℕ} (H P K : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) (b : Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (K * genUnitary H P (if b then -η else η))

/-- Single-step isometric query map sending `x : EuclideanSpace ℂ (Fin d)` to `LabelSpace d`. -/
def genQueryIso {d : ℕ} (H P K : Matrix (Fin d) (Fin d) ℂ) (η : ℝ)
    (x : EuclideanSpace ℂ (Fin d)) : LabelSpace d :=
  WithLp.toLp 2 (fun p : Bool × Fin d => (genStepKraus H P K η p.1 *ᵥ x.ofLp) p.2)

private theorem half_weight_star_mul :
    star (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [one_div, Complex.ofReal_inv, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]

theorem genBranch_cross {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (b : Bool) :
    (genBranch H P K θ b)ᴴ * genBranch H P K ϕ b =
      genUnitary H P (if b then -(ϕ - θ) else ϕ - θ) := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold genBranch
  calc
    (K * genUnitary H P (if b then -θ else θ))ᴴ *
        (K * genUnitary H P (if b then -ϕ else ϕ))
      = (genUnitary H P (if b then -θ else θ))ᴴ * (Kᴴ * K) *
          genUnitary H P (if b then -ϕ else ϕ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (genUnitary H P (if b then -θ else θ))ᴴ *
          genUnitary H P (if b then -ϕ else ϕ) := by
        rw [hKK, Matrix.mul_one]
    _ = genUnitary H P ((if b then -ϕ else ϕ) - (if b then -θ else θ)) :=
        genUnitary_mul_neg h _ _
    _ = genUnitary H P (if b then -(ϕ - θ) else ϕ - θ) := by
        rcases b with _ | _
        · simp
        · simp
          congr 1
          ring

theorem genUnitary_average {d : ℕ} (H P : Matrix (Fin d) (Fin d) ℂ) (δ : ℝ) :
    (1 / 2 : ℂ) • (genUnitary H P δ + genUnitary H P (-δ)) =
      (1 - P) + ((Real.cos δ : ℂ) • P) := by
  unfold genUnitary
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Exact cross-Gram identity for the general Kraus branches `genStepKraus`. -/
theorem genStepKraus_cross {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) :
    ∑ b : Bool, (genStepKraus H P K θ b)ᴴ * genStepKraus H P K ϕ b =
      (1 - P) + ((Real.cos (ϕ - θ) : ℂ) • P) := by
  rw [Fintype.sum_bool]
  have hbranch (b : Bool) :
      (genStepKraus H P K θ b)ᴴ * genStepKraus H P K ϕ b =
        (1 / 2 : ℂ) • genUnitary H P (if b then -(ϕ - θ) else ϕ - θ) := by
    unfold genStepKraus
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      half_weight_star_mul]
    exact congrArg ((1 / 2 : ℂ) • ·) (genBranch_cross h hK θ ϕ b)
  rw [hbranch true, hbranch false]
  simp only [↓reduceIte, Bool.false_eq_true, ← smul_add]
  rw [add_comm (genUnitary H P (-(ϕ - θ))), genUnitary_average]

theorem genStepKraus_complete {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (η : ℝ) :
    ∑ b : Bool, (genStepKraus H P K η b)ᴴ * genStepKraus H P K η b = 1 := by
  rw [genStepKraus_cross h hK η η, sub_self, Real.cos_zero, Complex.ofReal_one,
    one_smul, sub_add_cancel]

private theorem matrix_one_toEuclideanLin {I : Type} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ I) : (1 : Matrix I I ℂ).toEuclideanLin x = x := by
  change WithLp.toLp 2 ((1 : Matrix I I ℂ) *ᵥ x.ofLp) = x
  rw [Matrix.one_mulVec]

/-- Exact inner-product cross-Gram identity for `genQueryIso` on arbitrary `x y : EuclideanSpace ℂ (Fin d)`. -/
theorem genQueryIso_cross {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ y) =
      inner ℂ x ((1 - P).toEuclideanLin y) +
        ((Real.cos (ϕ - θ) : ℝ) : ℂ) * inner ℂ x (P.toEuclideanLin y) ∧
    inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ y) =
      ((1 - Real.cos (ϕ - θ) : ℝ) : ℂ) * inner ℂ x ((1 - P).toEuclideanLin y) +
        ((Real.cos (ϕ - θ) : ℝ) : ℂ) * inner ℂ x y := by
  have hsum :
      inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ y) =
        ∑ b : Bool, inner ℂ ((genStepKraus H P K θ b).toEuclideanLin x)
          ((genStepKraus H P K ϕ b).toEuclideanLin y) := by
    change (∑ p : Bool × Fin d,
        (genStepKraus H P K ϕ p.1 *ᵥ y.ofLp) p.2 *
          star ((genStepKraus H P K θ p.1 *ᵥ x.ofLp) p.2)) =
      ∑ b : Bool, ∑ i : Fin d,
        (genStepKraus H P K ϕ b *ᵥ y.ofLp) i *
          star ((genStepKraus H P K θ b *ᵥ x.ofLp) i)
    exact Fintype.sum_prod_type _
  have hmat :
      (∑ b : Bool, inner ℂ ((genStepKraus H P K θ b).toEuclideanLin x)
          ((genStepKraus H P K ϕ b).toEuclideanLin y)) =
        inner ℂ x (((1 - P) + ((Real.cos (ϕ - θ) : ℂ) • P)).toEuclideanLin y) := by
    simp_rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner]
    rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum, genStepKraus_cross h hK θ ϕ]
  have hfirst :
      inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ y) =
        inner ℂ x ((1 - P).toEuclideanLin y) +
          ((Real.cos (ϕ - θ) : ℝ) : ℂ) * inner ℂ x (P.toEuclideanLin y) := by
    rw [hsum, hmat]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hdecomp : inner ℂ x (P.toEuclideanLin y) =
      inner ℂ x y - inner ℂ x ((1 - P).toEuclideanLin y) := by
    simp only [map_sub, LinearMap.sub_apply, inner_sub_right, matrix_one_toEuclideanLin]
    ring
  rw [hdecomp, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Hermitian idempotent projection inner product equals squared Euclidean norm. -/
theorem proj_inner_self_eq_norm_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP_herm : Pᴴ = P) (hP_idem : P * P = P) (x : EuclideanSpace ℂ (Fin d)) :
    inner ℂ x (P.toEuclideanLin x) = ((‖P.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
  calc
    inner ℂ x (P.toEuclideanLin x)
      = inner ℂ x ((Pᴴ * P).toEuclideanLin x) := by rw [hP_herm, hP_idem]
    _ = inner ℂ (P.toEuclideanLin x) (P.toEuclideanLin x) := (Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner P P x x).symm
    _ = ((‖P.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]

/-- Pythagorean norm decomposition for `P` and `1 - P` under `IsReflectionSquareGenerator H P`. -/
theorem proj_compl_norm_sq_add {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (x : EuclideanSpace ℂ (Fin d)) :
    ‖(1 - P).toEuclideanLin x‖ ^ 2 + ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have hC : (((‖(1 - P).toEuclideanLin x‖ ^ 2 + ‖P.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ)) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add,
      ← proj_inner_self_eq_norm_sq (compl_isHermitian h) (compl_idem h) x,
      ← proj_inner_self_eq_norm_sq (proj_isHermitian h) (proj_idem h) x,
      ← inner_add_right, ← LinearMap.add_apply, ← map_add, sub_add_cancel,
      matrix_one_toEuclideanLin, hx]
  exact Complex.ofReal_injective hC

theorem proj_norm_sq_bounds {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (x : EuclideanSpace ℂ (Fin d)) :
    0 ≤ ‖P.toEuclideanLin x‖ ^ 2 ∧ ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine ⟨sq_nonneg _, ?_⟩
  have hpyth := proj_compl_norm_sq_add h x
  have hnonneg : 0 ≤ ‖(1 - P).toEuclideanLin x‖ ^ 2 := sq_nonneg _
  linarith

/-- Same-input inner product and isometric norm preservation for `genQueryIso`. -/
theorem genQueryIso_same_input {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (x : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x) =
      (((1 - Real.cos (ϕ - θ)) * ‖(1 - P).toEuclideanLin x‖ ^ 2 +
        Real.cos (ϕ - θ) * ‖x‖ ^ 2 : ℝ) : ℂ) ∧
    inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x) =
      ((‖(1 - P).toEuclideanLin x‖ ^ 2 +
        Real.cos (ϕ - θ) * ‖P.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
  have hcross := genQueryIso_cross h hK θ ϕ x x
  have h1P := proj_inner_self_eq_norm_sq (compl_isHermitian h) (compl_idem h) x
  have hP := proj_inner_self_eq_norm_sq (proj_isHermitian h) (proj_idem h) x
  have hx : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  constructor
  · rw [hcross.2, h1P, hx]
    push_cast
    ring
  · rw [hcross.1, h1P, hP]
    push_cast
    ring

theorem genQueryIso_norm {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (η : ℝ) (x : EuclideanSpace ℂ (Fin d)) :
    ‖genQueryIso H P K η x‖ = ‖x‖ := by
  have hself := (genQueryIso_same_input h hK η η x).1
  have hlhs : inner ℂ (genQueryIso H P K η x) (genQueryIso H P K η x) =
      ((‖genQueryIso H P K η x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hlhs, sub_self, Real.cos_zero, sub_self, zero_mul, zero_add, one_mul] at hself
  have hsq : ‖genQueryIso H P K η x‖ ^ 2 = ‖x‖ ^ 2 := Complex.ofReal_injective hself
  nlinarith [norm_nonneg (genQueryIso H P K η x), norm_nonneg x]

/-! ## Part 3: Operational Trace-Norm Supremum Identity for Pure States -/

section OperationalSupremum

/-- Isometric coordinate embedding of `Fin N` into the tail of `Fin (2 + N)`. -/
def embedTail (N : ℕ) : Matrix (Fin (2 + N)) (Fin N) ℂ :=
  (1 : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ).submatrix id (Fin.natAdd 2)

theorem embedTail_gram (N : ℕ) : (embedTail N)ᴴ * embedTail N = 1 := by
  unfold embedTail
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  calc
    _ = (1 : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ).submatrix (Fin.natAdd 2) (Fin.natAdd 2) :=
      Matrix.one_submatrix_mul (Fin.natAdd 2) (Equiv.refl (Fin (2 + N)))
        ((1 : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ).submatrix id (Fin.natAdd 2))
    _ = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]

theorem embedTail_inner (N : ℕ) (x y : Fin N → ℂ) :
    star (embedTail N *ᵥ x) ⬝ᵥ (embedTail N *ᵥ y) = star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    embedTail_gram, Matrix.vecMul_one]

def idx0 (N : ℕ) : Fin (2 + N) := Fin.castAdd N (0 : Fin 2)
def idx1 (N : ℕ) : Fin (2 + N) := Fin.castAdd N (1 : Fin 2)

theorem idx0_ne_idx1 (N : ℕ) : idx0 N ≠ idx1 N := by
  intro h
  have hval := congrArg Fin.val h
  simp [idx0, idx1] at hval

def plane2N (N : ℕ) (p q : ℝ) : Fin (2 + N) → ℂ :=
  Pi.single (idx0 N) (p : ℂ) + Pi.single (idx1 N) (q : ℂ)

theorem plane2N_inner (N : ℕ) (p q u v : ℝ) :
    star (plane2N N p q) ⬝ᵥ plane2N N u v = ((p * u + q * v : ℝ) : ℂ) := by
  simp [plane2N, star_add, Pi.star_single, dotProduct_add,
    idx0_ne_idx1 N, (idx0_ne_idx1 N).symm]

theorem plane2N_self (N : ℕ) (p q : ℝ) :
    star (plane2N N p q) ⬝ᵥ plane2N N p q = ((p ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  rw [plane2N_inner]
  congr 1
  ring

def leftTarget2N (N : ℕ) (r : ℝ) : Fin (2 + N) → ℂ :=
  plane2N N (coeffPlus r) (coeffMinus r)

def rightTarget2N (N : ℕ) (r : ℝ) : Fin (2 + N) → ℂ :=
  plane2N N (coeffMinus r) (coeffPlus r)

theorem target2N_pair_gram (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    star (leftTarget2N N r) ⬝ᵥ leftTarget2N N r = 1 ∧
      star (rightTarget2N N r) ⬝ᵥ rightTarget2N N r = 1 ∧
      star (leftTarget2N N r) ⬝ᵥ rightTarget2N N r = (r : ℂ) := by
  have hd := coefficient_data r hr0 hr1
  constructor
  · rw [leftTarget2N, plane2N_self]
    exact_mod_cast hd.1
  constructor
  · rw [rightTarget2N, plane2N_self]
    have hn : coeffMinus r ^ 2 + coeffPlus r ^ 2 = 1 := by linarith [hd.1]
    exact_mod_cast hn
  · rw [leftTarget2N, rightTarget2N, plane2N_inner]
    have hc : coeffPlus r * coeffMinus r + coeffMinus r * coeffPlus r = r := by
      nlinarith [hd.2.1]
    exact_mod_cast hc

private def pairCols {I : Type} (x y : I → ℂ) : Matrix I Bool ℂ :=
  fun i b => if b then y i else x i

private theorem pairCols_gram {I : Type} [Fintype I] (x y : I → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ)) :
    (pairCols x y)ᴴ * pairCols x y = (fun b b' : Bool => if b = b' then 1 else (r : ℂ)) := by
  ext b b'
  cases b <;> cases b'
  · exact hxx
  · exact hxy
  · change star y ⬝ᵥ x = (r : ℂ)
    rw [Matrix.star_dotProduct y x, hxy]
    simp
  · exact hyy

/-- Global phase factor aligning an arbitrary complex inner product `z` to `(‖z‖ : ℂ)`. -/
def phaseAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

theorem norm_phaseAlign (z : ℂ) : ‖phaseAlign z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phaseAlign, hz]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [phaseAlign, if_neg hz, norm_div, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, div_self hnorm]

theorem phaseAlign_mul_self (z : ℂ) : phaseAlign z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [phaseAlign, hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    unfold phaseAlign
    rw [if_neg hz, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
      sq, mul_div_cancel_right₀ _ hnorm]

theorem outerProduct_smul_unit {Idx : Type} (ω : ℂ) (hω : ‖ω‖ = 1) (v : Idx → ℂ) :
    outerProduct (ω • v) = outerProduct v := by
  have h1 : ω * star ω = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hω]
    norm_num
  ext i j
  change (ω * v i) * star (ω * v j) = v i * star (v j)
  calc
    (ω * v i) * star (ω * v j) = (ω * star ω) * (v i * star (v j)) := by
      rw [star_mul]; ring
    _ = v i * star (v j) := by rw [h1, one_mul]

private theorem euclidean_dotProduct_eq_inner {I : Type} [Fintype I]
    (x y : EuclideanSpace ℂ I) :
    star x.ofLp ⬝ᵥ y.ofLp = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _

theorem helstrom_transport_exists {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ∃ U : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ,
      U ∈ Matrix.unitaryGroup (Fin (2 + N)) ℂ ∧
      U *ᵥ (embedTail N *ᵥ ψ.ofLp) = leftTarget2N N ‖inner ℂ ψ φ‖ ∧
      U *ᵥ (embedTail N *ᵥ (phaseAlign (inner ℂ ψ φ) • φ).ofLp) =
        rightTarget2N N ‖inner ℂ ψ φ‖ := by
  let r := ‖inner ℂ ψ φ‖
  let ω := phaseAlign (inner ℂ ψ φ)
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := by
    calc
      r ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have hω_norm : ‖ω • φ‖ = 1 := by
    rw [norm_smul, norm_phaseAlign, hφ, mul_one]
  have hxx : star (embedTail N *ᵥ ψ.ofLp) ⬝ᵥ (embedTail N *ᵥ ψ.ofLp) = 1 := by
    rw [embedTail_inner, euclidean_dotProduct_eq_inner]
    simp [inner_self_eq_norm_sq_to_K, hψ]
  have hyy : star (embedTail N *ᵥ (ω • φ).ofLp) ⬝ᵥ (embedTail N *ᵥ (ω • φ).ofLp) = 1 := by
    rw [embedTail_inner, euclidean_dotProduct_eq_inner]
    simp [inner_self_eq_norm_sq_to_K, hω_norm]
  have hxy : star (embedTail N *ᵥ ψ.ofLp) ⬝ᵥ (embedTail N *ᵥ (ω • φ).ofLp) = (r : ℂ) := by
    rw [embedTail_inner, euclidean_dotProduct_eq_inner, inner_smul_right]
    exact phaseAlign_mul_self (inner ℂ ψ φ)
  have ht := target2N_pair_gram N r hr0 hr1
  have hg :
      (pairCols (embedTail N *ᵥ ψ.ofLp) (embedTail N *ᵥ (ω • φ).ofLp))ᴴ *
        pairCols (embedTail N *ᵥ ψ.ofLp) (embedTail N *ᵥ (ω • φ).ofLp) =
      (pairCols (leftTarget2N N r) (rightTarget2N N r))ᴴ *
        pairCols (leftTarget2N N r) (rightTarget2N N r) := by
    rw [pairCols_gram _ _ r hxx hyy hxy, pairCols_gram _ _ r ht.1 ht.2.1 ht.2.2]
  obtain ⟨U, hU, h⟩ := gram_equal_actual_unitary_transport (Fin (2 + N)) Bool
    (pairCols (embedTail N *ᵥ ψ.ofLp) (embedTail N *ᵥ (ω • φ).ofLp))
    (pairCols (leftTarget2N N r) (rightTarget2N N r)) hg
  refine ⟨U, hU, ?_, ?_⟩
  · exact congrArg (fun M : Matrix (Fin (2 + N)) Bool ℂ => fun i => M i false) h
  · exact congrArg (fun M : Matrix (Fin (2 + N)) Bool ℂ => fun i => M i true) h

def helstromTransportUnitary {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ :=
  Classical.choose (helstrom_transport_exists ψ φ hψ hφ)

theorem helstromTransportUnitary_spec {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    helstromTransportUnitary ψ φ hψ hφ ∈ Matrix.unitaryGroup (Fin (2 + N)) ℂ ∧
      helstromTransportUnitary ψ φ hψ hφ *ᵥ (embedTail N *ᵥ ψ.ofLp) =
        leftTarget2N N ‖inner ℂ ψ φ‖ ∧
      helstromTransportUnitary ψ φ hψ hφ *ᵥ
          (embedTail N *ᵥ (phaseAlign (inner ℂ ψ φ) • φ).ofLp) =
        rightTarget2N N ‖inner ℂ ψ φ‖ :=
  Classical.choose_spec (helstrom_transport_exists ψ φ hψ hφ)

def plusProj2N (N : ℕ) : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ :=
  Matrix.diagonal (fun i => if i = idx0 N then 1 else 0)

def minusProj2N (N : ℕ) : Matrix (Fin (2 + N)) (Fin (2 + N)) ℂ :=
  1 - plusProj2N N

theorem proj2N_pair (N : ℕ) :
    (plusProj2N N)ᴴ * plusProj2N N + (minusProj2N N)ᴴ * minusProj2N N = 1 := by
  have hp : (plusProj2N N)ᴴ = plusProj2N N := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = idx0 N <;> simp [plusProj2N, Matrix.conjTranspose_apply, hi]
    · simp [plusProj2N, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hpp : plusProj2N N * plusProj2N N = plusProj2N N := by
    rw [plusProj2N, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hm : (minusProj2N N)ᴴ = minusProj2N N := by
    rw [minusProj2N, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hmm : minusProj2N N * minusProj2N N = minusProj2N N := by
    unfold minusProj2N
    simp only [mul_sub, sub_mul, mul_one, one_mul, hpp, sub_self, sub_zero]
  rw [hp, hm, hpp, hmm, minusProj2N]
  exact add_sub_cancel (plusProj2N N) 1

theorem plusProj2N_plane (N : ℕ) (p q : ℝ) :
    plusProj2N N *ᵥ plane2N N p q = plane2N N p 0 := by
  ext i
  by_cases hi : i = idx0 N
  · subst i
    simp [plusProj2N, Matrix.mulVec_diagonal, plane2N, idx0_ne_idx1 N]
  · simp [plusProj2N, Matrix.mulVec_diagonal, plane2N, hi]

theorem minusProj2N_plane (N : ℕ) (p q : ℝ) :
    minusProj2N N *ᵥ plane2N N p q = plane2N N 0 q := by
  rw [minusProj2N, Matrix.sub_mulVec, Matrix.one_mulVec, plusProj2N_plane]
  ext i
  simp only [plane2N, Pi.sub_apply, Pi.add_apply, Complex.ofReal_zero,
    Pi.single_zero, Pi.zero_apply, add_zero, zero_add]
  ring

def helstromKraus2N {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (b : Bool) : Matrix (Fin (2 + N)) (Fin N) ℂ :=
  (if b then plusProj2N N else minusProj2N N) *
    helstromTransportUnitary ψ φ hψ hφ * embedTail N

theorem helstromKraus2N_complete {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ∑ b : Bool, (helstromKraus2N ψ φ hψ hφ b)ᴴ * helstromKraus2N ψ φ hψ hφ b = 1 := by
  have hU : (helstromTransportUnitary ψ φ hψ hφ)ᴴ * helstromTransportUnitary ψ φ hψ hφ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (helstromTransportUnitary_spec ψ φ hψ hφ).1.1
  rw [Fintype.sum_bool]
  unfold helstromKraus2N
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_mul]
  calc
    _ = (embedTail N)ᴴ *
        ((helstromTransportUnitary ψ φ hψ hφ)ᴴ *
          ((plusProj2N N)ᴴ * plusProj2N N + (minusProj2N N)ᴴ * minusProj2N N) *
          helstromTransportUnitary ψ φ hψ hφ) * embedTail N := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [proj2N_pair, Matrix.mul_one, hU, Matrix.mul_one, embedTail_gram]

/-- Binary Helstrom instrument `Instrument Bool N (2 + N)` for any two unit vectors `ψ, φ`. -/
def helstromAttainingInstrument2N {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : Instrument Bool N (2 + N) :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (helstromKraus2N ψ φ hψ hφ) (helstromKraus2N_complete ψ φ hψ hφ)

/-- Trace-preserving reset Kraus family mapping `Fin M` to `Fin 2`. -/
def resetToTwoKraus (M : ℕ) (m : Fin M) : Matrix (Fin 2) (Fin M) ℂ :=
  Matrix.single (0 : Fin 2) m (1 : ℂ)

theorem resetToTwoKraus_complete (M : ℕ) :
    ∑ m : Fin M, (resetToTwoKraus M m)ᴴ * resetToTwoKraus M m = 1 := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm (m : Fin M) :
      ((resetToTwoKraus M m)ᴴ * resetToTwoKraus M m) i j =
        if i = m ∧ j = m then 1 else 0 := by
    simp only [resetToTwoKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single, Matrix.of_apply, Fin.sum_univ_two]
    by_cases him : i = m <;> by_cases hjm : j = m <;> simp [him, hjm, eq_comm]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst j
    simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro m _
    by_cases him : i = m
    · subst m
      simp [Ne.symm hij]
    · simp [him]

def resetToTwoChannel (M : ℕ) : QuantumChannel M 2 :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (resetToTwoKraus M) (resetToTwoKraus_complete M)).forget

/-- Explicit binary Helstrom instrument `Instrument Bool N 2` attaining the trace-norm bound
for any two unit vectors `ψ φ : EuclideanSpace ℂ (Fin N)`. -/
def helstromAttainingInstrument {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : Instrument Bool N 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches
    (fun b => (resetToTwoChannel (2 + N)).map.comp ((helstromAttainingInstrument2N ψ φ hψ hφ).branch b))
    (fun b => (resetToTwoChannel (2 + N)).completelyPositive.comp ((helstromAttainingInstrument2N ψ φ hψ hφ).cp b))
    (by
      intro A
      simp only [LinearMap.comp_apply, ← map_sum]
      rw [(resetToTwoChannel (2 + N)).tracePreserving,
        (helstromAttainingInstrument2N ψ φ hψ hφ).total])

theorem helstromAttainingInstrument_prob_eq_2N {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (ρ : Operator N) (b : Bool) :
    instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) ρ b =
      instrumentProb (helstromAttainingInstrument2N ψ φ hψ hφ) ρ b := by
  unfold instrumentProb helstromAttainingInstrument
  change (Matrix.trace ((resetToTwoChannel (2 + N)).map
    ((helstromAttainingInstrument2N ψ φ hψ hφ).branch b ρ))).re = _
  rw [(resetToTwoChannel (2 + N)).tracePreserving]

private theorem trace_outerProduct_plane2N (N : ℕ) (p q : ℝ) :
    (Matrix.trace (outerProduct (plane2N N p q))).re = p ^ 2 + q ^ 2 := by
  change (Matrix.trace (Matrix.vecMulVec (plane2N N p q) (star (plane2N N p q)))).re = _
  rw [Matrix.trace_vecMulVec, dotProduct_comm, plane2N_self, Complex.ofReal_re]

theorem helstromAttainingInstrument_fullcurve {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    let r := ‖inner ℂ ψ φ‖
    instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) (pureState ψ) true =
        successProbability r ∧
      instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) (pureState φ) true =
        failureProbability r ∧
      instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) (pureState ψ) false =
        failureProbability r ∧
      instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) (pureState φ) false =
        successProbability r := by
  have hr0 : 0 ≤ ‖inner ℂ ψ φ‖ := norm_nonneg _
  have hr1 : ‖inner ℂ ψ φ‖ ≤ 1 := by
    calc
      ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have hd := coefficient_data ‖inner ℂ ψ φ‖ hr0 hr1
  have hU := helstromTransportUnitary_spec ψ φ hψ hφ
  have hφ_state : pureState φ = pureState (phaseAlign (inner ℂ ψ φ) • φ) :=
    (outerProduct_smul_unit (phaseAlign (inner ℂ ψ φ))
      (norm_phaseAlign (inner ℂ ψ φ)) φ.ofLp).symm
  dsimp only
  simp only [helstromAttainingInstrument_prob_eq_2N]
  have hprob (v : Fin N → ℂ) (b : Bool) :
      instrumentProb (helstromAttainingInstrument2N ψ φ hψ hφ) (outerProduct v) b =
        (Matrix.trace (outerProduct ((if b then plusProj2N N else minusProj2N N) *ᵥ
          (helstromTransportUnitary ψ φ hψ hφ *ᵥ (embedTail N *ᵥ v))))).re := by
    change (Matrix.trace (conjBranch (helstromKraus2N ψ φ hψ hφ b) (outerProduct v))).re = _
    rw [conjBranch_outerProduct]
    unfold helstromKraus2N
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hφ_state, pureState, pureState, hprob ψ.ofLp true,
    hprob (phaseAlign (inner ℂ ψ φ) • φ).ofLp true,
    hprob ψ.ofLp false, hprob (phaseAlign (inner ℂ ψ φ) • φ).ofLp false]
  simp only [↓reduceIte, Bool.false_eq_true, hU.2.1, hU.2.2,
    leftTarget2N, rightTarget2N, plusProj2N_plane, minusProj2N_plane,
    trace_outerProduct_plane2N, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add]
  exact ⟨hd.2.2.1, hd.2.2.2, hd.2.2.2, hd.2.2.1⟩

/-- The explicit binary `helstromAttainingInstrument` achieves exact total variation
`sqrt(1 - ‖inner ℂ ψ φ‖ ^ 2)` on any two unit vectors `ψ φ : EuclideanSpace ℂ (Fin N)`. -/
theorem helstromAttainingInstrument_tv {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    let I := helstromAttainingInstrument ψ φ hψ hφ
    finiteTotalVariation (instrumentProb I (pureState ψ)) (instrumentProb I (pureState φ)) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  dsimp only
  let I := helstromAttainingInstrument ψ φ hψ hφ
  let r := ‖inner ℂ ψ φ‖
  have hfull := helstromAttainingInstrument_fullcurve ψ φ hψ hφ
  have h1 : instrumentProb I (pureState ψ) true + instrumentProb I (pureState ψ) false = 1 := by
    rw [hfull.1, hfull.2.2.1]
    exact successProbability_add_failureProbability r
  have h2 : instrumentProb I (pureState φ) true + instrumentProb I (pureState φ) false = 1 := by
    rw [hfull.2.1, hfull.2.2.2]
    exact failureProbability_add_successProbability r
  change (1 / 2 : ℝ) * ∑ b : Bool,
      |instrumentProb I (pureState ψ) b - instrumentProb I (pureState φ) b| =
    Real.sqrt (1 - r ^ 2)
  rw [binary_tv_eq_abs_true _ _ h1 h2, hfull.1, hfull.2.1]
  exact abs_successProbability_sub_failureProbability r

/-- **Operational Trace-Norm Supremum Identity**:
For any two unit vectors `ψ φ : EuclideanSpace ℂ (Fin N)`:
1. Every finite `Instrument Ω N m` has output total variation distance at most
   `sqrt(1 - ‖inner ℂ ψ φ‖ ^ 2)`.
2. The explicit binary `helstromAttainingInstrument ψ φ hψ hφ : Instrument Bool N 2` attains
   `finiteTotalVariation = sqrt(1 - ‖inner ℂ ψ φ‖ ^ 2)`.
3. The supremum `sSup` over all finite instruments equals `sqrt(1 - ‖inner ℂ ψ φ‖ ^ 2)`. -/
theorem pure_instrument_tv_supremum_eq_sqrt_one_sub_sq
    {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : ℕ) (I : Instrument Ω N m),
      finiteTotalVariation
        (instrumentProb I (pureState ψ))
        (instrumentProb I (pureState φ)) ≤
        Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)) ∧
    finiteTotalVariation
      (instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) (pureState ψ))
      (instrumentProb (helstromAttainingInstrument ψ φ hψ hφ) (pureState φ)) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) ∧
    sSup { d : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (m : ℕ)
      (I : Instrument Ω N m),
      d = finiteTotalVariation
        (instrumentProb I (pureState ψ))
        (instrumentProb I (pureState φ)) } =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hupper : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : ℕ) (I : Instrument Ω N m),
      finiteTotalVariation
        (instrumentProb I (pureState ψ))
        (instrumentProb I (pureState φ)) ≤
        Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
    intro Ω _ _ m I
    have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity (Equiv.refl (Fin N)) I ψ φ hψ hφ
    simpa only [finiteTotalVariation, pureState, relabelState, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.coe_refl, Function.comp_id] using h
  have hatt := helstromAttainingInstrument_tv ψ φ hψ hφ
  refine ⟨hupper, hatt, ?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨Bool, inferInstance, inferInstance, 2, helstromAttainingInstrument ψ φ hψ hφ, hatt.symm⟩, ?_⟩
  rintro d ⟨Ω, hF, hD, m, I, rfl⟩
  exact @hupper Ω hF hD m I

end OperationalSupremum

/-! ## Part 2: Both Official `G46` Regimes for Arbitrary Finite-Dimensional `(H, P)` via `queryRun` -/

section Regimes

/-- Canonical Euclidean vector on `Fin (Fintype.card Idx)` obtained by relabeling `ψ : EuclideanSpace ℂ Idx`. -/
def canonicalEuclidean {Idx : Type} [Fintype Idx]
    (ψ : EuclideanSpace ℂ Idx) : EuclideanSpace ℂ (Fin (Fintype.card Idx)) :=
  WithLp.toLp 2 (relabelState (Fintype.equivFin Idx) ψ.ofLp)

theorem canonicalPureState_eq_pureState {Idx : Type} [Fintype Idx]
    (ψ : EuclideanSpace ℂ Idx) :
    canonicalPureState ψ = pureState (canonicalEuclidean ψ) := rfl

theorem canonicalEuclidean_inner {Idx : Type} [Fintype Idx]
    (ψ φ : EuclideanSpace ℂ Idx) :
    inner ℂ (canonicalEuclidean ψ) (canonicalEuclidean φ) = inner ℂ ψ φ := by
  change (∑ i : Fin (Fintype.card Idx),
      relabelState (Fintype.equivFin Idx) φ.ofLp i *
        star (relabelState (Fintype.equivFin Idx) ψ.ofLp i)) =
    ∑ x : Idx, φ.ofLp x * star (ψ.ofLp x)
  exact Equiv.sum_comp (Fintype.equivFin Idx).symm
    (fun x => φ.ofLp x * star (ψ.ofLp x))

theorem canonicalEuclidean_norm {Idx : Type} [Fintype Idx]
    (ψ : EuclideanSpace ℂ Idx) :
    ‖canonicalEuclidean ψ‖ = ‖ψ‖ := by
  have h1 : inner ℂ (canonicalEuclidean ψ) (canonicalEuclidean ψ) =
      ((‖canonicalEuclidean ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have h2 : inner ℂ ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have hC : ((‖canonicalEuclidean ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h1, ← h2, canonicalEuclidean_inner]
  have hsq : ‖canonicalEuclidean ψ‖ ^ 2 = ‖ψ‖ ^ 2 := Complex.ofReal_injective hC
  nlinarith [norm_nonneg (canonicalEuclidean ψ), norm_nonneg ψ]

/-- Multi-step fresh-flag query matrix on `FlagIndex (Fin d × R) n` for general `(H, P, K)`. -/
def genQueryMatrix (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} (H P K : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) (n : ℕ) :
    Matrix (FlagIndex (Fin d × R) (n + 1)) (FlagIndex (Fin d × R) n) ℂ :=
  appendFlag (liftMatrix R (genBranch H P K η false) n)
    (liftMatrix R (genBranch H P K η true) n)

theorem genQueryMatrix_cross (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (n : ℕ) :
    (genQueryMatrix R H P K θ n)ᴴ * genQueryMatrix R H P K ϕ n =
      liftMatrix R ((1 - P) + ((Real.cos (ϕ - θ) : ℂ) • P)) n := by
  change
    (appendFlag (liftMatrix R (genBranch H P K θ false) n)
      (liftMatrix R (genBranch H P K θ true) n) :
        Matrix (FlagIndex (Fin d × R) n ⊕ FlagIndex (Fin d × R) n)
          (FlagIndex (Fin d × R) n) ℂ)ᴴ *
      appendFlag (liftMatrix R (genBranch H P K ϕ false) n)
        (liftMatrix R (genBranch H P K ϕ true) n) = _
  rw [appendFlag_cross, liftMatrix_cross, liftMatrix_cross,
    ← liftMatrix_add, ← liftMatrix_smul,
    genBranch_cross h hK θ ϕ false, genBranch_cross h hK θ ϕ true]
  simp only [Bool.false_eq_true, ↓reduceIte, genUnitary_average]

theorem genQueryMatrix_isometry (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (η : ℝ) (n : ℕ) :
    (genQueryMatrix R H P K η n)ᴴ * genQueryMatrix R H P K η n = 1 := by
  rw [genQueryMatrix_cross R h hK η η n, sub_self, Real.cos_zero,
    Complex.ofReal_one, one_smul, sub_add_cancel, liftMatrix_one]

/-- Step-`n` isometric fresh-label query map on `Space R d n` for general `(H, P, K)`. -/
def genStepQueryIso (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (η : ℝ) (n : ℕ) :
    Space R d n →ₗᵢ[ℂ] Space R d (n + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (genQueryMatrix R H P K η n) (genQueryMatrix_isometry R h hK η n)

/-- Two-band reflection `2 P - 1` associated with the support projection `P`. -/
def genBandSign {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ) • P - 1

theorem genBandSign_isometry {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) :
    (genBandSign P)ᴴ * genBandSign P = 1 := by
  have hPh := proj_isHermitian h
  have hPi := proj_idem h
  unfold genBandSign
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hPh]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hPi]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem gen_gram_two_band {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    (1 - P) + ((c : ℂ) • P) =
      (((1 + c) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (((1 - c) / 2 : ℝ) : ℂ) • genBandSign P := by
  unfold genBandSign
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem lift_genBandSign_isometry (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (n : ℕ) :
    (liftMatrix R (genBandSign P) n)ᴴ * liftMatrix R (genBandSign P) n = 1 := by
  rw [liftMatrix_cross, genBandSign_isometry h, liftMatrix_one]

/-- Lifted two-band reflection isometry on `Space R d n`. -/
def genBandIso (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (n : ℕ) :
    Space R d n →ₗᵢ[ℂ] Space R d n :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (liftMatrix R (genBandSign P) n) (lift_genBandSign_isometry R h n)

theorem genStepQueryIso_cross (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (n : ℕ) (x y : Space R d n) :
    inner ℂ (genStepQueryIso R h hK θ n x) (genStepQueryIso R h hK ϕ n y) =
      (((1 + Real.cos (ϕ - θ)) / 2 : ℝ) : ℂ) * inner ℂ x y -
        (((1 - Real.cos (ϕ - θ)) / 2 : ℝ) : ℂ) *
          inner ℂ x (genBandIso R h n y) := by
  change inner ℂ ((genQueryMatrix R H P K θ n).toEuclideanLin x)
    ((genQueryMatrix R H P K ϕ n).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, genQueryMatrix_cross R h hK θ ϕ n, gen_gram_two_band,
    liftMatrix_sub, liftMatrix_smul, liftMatrix_smul, liftMatrix_one]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right, matrix_one_toEuclideanLin]
  rfl

theorem genStepQueryIso_full_support_cross (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H 1) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (n : ℕ) (x y : Space R d n) :
    inner ℂ (genStepQueryIso R h hK θ n x) (genStepQueryIso R h hK ϕ n y) =
      (Real.cos (ϕ - θ) : ℂ) * inner ℂ x y := by
  change inner ℂ ((genQueryMatrix R H 1 K θ n).toEuclideanLin x)
    ((genQueryMatrix R H 1 K ϕ n).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, genQueryMatrix_cross R h hK θ ϕ n, sub_self, zero_add,
    liftMatrix_smul, liftMatrix_one]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, matrix_one_toEuclideanLin]

/-- **Regime 1 — Full-Support Generator (`P = 1` on `Fin d`)**:
Under `IsReflectionSquareGenerator H 1` and `K ∈ Matrix.unitaryGroup (Fin d) ℂ`:
1. The single-step Kraus cross-Gram is scalar: `(Real.cos (ϕ - θ) : ℂ) • 1`.
2. For every `T : ℕ`, causal control sequence `ctrl`, and unit initial state `ψ₀`, the executed
   `T`-step `queryRun` states have exact inner product `(Real.cos (ϕ - θ) : ℂ) ^ T`.
3. Every terminal finite `Instrument` has total variation distance at most
   `Real.sqrt (1 - Real.cos (ϕ - θ) ^ (2 * T))`.
4. Trivial identity control (`fun _ => LinearIsometry.id`) with an explicit binary `Instrument`
   attains `Real.sqrt (1 - Real.cos (ϕ - θ) ^ (2 * T))`. -/
theorem gen_full_support_overlap_and_tv
    (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H 1) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (T : ℕ)
    (ctrl : ∀ n, Space R d n →ₗᵢ[ℂ] Space R d n)
    (ψ₀ : Space R d 0) (hψ₀ : ‖ψ₀‖ = 1) :
    (∑ b : Bool, (genStepKraus H 1 K θ b)ᴴ * genStepKraus H 1 K ϕ b =
      (Real.cos (ϕ - θ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    inner ℂ
      (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
      (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T) =
      (Real.cos (ϕ - θ) : ℂ) ^ T ∧
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : ℕ)
      (I : Instrument Ω (Fintype.card (FlagIndex (Fin d × R) T)) m),
      finiteTotalVariation
        (instrumentProb I (canonicalPureState (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)))
        (instrumentProb I (canonicalPureState (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T))) ≤
        Real.sqrt (1 - Real.cos (ϕ - θ) ^ (2 * T))) ∧
    ∃ I : Instrument Bool (Fintype.card (FlagIndex (Fin d × R) T)) 2,
      finiteTotalVariation
        (instrumentProb I
          (canonicalPureState (queryRun (genStepQueryIso R h hK θ) (fun _ => LinearIsometry.id) ψ₀ T)))
        (instrumentProb I
          (canonicalPureState (queryRun (genStepQueryIso R h hK ϕ) (fun _ => LinearIsometry.id) ψ₀ T))) =
        Real.sqrt (1 - Real.cos (ϕ - θ) ^ (2 * T)) := by
  have hkraus : ∑ b : Bool, (genStepKraus H 1 K θ b)ᴴ * genStepKraus H 1 K ϕ b =
      (Real.cos (ϕ - θ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [genStepKraus_cross h hK θ ϕ, sub_self, zero_add]
  have hover (cseq : ∀ n, Space R d n →ₗᵢ[ℂ] Space R d n) :
      inner ℂ
        (queryRun (genStepQueryIso R h hK θ) cseq ψ₀ T)
        (queryRun (genStepQueryIso R h hK ϕ) cseq ψ₀ T) =
        (Real.cos (ϕ - θ) : ℂ) ^ T :=
    queryRun_inner_eq_scalar_pow (Real.cos (ϕ - θ))
      (genStepQueryIso R h hK θ) (genStepQueryIso R h hK ϕ)
      (genStepQueryIso_full_support_cross R h hK θ ϕ) cseq ψ₀ hψ₀ T
  have hpow_norm : ‖((Real.cos (ϕ - θ) : ℂ) ^ T)‖ ^ 2 = Real.cos (ϕ - θ) ^ (2 * T) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      (|Real.cos (ϕ - θ)| ^ T) ^ 2 = (|Real.cos (ϕ - θ)| ^ 2) ^ T := by ring
      _ = (Real.cos (ϕ - θ) ^ 2) ^ T := by rw [sq_abs]
      _ = Real.cos (ϕ - θ) ^ (2 * T) := by rw [← pow_mul]
  refine ⟨hkraus, hover ctrl, ?_, ?_⟩
  · intro Ω _ _ m I
    let ψ_θ := canonicalEuclidean (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
    let ψ_ϕ := canonicalEuclidean (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T)
    have h1 : ‖ψ_θ‖ = 1 := by
      rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
    have h2 : ‖ψ_ϕ‖ = 1 := by
      rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
    have hbound := (pure_instrument_tv_supremum_eq_sqrt_one_sub_sq ψ_θ ψ_ϕ h1 h2).1 Ω m I
    rw [canonicalEuclidean_inner, hover ctrl, hpow_norm] at hbound
    exact hbound
  · let ψ_θ := canonicalEuclidean
      (queryRun (genStepQueryIso R h hK θ) (fun _ => LinearIsometry.id) ψ₀ T)
    let ψ_ϕ := canonicalEuclidean
      (queryRun (genStepQueryIso R h hK ϕ) (fun _ => LinearIsometry.id) ψ₀ T)
    have h1 : ‖ψ_θ‖ = 1 := by
      rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
    have h2 : ‖ψ_ϕ‖ = 1 := by
      rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
    refine ⟨helstromAttainingInstrument ψ_θ ψ_ϕ h1 h2, ?_⟩
    have hatt := (pure_instrument_tv_supremum_eq_sqrt_one_sub_sq ψ_θ ψ_ϕ h1 h2).2.1
    rw [canonicalEuclidean_inner, hover (fun _ => LinearIsometry.id), hpow_norm] at hatt
    exact hatt

/-- **Regime 2 (Upper Bound) — Nontrivial Kernel (`ran(P) ≠ 0`, `ker(P) ≠ 0` on `Fin d`)**:
For any `IsReflectionSquareGenerator H P` and `K ∈ Matrix.unitaryGroup (Fin d) ℂ` with
`0 ≤ Real.cos (ϕ - θ)`:
1. Every vector `x` satisfies the projection norm bounds `0 ≤ ‖P x‖^2 ≤ ‖x‖^2` and the
   same-input overlap sandwich `cos(ϕ - θ) ‖x‖^2 ≤ Re ⟨W_θ x, W_ϕ x⟩ ≤ ‖x‖^2`.
2. For every `T : ℕ`, causal control `ctrl`, and unit initial state `ψ₀`, the `T`-step `queryRun`
   states satisfy `overlapFloor (Real.cos (ϕ - θ)) T ≤ ‖inner ℂ ...‖`.
3. Every terminal finite `Instrument` has total variation distance at most
   `optimalCurve (Real.cos (ϕ - θ)) T`. -/
theorem gen_nontrivial_kernel_tv_upper
    (R : Type) [Fintype R] [DecidableEq R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ))
    (T : ℕ) (ctrl : ∀ n, Space R d n →ₗᵢ[ℂ] Space R d n)
    (ψ₀ : Space R d 0) (hψ₀ : ‖ψ₀‖ = 1) :
    (∀ x : EuclideanSpace ℂ (Fin d),
      0 ≤ ‖P.toEuclideanLin x‖ ^ 2 ∧
      ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 ∧
      Real.cos (ϕ - θ) * ‖x‖ ^ 2 ≤
        (inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x)).re ∧
      (inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x)).re ≤ ‖x‖ ^ 2) ∧
    overlapFloor (Real.cos (ϕ - θ)) T ≤
      ‖inner ℂ
        (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
        (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T)‖ ∧
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : ℕ)
      (I : Instrument Ω (Fintype.card (FlagIndex (Fin d × R) T)) m),
      finiteTotalVariation
        (instrumentProb I (canonicalPureState (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)))
        (instrumentProb I (canonicalPureState (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T))) ≤
        optimalCurve (Real.cos (ϕ - θ)) T) := by
  have hc1 : Real.cos (ϕ - θ) ≤ 1 := Real.cos_le_one _
  have hsingle (x : EuclideanSpace ℂ (Fin d)) :
      0 ≤ ‖P.toEuclideanLin x‖ ^ 2 ∧
      ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 ∧
      Real.cos (ϕ - θ) * ‖x‖ ^ 2 ≤
        (inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x)).re ∧
      (inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x)).re ≤ ‖x‖ ^ 2 := by
    have hb := proj_norm_sq_bounds h x
    have hpyth := proj_compl_norm_sq_add h x
    have hsame := (genQueryIso_same_input h hK θ ϕ x).1
    have hre : (inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ x)).re =
        (1 - Real.cos (ϕ - θ)) * ‖(1 - P).toEuclideanLin x‖ ^ 2 +
          Real.cos (ϕ - θ) * ‖x‖ ^ 2 := by
      rw [hsame, Complex.ofReal_re]
    have h1P_nonneg : 0 ≤ ‖(1 - P).toEuclideanLin x‖ ^ 2 := sq_nonneg _
    have h1P_le : ‖(1 - P).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [hb.1]
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · rw [hre]
      nlinarith
    · rw [hre]
      nlinarith
  have hover : overlapFloor (Real.cos (ϕ - θ)) T ≤
      ‖inner ℂ
        (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
        (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T)‖ :=
    queryRun_overlap_lower (Real.cos (ϕ - θ)) hc0 hc1
      (genStepQueryIso R h hK θ) (genStepQueryIso R h hK ϕ) (genBandIso R h)
      (genStepQueryIso_cross R h hK θ ϕ) ctrl ψ₀ hψ₀ T
  refine ⟨hsingle, hover, ?_⟩
  intro Ω _ _ m I
  let ψ_θ := canonicalEuclidean (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
  let ψ_ϕ := canonicalEuclidean (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T)
  have h1 : ‖ψ_θ‖ = 1 := by
    rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
  have h2 : ‖ψ_ϕ‖ = 1 := by
    rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
  have hbound := (pure_instrument_tv_supremum_eq_sqrt_one_sub_sq ψ_θ ψ_ϕ h1 h2).1 Ω m I
  rw [canonicalEuclidean_inner] at hbound
  have hfl_nonneg : 0 ≤ overlapFloor (Real.cos (ϕ - θ)) T :=
    overlapFloor_nonneg (Real.cos (ϕ - θ)) T
  have hsq : (overlapFloor (Real.cos (ϕ - θ)) T) ^ 2 ≤
      ‖inner ℂ
        (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
        (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T)‖ ^ 2 := by
    nlinarith
  exact le_trans hbound (Real.sqrt_le_sqrt (by linarith))

/-! ### Active-Dark Plane, Reference/Flag Sector Embedding, and Regime 2 Attainment -/

/-- Active-dark plane vector `p • eA + q • eD` in `EuclideanSpace ℂ (Fin d)`. -/
def genPlane {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d)) (p q : ℝ) :
    EuclideanSpace ℂ (Fin d) :=
  (p : ℂ) • eA + (q : ℂ) • eD

/-- Active-dark mixing-angle state `cos(α) • eA + sin(α) • eD` in `EuclideanSpace ℂ (Fin d)`. -/
def genMixState {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d)) (α : ℝ) :
    EuclideanSpace ℂ (Fin d) :=
  (Real.cos α : ℂ) • eA + (Real.sin α : ℂ) • eD

/-- Embedding of any `Fin 3 → ℂ` vector into the `(eA, eD)` subspace of `EuclideanSpace ℂ (Fin d)`
using coordinates `0` (active) and `2` (dark). -/
def map3ToGen {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d)) (v : Fin 3 → ℂ) :
    EuclideanSpace ℂ (Fin d) :=
  (v 0) • eA + (v 2) • eD

theorem active_dark_orthogonal {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_proj : P.toEuclideanLin eA = eA) (heD_proj : P.toEuclideanLin eD = 0) :
    inner ℂ eA eD = 0 ∧ inner ℂ eD eA = 0 := by
  have h1 : inner ℂ eA eD = 0 := by
    have hm := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner P (1 : Matrix (Fin d) (Fin d) ℂ) eA eD
    rw [heA_proj, matrix_one_toEuclideanLin, Matrix.mul_one,
      proj_isHermitian h, heD_proj, inner_zero_right] at hm
    exact hm
  refine ⟨h1, ?_⟩
  have hm := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner P (1 : Matrix (Fin d) (Fin d) ℂ) eD eA
  rw [heD_proj, inner_zero_left, Matrix.mul_one, proj_isHermitian h, heA_proj] at hm
  exact hm.symm

theorem map3ToGen_proj {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_proj : P.toEuclideanLin eA = eA) (heD_proj : P.toEuclideanLin eD = 0)
    (v : Fin 3 → ℂ) :
    P.toEuclideanLin (map3ToGen eA eD v) = (v 0) • eA ∧
      (1 - P).toEuclideanLin (map3ToGen eA eD v) = (v 2) • eD := by
  constructor
  · unfold map3ToGen
    rw [map_add, map_smul, map_smul, heA_proj, heD_proj, smul_zero, add_zero]
  · unfold map3ToGen
    simp only [map_sub, LinearMap.sub_apply, matrix_one_toEuclideanLin,
      map_add, map_smul, heA_proj, heD_proj, sub_self, sub_zero, smul_zero, zero_add]

theorem map3ToGen_inner {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (v w : Fin 3 → ℂ) (hv1 : v 1 = 0) :
    inner ℂ (map3ToGen eA eD v) (map3ToGen eA eD w) = star v ⬝ᵥ w := by
  have horth := active_dark_orthogonal h heA_proj heD_proj
  have hAA : inner ℂ eA eA = 1 := by simp [inner_self_eq_norm_sq_to_K, heA_norm]
  have hDD : inner ℂ eD eD = 1 := by simp [inner_self_eq_norm_sq_to_K, heD_norm]
  unfold map3ToGen
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hAA, hDD, horth.1, horth.2, mul_zero, mul_one, add_zero, zero_add]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, hv1, Complex.star_def,
    map_zero, zero_mul, add_zero]
  ring

private theorem identity_unitary3 : (1 : M3) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup (Fin 3) ℂ).one_mem

theorem map3ToGen_query_inner {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (v w : Fin 3 → ℂ) (hv1 : v 1 = 0) (hw1 : w 1 = 0) :
    inner ℂ (genQueryIso H P K θ (map3ToGen eA eD v))
        (genQueryIso H P K ϕ (map3ToGen eA eD w)) =
      star (rawBranch3 1 θ false *ᵥ v) ⬝ᵥ (rawBranch3 1 ϕ false *ᵥ w) := by
  have horth := active_dark_orthogonal h heA_proj heD_proj
  have hAA : inner ℂ eA eA = 1 := by simp [inner_self_eq_norm_sq_to_K, heA_norm]
  have hDD : inner ℂ eD eD = 1 := by simp [inner_self_eq_norm_sq_to_K, heD_norm]
  have hproj := map3ToGen_proj heA_proj heD_proj w
  rw [(genQueryIso_cross h hK θ ϕ (map3ToGen eA eD v) (map3ToGen eA eD w)).1,
    hproj.1, hproj.2]
  unfold map3ToGen
  simp only [inner_add_left, inner_smul_left, inner_smul_right,
    hAA, hDD, horth.1, horth.2, mul_zero, mul_one, add_zero, zero_add]
  rw [raw_branch_inner 1 identity_unitary3]
  simp [signBranch3, rotation3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, hv1, hw1]
  ring

theorem genMixState_norm_and_overlap {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ α : ℝ) :
    ‖genMixState eA eD α‖ = 1 ∧
      inner ℂ (genQueryIso H P K θ (genMixState eA eD α))
        (genQueryIso H P K ϕ (genMixState eA eD α)) =
        ((Real.cos α ^ 2 * Real.cos (ϕ - θ) + Real.sin α ^ 2 : ℝ) : ℂ) := by
  have hmix : genMixState eA eD α = map3ToGen eA eD (plane (Real.cos α) (Real.sin α)) := by
    simp [genMixState, map3ToGen, plane]
  have hmid : (plane (Real.cos α) (Real.sin α)) 1 = 0 := rfl
  constructor
  · have hself : inner ℂ (genMixState eA eD α) (genMixState eA eD α) = 1 := by
      rw [hmix, map3ToGen_inner h heA_norm heA_proj heD_norm heD_proj _ _ hmid,
        plane_self, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    have hlhs : inner ℂ (genMixState eA eD α) (genMixState eA eD α) =
        ((‖genMixState eA eD α‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hlhs] at hself
    have hsq : ‖genMixState eA eD α‖ ^ 2 = 1 :=
      Complex.ofReal_injective (hself.trans Complex.ofReal_one.symm)
    nlinarith [norm_nonneg (genMixState eA eD α)]
  · rw [hmix, map3ToGen_query_inner h hK heA_norm heA_proj heD_norm heD_proj θ ϕ _ _ hmid hmid,
      plane_raw_inner 1 identity_unitary3]
    push_cast
    ring

private theorem canonicalLeft_mid (c r : ℝ) : canonicalLeft c r 1 = 0 := by
  by_cases h : bandB c ≤ bandA c * r <;>
    simp [canonicalLeft, h, directLeft, rotatedLeft, plane]

private theorem canonicalRight_mid (c r : ℝ) : canonicalRight c r 1 = 0 := by
  by_cases h : bandB c ≤ bandA c * r <;>
    simp [canonicalRight, h, directRight, rotatedRight, plane]

private theorem leftAt_mid (θ ϕ : ℝ) (n : ℕ) : leftAt θ ϕ n 1 = 0 :=
  canonicalLeft_mid _ _

private theorem rightAt_mid (θ ϕ : ℝ) (n : ℕ) : rightAt θ ϕ n 1 = 0 :=
  canonicalRight_mid _ _

/-- Embedding of a data vector `v : Fin d → ℂ` into the `default` reference and all-left flag sector
of `FlagIndex (Fin d × R) n`. -/
def embedSpaceVec (R : Type) [DecidableEq R] [Inhabited R]
    {d : ℕ} (v : Fin d → ℂ) : (n : ℕ) → FlagIndex (Fin d × R) n → ℂ
  | 0, p => if p.2 = default then v p.1 else 0
  | n + 1, idx => Sum.elim (embedSpaceVec R v n) 0 idx

/-- Isometric embedding of `x : EuclideanSpace ℂ (Fin d)` into `Space R d n`. -/
def embedSpace (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (n : ℕ) : Space R d n :=
  WithLp.toLp 2 (embedSpaceVec R x.ofLp n)

theorem liftMatrix_embedSpaceVec (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) (n : ℕ) :
    liftMatrix R A n *ᵥ embedSpaceVec R v n = embedSpaceVec R (A *ᵥ v) n := by
  induction n with
  | zero =>
      ext ⟨i, r⟩
      change (∑ p : Fin d × R,
          (A ⊗ₖ (1 : Matrix R R ℂ)) (i, r) p *
            (if p.2 = default then v p.1 else 0)) =
        if r = default then (A *ᵥ v) i else 0
      rw [Fintype.sum_prod_type]
      have hrow (j : Fin d) :
          (∑ s : R, (A ⊗ₖ (1 : Matrix R R ℂ)) (i, r) (j, s) *
              (if s = default then v j else 0)) =
            if r = default then A i j * v j else 0 := by
        rw [Finset.sum_eq_single default]
        · by_cases hr : r = default <;>
            simp [hr, Matrix.kroneckerMap_apply]
        · intro s _ hs
          simp [hs]
        · intro h
          exact absurd (Finset.mem_univ default) h
      simp_rw [hrow]
      by_cases hr : r = default
      · simp [hr, Matrix.mulVec, dotProduct]
      · simp [hr]
  | succ n ih =>
      change Matrix.fromBlocks (liftMatrix R A n) 0 0 (liftMatrix R A n) *ᵥ
          Sum.elim (embedSpaceVec R v n) 0 =
        Sum.elim (embedSpaceVec R (A *ᵥ v) n) 0
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, ih]

theorem embedSpaceVec_dotProduct (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (u v : Fin d → ℂ) (n : ℕ) :
    star (embedSpaceVec R u n) ⬝ᵥ embedSpaceVec R v n = star u ⬝ᵥ v := by
  induction n with
  | zero =>
      change (∑ p : Fin d × R,
          star (if p.2 = default then u p.1 else 0) *
            (if p.2 = default then v p.1 else 0)) =
        ∑ i : Fin d, star (u i) * v i
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single default]
      · simp
      · intro r _ hr
        simp [hr]
      · intro h
        exact absurd (Finset.mem_univ default) h
  | succ n ih =>
      change (∑ idx : FlagIndex (Fin d × R) n ⊕ FlagIndex (Fin d × R) n,
          star (Sum.elim (embedSpaceVec R u n) 0 idx) *
            Sum.elim (embedSpaceVec R v n) 0 idx) =
        star u ⬝ᵥ v
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      exact ih

theorem embedSpace_inner (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) (n : ℕ) :
    inner ℂ (embedSpace R x n) (embedSpace R y n) = inner ℂ x y := by
  rw [← euclidean_dotProduct_eq_inner, ← euclidean_dotProduct_eq_inner]
  exact embedSpaceVec_dotProduct R x.ofLp y.ofLp n

theorem genStepQueryIso_embedSpace_inner (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (θ ϕ : ℝ) (n : ℕ) (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ
      (genStepQueryIso R h hK θ n (embedSpace R x n))
      (genStepQueryIso R h hK ϕ n (embedSpace R y n)) =
      inner ℂ (genQueryIso H P K θ x) (genQueryIso H P K ϕ y) := by
  change inner ℂ ((genQueryMatrix R H P K θ n).toEuclideanLin (embedSpace R x n))
      ((genQueryMatrix R H P K ϕ n).toEuclideanLin (embedSpace R y n)) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, genQueryMatrix_cross R h hK θ ϕ n]
  have hlift :
      (liftMatrix R ((1 - P) + ((Real.cos (ϕ - θ) : ℂ) • P)) n).toEuclideanLin
          (embedSpace R y n) =
        embedSpace R (((1 - P) + ((Real.cos (ϕ - θ) : ℂ) • P)).toEuclideanLin y) n := by
    apply WithLp.ofLp_injective
    exact liftMatrix_embedSpaceVec R _ y.ofLp n
  rw [hlift, embedSpace_inner, (genQueryIso_cross h hK θ ϕ x y).1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right]

/-- Embedded canonical left hypothesis vector at step `n` in `Space R d n`. -/
def genLeftSpace (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d)) (θ ϕ : ℝ) (n : ℕ) : Space R d n :=
  embedSpace R (map3ToGen eA eD (leftAt θ ϕ n)) n

/-- Embedded canonical right hypothesis vector at step `n` in `Space R d n`. -/
def genRightSpace (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d)) (θ ϕ : ℝ) (n : ℕ) : Space R d n :=
  embedSpace R (map3ToGen eA eD (rightAt θ ϕ n)) n

theorem genSpace_pair_gram (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (n : ℕ) :
    let c := Real.cos (ϕ - θ)
    star (genLeftSpace R eA eD θ ϕ n).ofLp ⬝ᵥ (genLeftSpace R eA eD θ ϕ n).ofLp = 1 ∧
      star (genRightSpace R eA eD θ ϕ n).ofLp ⬝ᵥ (genRightSpace R eA eD θ ϕ n).ofLp = 1 ∧
      star (genLeftSpace R eA eD θ ϕ n).ofLp ⬝ᵥ (genRightSpace R eA eD θ ϕ n).ofLp =
        (overlapFloor c n : ℂ) := by
  let c := Real.cos (ϕ - θ)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have ht := canonical_pair_gram c (overlapFloor c n) hc0
    (overlapFloor_nonneg c n) (overlapFloor_le_one c hc0 hc1 n)
  simp only [euclidean_dotProduct_eq_inner, genLeftSpace, genRightSpace, embedSpace_inner,
    map3ToGen_inner h heA_norm heA_proj heD_norm heD_proj _ _ (leftAt_mid θ ϕ n),
    map3ToGen_inner h heA_norm heA_proj heD_norm heD_proj _ _ (rightAt_mid θ ϕ n)]
  exact ht

theorem genSpace_post_query_gram (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (n : ℕ) :
    let c := Real.cos (ϕ - θ)
    let x := genStepQueryIso R h hK θ n (genLeftSpace R eA eD θ ϕ n)
    let y := genStepQueryIso R h hK ϕ n (genRightSpace R eA eD θ ϕ n)
    star x.ofLp ⬝ᵥ x.ofLp = 1 ∧
      star y.ofLp ⬝ᵥ y.ofLp = 1 ∧
      star x.ofLp ⬝ᵥ y.ofLp = (overlapFloor c (n + 1) : ℂ) := by
  let c := Real.cos (ϕ - θ)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hgram := genSpace_pair_gram R h heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n
  have hd := canonical_actual_pair_data 1 identity_unitary3 θ ϕ (overlapFloor c n)
    (overlapFloor_nonneg c n) (overlapFloor_le_one c hc0 hc1 n) hc0
  have hs := hd.2.2.2 false
  have hsxy := hs.2.2
  rw [clippedStep_overlapFloor c hc0 hc1 n] at hsxy
  refine ⟨?_, ?_, ?_⟩
  · rw [euclidean_dotProduct_eq_inner, LinearIsometry.inner_map_map,
      ← euclidean_dotProduct_eq_inner]
    exact hgram.1
  · rw [euclidean_dotProduct_eq_inner, LinearIsometry.inner_map_map,
      ← euclidean_dotProduct_eq_inner]
    exact hgram.2.1
  · rw [euclidean_dotProduct_eq_inner, genLeftSpace, genRightSpace,
      genStepQueryIso_embedSpace_inner R h hK θ ϕ n,
      map3ToGen_query_inner h hK heA_norm heA_proj heD_norm heD_proj θ ϕ _ _
        (leftAt_mid θ ϕ n) (rightAt_mid θ ϕ n)]
    exact hsxy

theorem gen_step_transport_exists (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (n : ℕ) :
    ∃ U : Matrix (FlagIndex (Fin d × R) (n + 1)) (FlagIndex (Fin d × R) (n + 1)) ℂ,
      U ∈ Matrix.unitaryGroup (FlagIndex (Fin d × R) (n + 1)) ℂ ∧
      U *ᵥ (genStepQueryIso R h hK θ n (genLeftSpace R eA eD θ ϕ n)).ofLp =
        (genLeftSpace R eA eD θ ϕ (n + 1)).ofLp ∧
      U *ᵥ (genStepQueryIso R h hK ϕ n (genRightSpace R eA eD θ ϕ n)).ofLp =
        (genRightSpace R eA eD θ ϕ (n + 1)).ofLp := by
  let c := Real.cos (ϕ - θ)
  let x := (genStepQueryIso R h hK θ n (genLeftSpace R eA eD θ ϕ n)).ofLp
  let y := (genStepQueryIso R h hK ϕ n (genRightSpace R eA eD θ ϕ n)).ofLp
  let u := (genLeftSpace R eA eD θ ϕ (n + 1)).ofLp
  let v := (genRightSpace R eA eD θ ϕ (n + 1)).ofLp
  have hxy := genSpace_post_query_gram R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n
  have huv := genSpace_pair_gram R h heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 (n + 1)
  have hg :
      (pairCols x y)ᴴ * pairCols x y = (pairCols u v)ᴴ * pairCols u v := by
    rw [pairCols_gram x y (overlapFloor c (n + 1)) hxy.1 hxy.2.1 hxy.2.2,
      pairCols_gram u v (overlapFloor c (n + 1)) huv.1 huv.2.1 huv.2.2]
  obtain ⟨U, hU, hUV⟩ := gram_equal_actual_unitary_transport
    (FlagIndex (Fin d × R) (n + 1)) Bool (pairCols x y) (pairCols u v) hg
  refine ⟨U, hU, ?_, ?_⟩
  · exact congrArg (fun M : Matrix (FlagIndex (Fin d × R) (n + 1)) Bool ℂ => fun i => M i false) hUV
  · exact congrArg (fun M : Matrix (FlagIndex (Fin d × R) (n + 1)) Bool ℂ => fun i => M i true) hUV

/-- Step-`(n + 1)` unitary feedback matrix on `FlagIndex (Fin d × R) (n + 1)`. -/
def genStepControlMatrix (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (n : ℕ) :
    Matrix (FlagIndex (Fin d × R) (n + 1)) (FlagIndex (Fin d × R) (n + 1)) ℂ :=
  Classical.choose
    (gen_step_transport_exists R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n)

theorem genStepControlMatrix_spec (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (n : ℕ) :
    let U := genStepControlMatrix R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n
    U ∈ Matrix.unitaryGroup (FlagIndex (Fin d × R) (n + 1)) ℂ ∧
      U *ᵥ (genStepQueryIso R h hK θ n (genLeftSpace R eA eD θ ϕ n)).ofLp =
        (genLeftSpace R eA eD θ ϕ (n + 1)).ofLp ∧
      U *ᵥ (genStepQueryIso R h hK ϕ n (genRightSpace R eA eD θ ϕ n)).ofLp =
        (genRightSpace R eA eD θ ϕ (n + 1)).ofLp :=
  Classical.choose_spec
    (gen_step_transport_exists R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n)

/-- Step-`(n + 1)` linear isometry control on `Space R d (n + 1)`. -/
def genStepControlIso (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eA eD : EuclideanSpace ℂ (Fin d)}
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (n : ℕ) :
    Space R d (n + 1) →ₗᵢ[ℂ] Space R d (n + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry
    (genStepControlMatrix R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n)
    (by
      simpa only [Matrix.star_eq_conjTranspose] using
        (genStepControlMatrix_spec R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n).1.1)

/-- Causal control sequence on `Space R d step` attaining `overlapFloor (Real.cos (ϕ - θ)) T`
for general `(H, P, K)` with active/dark unit vectors `(eA, eD)`. -/
def genAttainingControl (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (eA eD : EuclideanSpace ℂ (Fin d))
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) :
    (step : ℕ) → Space R d step →ₗᵢ[ℂ] Space R d step
  | 0 => LinearIsometry.id
  | step + 1 => genStepControlIso R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 step

theorem genLeftSpace_zero (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d))
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) :
    genLeftSpace R eA eD θ ϕ 0 = embedSpace R eA 0 := by
  unfold genLeftSpace
  rw [leftAt_zero θ ϕ hc0]
  congr 1
  simp [map3ToGen, anchor]

theorem genRightSpace_zero (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} (eA eD : EuclideanSpace ℂ (Fin d))
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) :
    genRightSpace R eA eD θ ϕ 0 = embedSpace R eA 0 := by
  unfold genRightSpace
  rw [rightAt_zero θ ϕ hc0]
  congr 1
  simp [map3ToGen, anchor]

theorem genAttainingControl_queryRun (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (eA eD : EuclideanSpace ℂ (Fin d))
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (T : ℕ) :
    let ctrl := genAttainingControl R h hK eA eD heA_norm heA_proj heD_norm heD_proj θ ϕ hc0
    let ψ₀ := embedSpace R eA 0
    ctrl T (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T) =
        genLeftSpace R eA eD θ ϕ T ∧
      ctrl T (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T) =
        genRightSpace R eA eD θ ϕ T := by
  let ctrl := genAttainingControl R h hK eA eD heA_norm heA_proj heD_norm heD_proj θ ϕ hc0
  let ψ₀ := embedSpace R eA 0
  induction T with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact (genLeftSpace_zero R eA eD θ ϕ hc0).symm
      · exact (genRightSpace_zero R eA eD θ ϕ hc0).symm
  | succ n ih =>
      have hspec := genStepControlMatrix_spec R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n
      constructor
      · change genStepControlIso R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n
          (genStepQueryIso R h hK θ n
            (ctrl n (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ n))) = _
        rw [ih.1]
        apply WithLp.ofLp_injective
        exact hspec.2.1
      · change genStepControlIso R h hK heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 n
          (genStepQueryIso R h hK ϕ n
            (ctrl n (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ n))) = _
        rw [ih.2]
        apply WithLp.ofLp_injective
        exact hspec.2.2

/-- **Regime 2 (Attainment) — Nontrivial Kernel (`ran(P) ≠ 0`, `ker(P) ≠ 0` on `Fin d`)**:
Given a unit active vector `eA` (`P eA = eA`, `‖eA‖ = 1`) and a unit dark vector `eD`
(`P eD = 0`, `‖eD‖ = 1`):
1. For every mixing angle `α : ℝ`, `genMixState eA eD α = cos(α) • eA + sin(α) • eD` is a unit
   vector with exact single-step overlap `cos²(α) cos(ϕ - θ) + sin²(α)`.
2. For `0 ≤ Real.cos (ϕ - θ)` and every `T : ℕ`, the explicit causal control sequence
   `genAttainingControl` and unit initial state `ψ₀ = embedSpace R eA 0` produce `T`-step
   `queryRun` states with exact inner product `overlapFloor (Real.cos (ϕ - θ)) T`, and an explicit
   binary `Instrument Bool (Fintype.card (FlagIndex (Fin d × R) T)) 2` attains
   `finiteTotalVariation = optimalCurve (Real.cos (ϕ - θ)) T`. -/
theorem gen_nontrivial_kernel_attainment
    (R : Type) [Fintype R] [DecidableEq R] [Inhabited R]
    {d : ℕ} {H P K : Matrix (Fin d) (Fin d) ℂ}
    (h : IsReflectionSquareGenerator H P) (hK : K ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (eA eD : EuclideanSpace ℂ (Fin d))
    (heA_norm : ‖eA‖ = 1) (heA_proj : P.toEuclideanLin eA = eA)
    (heD_norm : ‖eD‖ = 1) (heD_proj : P.toEuclideanLin eD = 0)
    (θ ϕ : ℝ) (hc0 : 0 ≤ Real.cos (ϕ - θ)) (T : ℕ) :
    (∀ α : ℝ,
      ‖genMixState eA eD α‖ = 1 ∧
      inner ℂ (genQueryIso H P K θ (genMixState eA eD α))
        (genQueryIso H P K ϕ (genMixState eA eD α)) =
        ((Real.cos α ^ 2 * Real.cos (ϕ - θ) + Real.sin α ^ 2 : ℝ) : ℂ)) ∧
    ∃ (ctrl : ∀ n, Space R d n →ₗᵢ[ℂ] Space R d n)
      (ψ₀ : Space R d 0)
      (I : Instrument Bool (Fintype.card (FlagIndex (Fin d × R) T)) 2),
      ‖ψ₀‖ = 1 ∧
      inner ℂ
        (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
        (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T) =
        (overlapFloor (Real.cos (ϕ - θ)) T : ℂ) ∧
      finiteTotalVariation
        (instrumentProb I (canonicalPureState (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)))
        (instrumentProb I (canonicalPureState (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T))) =
        optimalCurve (Real.cos (ϕ - θ)) T := by
  refine ⟨genMixState_norm_and_overlap h hK heA_norm heA_proj heD_norm heD_proj θ ϕ, ?_⟩
  let ctrl := genAttainingControl R h hK eA eD heA_norm heA_proj heD_norm heD_proj θ ϕ hc0
  let ψ₀ : Space R d 0 := embedSpace R eA 0
  have hψ₀ : ‖ψ₀‖ = 1 := by
    have hself : inner ℂ ψ₀ ψ₀ = 1 := by
      change inner ℂ (embedSpace R eA 0) (embedSpace R eA 0) = 1
      rw [embedSpace_inner]
      simp [inner_self_eq_norm_sq_to_K, heA_norm]
    have hlhs : inner ℂ ψ₀ ψ₀ = ((‖ψ₀‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hlhs] at hself
    have hsq : ‖ψ₀‖ ^ 2 = 1 :=
      Complex.ofReal_injective (hself.trans Complex.ofReal_one.symm)
    nlinarith [norm_nonneg ψ₀]
  have hrun := genAttainingControl_queryRun R h hK eA eD heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 T
  have hgram := genSpace_pair_gram R h heA_norm heA_proj heD_norm heD_proj θ ϕ hc0 T
  have hover :
      inner ℂ
        (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
        (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T) =
        (overlapFloor (Real.cos (ϕ - θ)) T : ℂ) := by
    rw [← (ctrl T).inner_map_map, hrun.1, hrun.2, ← euclidean_dotProduct_eq_inner]
    exact hgram.2.2
  let ψ_θ := canonicalEuclidean (queryRun (genStepQueryIso R h hK θ) ctrl ψ₀ T)
  let ψ_ϕ := canonicalEuclidean (queryRun (genStepQueryIso R h hK ϕ) ctrl ψ₀ T)
  have h1 : ‖ψ_θ‖ = 1 := by
    rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
  have h2 : ‖ψ_ϕ‖ = 1 := by
    rw [canonicalEuclidean_norm, queryRun_norm, hψ₀]
  refine ⟨ctrl, ψ₀, helstromAttainingInstrument ψ_θ ψ_ϕ h1 h2, hψ₀, hover, ?_⟩
  have hatt := (pure_instrument_tv_supremum_eq_sqrt_one_sub_sq ψ_θ ψ_ϕ h1 h2).2.1
  rw [canonicalEuclidean_inner, hover, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hatt
  exact hatt

end Regimes

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceGeneralGenerator
