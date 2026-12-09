import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointRateConsumers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Independent complete G15 specification and concrete Pauli / numerical consumers

Verifies:
- independent full-type copy `G15_JointRate` of `JointKernelQuadratureInnerSpecification`;
- exact Pauli `X, Z` elementary and two-step cycle commutators at `a = 3, ω = 5`;
- explicit rational MPF profile evaluations and two-sided bounds at `m = 1, 2`;
- non-contractivity Gram identities `(17 / 9) • 1` on `PauliX, PauliZ` and `(25 / 9) • 1` on `1, -1`;
- Apel–Berntson boundary density identity, truncated moment envelopes, continuous moment floors,
  and positive-certificate graph barriers.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
noncomputable section
namespace Qatlib.Tests.LCHSJointRateComparison
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

/-- Independently held complete canonical G15 specification. -/
def G15_JointRate : Prop :=
  (∀ (m : ℕ), 1 ≤ m → ∀ (a ω z ρ θ : ℝ),
    0 ≤ a → 0 < ω → 0 ≤ z → 0 ≤ ρ → 0 ≤ θ → θ < 1 →
    ρ ^ 2 * pauliProfileBase a ω z ≤ θ ^ 2 →
    mpfLeadingPolynomial m a ω z ≤ mpfRationalProfile m a ω ρ z ∧
    mpfRationalProfile m a ω ρ z ≤
      mpfProfileConstant m θ * mpfLeadingPolynomial m a ω z) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (V₁ V₂ : Matrix I I ℂ),
    V₁ ∈ Matrix.unitaryGroup I ℂ → V₂ ∈ Matrix.unitaryGroup I ℂ →
    let C := rawFourthOrderMPFMatrix V₁ V₂
    Cᴴ * C = (1 : Matrix I I ℂ) +
      ((4 / 9 : ℝ) : ℂ) • ((V₁ - V₂)ᴴ * (V₁ - V₂))) ∧
  (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
      (v : J → ℂ) (C D U : J → Matrix I I ℂ) (Φ : J → ℝ)
      (T Cm Rm : ℝ) (r p : ℕ),
    0 < r →
    (∀ i, ‖D i‖ ≤ 1) →
    (∀ i, ‖U i‖ ≤ 1) →
    (∀ i, ‖D i - U i‖ ≤ 6 * ‖C i - U i‖) →
    (∀ i, ‖C i - U i‖ ≤ Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm) →
    let αQ := ∑ i, ‖v i‖
    let Λ := ∑ i, ‖v i‖ * Φ i
    ‖∑ i, v i • (D i) ^ r - ∑ i, v i • (U i) ^ r‖ ≤
      6 * Cm * T ^ (p + 1) * Λ / (r : ℝ) ^ p + 6 * (r : ℝ) * αQ * Rm) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : QState I) (τ e : ℝ),
    ‖toEuclidean_fromVec ψ‖ ≤ 1 →
    τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖ →
    ‖W - K‖ ≤ e →
    τ - e ≤ ‖toEuclidean_fromVec (W *ᵥ ψ)‖) ∧
  (∀ (αR mR R x : ℝ) (q : ℕ), 2 ≤ q → 0 < αR → 0 < mR → 1 ≤ R →
    apelBerntsonBoundaryDensity αR mR x * (1 + x ^ 2) = αR / (Real.pi * mR) ∧
    0 < apelBerntsonMomentLowerEnvelope αR mR R q ∧
    apelBerntsonMomentLowerEnvelope αR mR R q ≤ apelBerntsonMomentUpperEnvelope αR mR R q) ∧
  (∀ (α : ℝ) (μ : ℕ → ℝ) (q : ℕ),
    1 ≤ q → 0 < α → 1 / 2 ≤ μ 1 → (μ 1) ^ q ≤ α ^ (q - 1) * μ q →
    α / (2 * α) ^ q ≤ μ q) ∧
  (∀ (J : Type) [Fintype J] (v : J → ℂ) (k : J → ℝ) (E : ℝ),
    0 < E → (∑ j, ‖v j‖) * E ≤ discreteCosineDefect v k (4 * E) →
    (∑ j, ‖v j‖) / (8 * E) ≤ discreteAbsoluteMoment v k 2) ∧
  (∀ (J L : Type) [Fintype J] [Fintype L]
      (v : J → ℂ) (k : J → ℝ) (a b : L → ℝ)
      (T dL N ω ε_sim r : ℝ) (m : ℕ),
    1 ≤ m → 0 ≤ T → 0 ≤ N → 0 ≤ ω → 16 * N * ω ≤ dL →
    0 < ε_sim → 0 < r → 0 < ∑ j, ‖v j‖ →
    ∑ ℓ, a ℓ = 1 → (∀ ℓ, 1 ≤ b ℓ) →
    1 / (64 * (∑ j, ‖v j‖) ^ 3) ≤
      discreteCosineDefect v k (1 / (2 * (∑ j, ‖v j‖))) →
    ((T / (8 * (∑ ℓ, b ℓ))) ^ 3 *
      (dL * discreteAbsoluteMoment v k 2 / ((∑ j, ‖v j‖) * ε_sim))) ^ m ≤ (r ^ 3) ^ m →
    let αQ := ∑ j, ‖v j‖
    let Km := (∑ ℓ, |a ℓ|) * (∑ ℓ, b ℓ)
    let Q_proxy := Km * r
    (T / 16) ^ 3 * (16 * N * ω / (αQ ^ 2 * ε_sim)) ≤ Q_proxy ^ 3) ∧
  (∀ (T e0 N ω α Q δ_sim : ℝ) (m : ℕ),
    1 ≤ m → 0 < T → 0 < e0 → 0 < N → 0 < ω →
    15 / 16 ≤ α → 0 < Q → δ_sim < 6 * α →
    6 * α * (16 * e0 * N * ω * T ^ 3 / (6 * α ^ 2 * Q ^ 3)) ^ m ≤ δ_sim →
    T ^ 3 * ((5 * e0 / 2) * N * ω) < (α * Q) ^ 3) ∧
  (∀ (T E α DL ε_sim Km r : ℝ) (μ : ℕ → ℝ) (m : ℕ),
    0 ≤ T → 0 < E → 0 < α → 0 ≤ DL → 0 < ε_sim →
    1 ≤ Km → 0 ≤ r →
    α / (8 * E) ≤ μ 2 →
    α * (μ 2 / α) ^ m ≤ μ (2 * m) →
    T ^ (2 * m + 1) * DL * μ (2 * m) / (α * ε_sim) ≤ r ^ (2 * m) →
    (T ^ 2 / (8 * E)) ^ m * (T * DL / ε_sim) ≤ (Km * r) ^ (2 * m)) ∧
  (∀ (αR mR R Kp T θ Ω0 DL ε commRoot α' R' commRoot' : ℝ) (p : ℕ),
    2 ≤ p → 0 < αR → 0 < mR → 0 < R → 0 ≤ α' →
    0 < Kp → 0 < T → 0 < θ → 0 < Ω0 → 0 ≤ DL → 0 < ε →
    commRoot ^ p ≤ T * DL * apelBerntsonMomentUpperEnvelope αR mR R p / (αR * ε) →
    (θ / (2 * Ω0)) ^ p * (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε)) ≤ R →
    αR * R ≤ α' * R' →
    commRoot ≤ (2 / θ) * Ω0 * R ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot =
      Kp * T * ((2 / θ) * Ω0) * (αR * R) ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot ≤
      jointCommutatorCost α' Kp T θ Ω0 R' commRoot') ∧
  (∀ (αR R Kp T θ Ω0 commRoot α' R' commRoot' : ℝ),
    0 ≤ αR → 0 ≤ α' → 0 < Kp → 0 < T →
    (2 / θ) * Ω0 * (α' * R') < αR * commRoot →
    α' * commRoot' < αR * commRoot →
    jointCommutatorCost α' Kp T θ Ω0 R' commRoot' <
      jointCommutatorCost αR Kp T θ Ω0 R commRoot) ∧
  (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
      (v : J → ℂ) (C D U : J → Matrix I I ℂ) (Φ : J → ℝ)
      (K_trunc K_ideal : Matrix I I ℂ) (ψ : QState I)
      (T Cm Rm ε_trunc ε_quad τ : ℝ) (r p : ℕ),
    0 < r →
    (∀ i, ‖D i‖ ≤ 1) →
    (∀ i, ‖U i‖ ≤ 1) →
    (∀ i, ‖D i - U i‖ ≤ 6 * ‖C i - U i‖) →
    (∀ i, ‖C i - U i‖ ≤ Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm) →
    ‖K_trunc - K_ideal‖ ≤ ε_trunc →
    ‖(∑ i, v i • (U i) ^ r) - K_trunc‖ ≤ ε_quad →
    ‖toEuclidean_fromVec ψ‖ ≤ 1 →
    τ ≤ ‖toEuclidean_fromVec (K_ideal *ᵥ ψ)‖ →
    let αQ := ∑ i, ‖v i‖
    let Λ := ∑ i, ‖v i‖ * Φ i
    let W_impl := ∑ i, v i • (D i) ^ r
    let ε_total := ε_trunc + ε_quad +
      6 * Cm * T ^ (p + 1) * Λ / (r : ℝ) ^ p + 6 * (r : ℝ) * αQ * Rm
    ‖W_impl - K_ideal‖ ≤ ε_total ∧
    τ - ε_total ≤ ‖toEuclidean_fromVec (W_impl *ᵥ ψ)‖) ∧
  (∀ (J : Type) [Fintype J]
      (v : J → ℂ) (k Φ : J → ℝ)
      (d0 DL R αR δ0 μp δp : ℝ) (p : ℕ),
    0 ≤ d0 → 0 ≤ DL →
    (∀ j, |k j| ≤ R) →
    (∀ j, Φ j ≤ d0 + DL * |k j| ^ p) →
    (∑ j, ‖v j‖) ≤ αR + δ0 →
    discreteAbsoluteMoment v k p ≤ μp + δp →
    discreteAbsoluteMoment v k p ≤ (∑ j, ‖v j‖) * R ^ p ∧
    ∑ j, ‖v j‖ * Φ j ≤ (∑ j, ‖v j‖) * d0 + DL * discreteAbsoluteMoment v k p ∧
    ∑ j, ‖v j‖ * Φ j ≤ (αR + δ0) * d0 + DL * (μp + δp) ∧
    ∑ j, ‖v j‖ * Φ j ≤ (∑ j, ‖v j‖) * (d0 + DL * R ^ p)) ∧
  (∀ (αR mR R Kp T θ Ω0 DL ε δ0 δp commRoot : ℝ) (p : ℕ),
    2 ≤ p → 0 < αR → 0 < mR → 0 < R →
    0 < Kp → 0 < T → 0 < θ → 0 < Ω0 →
    0 ≤ DL → 0 < ε → 0 ≤ δ0 → 0 ≤ δp →
    commRoot ^ p ≤
      T * DL * (apelBerntsonMomentUpperEnvelope αR mR R p + δp) / (αR * ε) →
    (θ / (2 * Ω0)) ^ p *
      (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
        T * DL * δp / (αR * ε * R ^ (p - 1))) ≤ R →
    commRoot ≤ (2 / θ) * Ω0 * R ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot =
      Kp * T * ((2 / θ) * Ω0) * (αR * R) ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot ≤
      Kp * T * ((2 / θ) * Ω0) * ((αR + δ0) * R)) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : QState I) (τ e : ℝ),
    ‖toEuclidean_fromVec ψ‖ ≤ 1 →
    0 < τ → e < τ →
    τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖ →
    ‖W - K‖ ≤ e →
    let u := toEuclidean_fromVec (W *ᵥ ψ)
    let v := toEuclidean_fromVec (K *ᵥ ψ)
    0 < ‖u‖ ∧
    0 < ‖v‖ ∧
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ 2 * e / τ) ∧
  (∀ (α T θ Ω0 R commRoot : ℝ) (m : ℕ),
    2 ≤ m → 0 < α → 0 < T → 0 < θ → 0 < Ω0 → 0 < R →
    2 * (m : ℝ) < 2 * (5 : ℝ) ^ (m - 1) ∧
    jointCommutatorCost α (2 * (m : ℝ)) T θ Ω0 R commRoot <
      jointCommutatorCost α (2 * (5 : ℝ) ^ (m - 1)) T θ Ω0 R commRoot) ∧
  (∀ (E_idx : Type) [Fintype E_idx]
      (w : E_idx → ℝ) (w_min cE N ω C_surv T τ τ0 : ℝ),
    0 ≤ w_min →
    cE * N ≤ (Fintype.card E_idx : ℝ) →
    (∀ e, w_min ≤ w e) →
    0 < C_surv → 0 < N → 0 < ω →
    1 - τ ^ 2 ≤ C_surv * N * ω ^ 2 * T ^ 3 →
    T ^ 3 ≤ (1 - τ0 ^ 2) / (C_surv * N * ω ^ 2) →
    cE * w_min * N * ω ^ 2 ≤ (∑ e : E_idx, w e * ω ^ 2) ∧
    τ0 ^ 2 ≤ τ ^ 2) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : QState I) (τ e D_diss ε_norm : ℝ),
    ‖toEuclidean_fromVec ψ‖ ≤ 1 →
    0 < τ → e < τ →
    1 - D_diss ≤ τ ^ 2 →
    τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖ →
    ‖W - K‖ ≤ e →
    2 * e ≤ ε_norm * τ →
    let u := toEuclidean_fromVec (W *ᵥ ψ)
    let v := toEuclidean_fromVec (K *ᵥ ψ)
    0 < ‖u‖ ∧
    0 < ‖v‖ ∧
    1 - D_diss ≤ ‖v‖ ^ 2 ∧
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ ε_norm) ∧
  (∀ (αR Kp r E0 : ℝ) (S p : ℕ),
    2 ≤ S → 1 < αR → 0 < Kp → 0 < r →
    αR < αR ^ S ∧
    αR * Kp * ((S : ℝ) * r) < αR ^ S * Kp * ((S : ℝ) * r) ∧
    E0 / ((S : ℝ) * r) ^ p = (E0 / r ^ p) / (S : ℝ) ^ p) ∧
  (∀ (Mp c_star R μ_p_trunc μ_star_trunc κ : ℝ) (p : ℕ),
    0 < κ →
    μ_p_trunc ≤ Mp →
    c_star * R ^ (p - 1) / (1 + R ^ 2) ≤ μ_star_trunc →
    Mp * (1 + R ^ 2) < c_star * R ^ (p - 1) →
    μ_p_trunc < μ_star_trunc ∧
    κ * μ_p_trunc < κ * μ_star_trunc) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : QState I)
      (τ ε_norm ε_trunc ε_quad ε_comm ε_tail η_trunc η_quad η_comm η_tail : ℝ),
    ‖toEuclidean_fromVec ψ‖ ≤ 1 →
    0 < τ → 0 < ε_norm → ε_norm < 2 →
    η_trunc + η_quad + η_comm + η_tail ≤ 1 →
    ε_trunc ≤ η_trunc * (ε_norm * τ / 2) →
    ε_quad ≤ η_quad * (ε_norm * τ / 2) →
    ε_comm ≤ η_comm * (ε_norm * τ / 2) →
    ε_tail ≤ η_tail * (ε_norm * τ / 2) →
    τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖ →
    ‖W - K‖ ≤ ε_trunc + ε_quad + ε_comm + ε_tail →
    let u := toEuclidean_fromVec (W *ᵥ ψ)
    let v := toEuclidean_fromVec (K *ᵥ ψ)
    let e_sum := ε_trunc + ε_quad + ε_comm + ε_tail
    e_sum ≤ ε_norm * τ / 2 ∧
    0 < ‖u‖ ∧
    0 < ‖v‖ ∧
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ ε_norm) ∧
  (∀ (κ : ℝ),
    (1 / 2 ≤ κ ∧ κ < 1 →
      max (0 : ℝ) (1 - 2 * κ) = 0 ∧ max (0 : ℝ) (1 - 2 * κ) < (1 - κ) / 3) ∧
    (2 / 5 < κ ∧ κ < 1 →
      max (0 : ℝ) (1 - 2 * κ) < (1 - κ) / 3) ∧
    (κ < 2 / 5 →
      (1 - κ) / 3 < max (0 : ℝ) (1 - 2 * κ)) ∧
    ((1 - (2 / 5 : ℝ)) / 3 = 1 / 5 ∧ max (0 : ℝ) (1 - 2 * (2 / 5 : ℝ)) = 1 / 5)) ∧
  (∀ (αR Kp T θ Ω0 R ω_IP commRoot commRoot_IP : ℝ),
    0 < αR → 0 < Kp → 0 < T → 0 < θ →
    commRoot_IP ≤ (2 / θ) * ω_IP →
    ω_IP < Ω0 * R →
    jointCommutatorCost αR Kp T θ ω_IP 1 commRoot_IP =
      αR * Kp * T * ((2 / θ) * ω_IP) ∧
    jointCommutatorCost αR Kp T θ ω_IP 1 commRoot_IP <
      jointCommutatorCost αR Kp T θ Ω0 R commRoot) ∧
  (∀ (T d_star B_star N D ω C3 sN sD : ℝ),
    0 < T → 0 < d_star → 0 ≤ N → 0 ≤ D → 0 ≤ ω →
    ω ^ 2 ≤ 1 / 4 →
    B_star ^ 2 * ω ^ 2 ≤ 2 * T * d_star →
    C3 * ω ≤ d_star / 4 →
    ω ^ 2 * B_star * sN * sD ≤
      T * sD ^ 2 + (B_star ^ 2 / (4 * T)) * sN ^ 2 * ω ^ 4 ∧
    (d_star / 2) * N * ω ^ 2 + 2 * T * D ≤
      4 * T * D + (N * d_star - 4 * T * D) * ω ^ 2 -
        (T * D + (B_star ^ 2 / (4 * T)) * N * ω ^ 4) ∧
    (d_star / 4) * N * ω ^ 2 + 2 * T * D ≤
      (d_star / 2) * N * ω ^ 2 + 2 * T * D - C3 * N * ω ^ 3) ∧
  (∀ (a_μ r_μ ω : ℝ) (j : ℕ),
    0 ≤ a_μ → 0 ≤ r_μ → 0 ≤ ω → r_μ * ω ≤ 1 / 2 →
    1 / 2 ≤ 1 - r_μ * ω ∧
    ((Nat.factorial j : ℝ) * a_μ * r_μ ^ j) / (1 - r_μ * ω) ^ (j + 1) ≤
      2 ^ (j + 1) * (Nat.factorial j : ℝ) * a_μ * r_μ ^ j) ∧
  (∀ (norm_H' norm_C_plus norm_comm1 norm_comm2 norm_filtered : ℝ),
    norm_H' ≤ norm_C_plus + (1 / 2) * norm_comm1 + norm_filtered →
    norm_filtered ≤ (1 / 12) * norm_comm2 →
    0 ≤ norm_comm2 →
    norm_H' ≤ norm_C_plus + (1 / 2) * norm_comm1 + (1 / 12) * norm_comm2 ∧
    (1 / 12 : ℝ) * norm_comm2 ≤ norm_comm2) ∧
  (∀ (j s : ℕ),
    2 ≤ j → 1 ≤ s →
    let n : ℝ := 2 * (j : ℝ) - 1
    0 < 3 * n - 2 ∧
    0 < (j : ℝ) ∧
    (5 * n + 2) / (3 * n - 2) ≤ (5 / 3 : ℝ) * (((j : ℝ) + 1) / (j : ℝ)) ∧
    suzukiVariationEnvelope (s + 1) =
      ((5 / 3 : ℝ) * (((s : ℝ) + 2) / ((s : ℝ) + 1))) * suzukiVariationEnvelope s ∧
    1 ≤ suzukiVariationEnvelope s) ∧
  (∀ (g_star t q aN δ : ℝ) (ℓ : ℕ),
    0 < g_star → 0 < t → 1 ≤ q → 0 ≤ aN → 0 < δ →
    2 * q * g_star * t ≤ 1 / 4 →
    4 * aN / δ ≤ (4 : ℝ) ^ ℓ →
    (2 * g_star * (2 * q * g_star * t) ^ ℓ) / (1 - 2 * q * g_star * t) ≤
      (8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ ∧
    t * ((8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ) ≤ (1 / 4 : ℝ) ^ ℓ / (3 * q) ∧
    aN * ((1 / 4 : ℝ) ^ ℓ / (3 * q)) + (3 / 32 : ℝ) * δ ≤ (17 / 96 : ℝ) * δ ∧
    (17 / 96 : ℝ) * δ < δ) ∧
  (∀ (Q_patch Q_global C_patch B Km c_pos T N ω : ℝ),
    0 ≤ Q_patch → 0 ≤ Q_global → 0 < T → 0 < N →
    Q_patch ≤ C_patch * T * N * B ^ 2 * Km →
    (C_patch * B ^ 2 * Km) ^ 3 * N ^ 2 < c_pos ^ 3 * ω →
    c_pos ^ 3 * T ^ 3 * N * ω ≤ Q_global ^ 3 →
    Q_patch ^ 3 < Q_global ^ 3 ∧
    Q_patch < Q_global) ∧
  (∀ (N_sites a_slices l_rad : ℕ) (ω T δ χ E_local : ℝ),
    0 ≤ ω → 0 ≤ T → 0 < δ → 0 ≤ χ → χ ≤ 1 / 4 →
    8 * (N_sites : ℝ) * ω * T ≤ δ * (4 : ℝ) ^ l_rad →
    2 * (a_slices : ℝ) * (N_sites : ℝ) * E_local ≤ (3 / 32 : ℝ) * δ →
    (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) ≤
      (2 / 3 : ℝ) * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad ∧
    (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) ≤ δ / 12 ∧
    (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) +
      2 * (a_slices : ℝ) * (N_sites : ℝ) * E_local ≤ (17 / 96 : ℝ) * δ ∧
    (17 / 96 : ℝ) * δ < δ) ∧
  (∀ (H_B b_star J a_seg : ℕ) (β_T Z_star δ δ_node : ℝ),
    0 ≤ β_T → β_T ≤ Z_star → 0 < δ → 0 < δ_node →
    16 * (1 + Z_star) ≤ δ * (2 : ℝ) ^ b_star →
    128 * (a_seg : ℝ) ≤ δ_node * (2 : ℝ) ^ J →
    (4 : ℝ) ^ H_B * (1 + β_T) * (1 / 2 : ℝ) ^ (2 * H_B + b_star) =
      (1 + β_T) * (1 / 2 : ℝ) ^ b_star ∧
    (4 : ℝ) ^ H_B * (1 + β_T) * (1 / 2 : ℝ) ^ (2 * H_B + b_star) ≤ δ / 16 ∧
    12 * (a_seg : ℝ) * (1 / 8 : ℝ) ^ J ≤ (3 / 32 : ℝ) * δ_node ∧
    (3 / 32 : ℝ) * δ_node < δ_node) ∧
  (∀ (α M T norm_f_sq norm_g_sq loss_W c_obs K_rot : ℝ),
    0 < α → 0 < M → 0 ≤ T →
    α ≤ norm_f_sq →
    norm_f_sq ≤ (1 + M * T + (M * T) ^ 2 / 2) * norm_g_sq →
    loss_W = 2 * norm_g_sq →
    K_rot * (1 + M) < c_obs * M ^ 2 →
    2 * α / (1 + M * T + (M * T) ^ 2 / 2) ≤ loss_W ∧
    2 * α ≤ (1 + M * T + (M * T) ^ 2 / 2) * loss_W ∧
    K_rot * α / M ^ 2 < c_obs * α / (1 + M)) ∧
  (∀ (N ω T ε ε_exc ε_tay ε_syn : ℝ),
    0 < ε →
    N * ω ^ 2 * T ^ 2 ≤ 1 →
    ε_exc ≤ ε / 128 →
    ε_tay ≤ ε / 128 →
    ε_syn ≤ ε / 128 →
    1 / 2 ≤ 1 - N * ω ^ 2 * T ^ 2 / 2 ∧
    ε_exc + ε_tay + ε_syn ≤ (3 / 128 : ℝ) * ε ∧
    8 * (ε_exc + ε_tay + ε_syn) ≤ (3 / 16 : ℝ) * ε ∧
    (3 / 16 : ℝ) * ε < ε) ∧
  (∀ (T r_abs : ℝ),
    0 ≤ T → T ≤ 1 / 65536 →
    |r_abs - 1| ≤ 2 * (1792 * T * (1 + 5 * T) + 5 * T) →
    2 * (1792 * T * (1 + 5 * T) + 5 * T) < 1 / 2 ∧
    1 / 2 ≤ r_abs ∧
    r_abs ≤ 3 / 2 ∧
    (1 / 4 : ℝ) ≤ r_abs / 2 ∧
    r_abs / 2 ≤ 3 / 4 ∧
    (1 / 16 : ℝ) ≤ (r_abs / 2) ^ 2) ∧
  (∀ (t_abs γ τ0 η norm_K_psi : ℝ),
    0 ≤ t_abs → t_abs ≤ 1 / 16384 →
    0 < γ → γ ≤ 1 →
    0 < τ0 → τ0 ≤ norm_K_psi →
    η ≤ τ0 / 64 →
    75 * t_abs * (1 + 2240 * t_abs) ^ 2 + 8 * (2240 * t_abs) ^ 2 < 1 / 4 ∧
    τ0 / 32 ≤ norm_K_psi / (32 * γ) ∧
    τ0 / 64 ≤ norm_K_psi / (32 * γ) - η) ∧
  (∀ (lam_gap T : ℝ),
    0 < lam_gap → 0 ≤ T →
    let d_rat := (lam_gap * T ^ 3) / (6 * (1 + (lam_gap * T / 2) ^ 2))
    0 ≤ d_rat ∧
    d_rat ≤ lam_gap * T ^ 3 / 6 ∧
    (lam_gap * T ≤ 2 → lam_gap * T ^ 3 / 12 ≤ d_rat) ∧
    (2 ≤ lam_gap * T → T / (3 * lam_gap) ≤ d_rat)) ∧
  (∀ (D0 b ω Γ η : ℝ),
    D0 = 0 → 0 < b → 0 < ω → 0 < Γ → 0 < η →
    D0 < D0 + b ∧
    ω ^ 2 / (Γ + η) < ω ^ 2 / Γ ∧
    ω ^ 2 / Γ - ω ^ 2 / (Γ + η) = (ω ^ 2 * η) / (Γ * (Γ + η))) ∧
  (∀ (z ρ r κ : ℝ) (M : ℕ),
    0 ≤ z → 0 ≤ ρ → ρ ≤ 1 → 0 < r → z ≤ ρ * r →
    (z / r) ^ M ≤ ρ ^ M ∧
    ρ ^ M ≤ 1 ∧
    ρ ^ (M + 1) ≤ ρ ^ M ∧
    (κ < 1 / 2 → 0 < 1 - 2 * κ) ∧
    1 - 2 * (1 / 2 : ℝ) = 0 ∧
    (1 - 2 * κ) - 3 * ((1 - 2 * κ) / 3) = 0) ∧
  (∀ (N : ℕ) (ε_loc ε_tot : ℝ),
    2 ≤ N → 0 < ε_tot → (N : ℝ) * ε_loc ≤ ε_tot →
    (5 / 3 : ℝ) < (5 / 3 : ℝ) ^ N ∧
    (17 / 9 : ℝ) < (17 / 9 : ℝ) ^ N ∧
    (N : ℝ) * ε_loc ≤ ε_tot ∧
    ε_loc ≤ ε_tot / (N : ℝ)) ∧
  (∀ (d_ov N_glob g tau : ℝ) (p : ℕ),
    1 ≤ p → 0 < d_ov → d_ov < N_glob → 0 < g → 0 < tau →
    (2 * d_ov * g * tau) ^ p < (2 * N_glob * g * tau) ^ p ∧
    (d_ov / N_glob) ^ p ≤ d_ov / N_glob ∧
    d_ov / N_glob < 1) ∧
  (∀ (M_nodes b_thr : ℕ) (αQ ε_thr : ℝ),
    0 < αQ → 0 < ε_thr →
    2 * (M_nodes : ℝ) ≤ αQ * ε_thr * (2 : ℝ) ^ b_thr →
    (M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr ≤ αQ * ε_thr / 2 ∧
    2 * ((M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr) / αQ ≤ ε_thr) ∧
  (∀ (ω a k_abs η : ℝ) (p m : ℕ),
    1 ≤ p → 0 ≤ ω → 0 ≤ a → 0 ≤ k_abs → 0 < η →
    2 * ω ≤ η * (2 : ℝ) ^ m →
    let M := ω + 2 * a * k_abs
    4 * ω * (a * k_abs) * M ^ (p - 1) ≤ 2 * ω * M ^ p ∧
    (3 / 2 : ℝ) * ω * (1 / 2 : ℝ) ^ m ≤ (3 / 4 : ℝ) * η ∧
    (3 / 4 : ℝ) * η < η) ∧
  (∀ (ε δ S : ℝ),
    0 < ε → ε ≤ 1 → δ = ε / 4096 → 0 < S → S ≤ 4 →
    let e := 2 * δ + S * ε / 65536
    e ≤ (3 / 4096 : ℝ) * ε ∧
    e < ε / 128 ∧
    32 * e ≤ (3 / 128 : ℝ) * ε ∧
    32 * e < ε / 4 ∧
    (1 / 64 : ℝ) < (1 / 8 - e) / 4 ∧
    (1 / 8 - e) / 4 ≤ (1 / 8 - e) / S) ∧
  (∀ (m : ℕ) (lj sj w : ℝ),
    1 ≤ m →
    1 / (8 * (m : ℝ)) ≤ lj →
    1 / (4 * (m : ℝ)) ≤ sj →
    sj - lj ≤ w →
    w = (1 / 1048576 : ℝ) / (m : ℝ) ^ 3 →
    1 / lj - 1 / sj = (sj - lj) / (lj * sj) ∧
    1 / lj - 1 / sj ≤ 32 * (m : ℝ) ^ 2 * w ∧
    (2048 : ℝ) * (m : ℝ) * (1 / lj - 1 / sj) ≤ 1 / 16 ∧
    (1 : ℝ) + 1 / 16 = 17 / 16 ∧
    (17 / 16 : ℝ) < 2 ∧
    (10 : ℝ) / 2048 = 5 / 1024 ∧
    (5 / 1024 : ℝ) < 1 / 2) ∧
  (∀ (H R_t ε0 δ β : ℝ) (m : ℕ),
    1 ≤ H → 1 ≤ R_t →
    R_t ≤ 4 * H * (4 : ℝ) ^ m →
    0 < ε0 → ε0 < 1 →
    δ ≤ ε0 / (8 * (4 * H * (4 : ℝ) ^ m)) →
    1 - δ ≤ β →
    let R_h := 4 * H * (4 : ℝ) ^ m
    4 ≤ R_h ∧
    1 ≤ R_t ^ 2 ∧
    δ < 1 / 8 ∧
    7 / 8 < β ∧
    4 * R_t * (ε0 / (4 * R_h)) ≤ ε0) ∧
  (∀ (R_star β_j α ε0 R_bar δ : ℝ) (b : ℕ),
    1 ≤ R_star →
    0 < β_j → β_j ≤ α →
    α ≤ 2 * R_star →
    0 < ε0 → R_star ≤ R_bar →
    δ ≤ ε0 / (8 * R_bar) →
    160 * α * (1 / 2 : ℝ) ^ b ≤ ε0 / (8 * R_bar) →
    let q_j := 1 - (β_j / α) ^ 2
    0 ≤ q_j ∧
    q_j < 1 ∧
    δ + 160 * α * (1 / 2 : ℝ) ^ b ≤ ε0 / (4 * R_bar) ∧
    4 * R_star * (δ + 160 * α * (1 / 2 : ℝ) ^ b) ≤ ε0) ∧
  (∀ (D B0 j_abs ε_state τ0 C_norm η δ : ℝ) (s : ℕ),
    0 < D → D ≤ B0 → B0 < 2 * D →
    0 ≤ j_abs →
    0 < ε_state → 0 < τ0 → 0 < C_norm →
    η = ε_state * τ0 / 64 →
    δ = ε_state * τ0 / (262144 * C_norm) →
    D / (D ^ 2 + j_abs ^ 2) ≤ 2 / B0 ∧
    D / (D ^ 2 + (B0 * (2 : ℝ) ^ s) ^ 2) ≤ 1 / (B0 * (4 : ℝ) ^ s) ∧
    2 * η + 4 * C_norm * δ < ε_state * τ0 / 16) ∧
  (∀ (a b η K K_q1 : ℝ) (q : ℕ),
    2 ≤ q → 0 ≤ a → 0 ≤ b →
    0 < η → 10 ≤ K * η → 1 ≤ K_q1 →
    (a + 2 * b) ^ 3 - 27 * a * b ^ 2 = (a - b) ^ 2 * (a + 8 * b) ∧
    27 * a * b ^ 2 ≤ (a + 2 * b) ^ 3 ∧
    10 / K ≤ η ∧
    (K_q1 - 1) / (4 * ((q : ℝ) - 1)) < K_q1 / 4 ∧
    K_q1 / 4 ≤ 2 * K_q1) ∧
  (∀ (b q : ℕ) (η ε_state τ0 S η_c : ℝ),
    6 ≤ b → 3 ≤ q →
    0 < η → 64 ≤ η * (2 : ℝ) ^ b →
    0 < ε_state → ε_state ≤ 1 →
    0 < τ0 → τ0 ≤ 1 →
    0 < S → S ≤ 32 →
    η_c = ε_state * τ0 / 64 →
    let e := 2 * η_c + η_c + S * ε_state * τ0 / 2048
    8 * (b : ℝ) < 24 * (b : ℝ) ∧
    24 * (b : ℝ) ≤ 8 * (b : ℝ) * (q : ℝ) ∧
    2 * (1 / 2 : ℝ) ^ b ≤ η / 32 ∧
    3 * (1 / 2 : ℝ) ^ b ≤ (3 / 64 : ℝ) * η ∧
    e ≤ ε_state * τ0 / 16 ∧
    4 * e / τ0 ≤ ε_state / 4 ∧
    τ0 / 64 < (15 / 512 : ℝ) * τ0 ∧
    (15 / 512 : ℝ) * τ0 ≤ (τ0 - e) / 32) ∧
  (∀ (T r L_s Ω η δ_c ε τ0 η_s : ℝ),
    0 < T → 0 < r → 0 < L_s → 0 < Ω → 0 < η →
    δ_c = η / (128 * (1 + T) * L_s * Ω) →
    0 < ε → ε ≤ 1 →
    0 < τ0 → τ0 ≤ 1 →
    η_s = ε * τ0 / 65536 →
    let e_s := η_s + η_s + η_s / 2 + η_s
    r * L_s * ((T / r) * Ω * δ_c) = T * L_s * Ω * δ_c ∧
    T * L_s * Ω * δ_c = (T / (1 + T)) * (η / 128) ∧
    T * L_s * Ω * δ_c < η / 128 ∧
    e_s = (7 / 2 : ℝ) * η_s ∧
    e_s < 4 * η_s ∧
    4 * e_s / τ0 < ε / 4096 ∧
    τ0 / 64 ≤ (τ0 - 4 * η_s) / 32 ∧
    (1 + e_s) / 32 < 1 / 16) ∧
  -- (19) Two-sided preparation-query conditioning, Pauli three-phase regime & LCU scale invariance / single-copy optimum
  (∀ (χ p0 ε ζ M_win : ℝ),
    1 ≤ χ →
    0 < p0 → p0 ≤ 1 →
    0 ≤ ε → ε < 1 →
    0 < ζ → ζ < 1 →
    χ ≤ M_win → M_win < 2 * χ →
    0 < (p0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ∧
    (p0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ (p0 * (1 - ε) / 2) * χ ∧
    ((1 - ζ) ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ 12 * χ ∧
    4 * (M_win + 1) ≤ 12 * χ ∧
    2 * M_win - 1 < 4 * χ) ∧
  (∀ (c h d x a μ ω : ℝ),
    c ^ 2 + h ^ 2 - d ^ 2 = 1 →
    0 ≤ x →
    0 < a → 0 < μ → 0 < ω →
    a ^ 2 - μ ^ 2 = ω ^ 2 →
    (c ^ 2 + h ^ 2) - d ^ 2 = 1 ∧
    1 ≤ c ^ 2 + h ^ 2 ∧
    1 + 2 * x + x ^ 2 ≤ 1 + 2 * x + 2 * x ^ 2 ∧
    1 + 2 * x + 2 * x ^ 2 ≤ (1 + 2 * x) ^ 2 ∧
    a - μ = ω ^ 2 / (a + μ) ∧
    0 < a - μ ∧
    1 < a / μ) ∧
  (∀ (lam β norm_A_psi σ_min σ_max : ℝ),
    0 < lam → 0 < β → 0 ≤ norm_A_psi →
    0 < σ_min → σ_min ≤ σ_max →
    (lam * norm_A_psi) ^ 2 / (lam * β) ^ 2 = norm_A_psi ^ 2 / β ^ 2 ∧
    0 < (σ_min / σ_max) ^ 2 ∧
    (σ_min / σ_max) ^ 2 ≤ 1 ∧
    (σ_max / σ_min) ^ 2 * (σ_min / σ_max) ^ 2 = 1) ∧
  -- (20) Untouched-spectator minimax filter & dark Pythagorean sandwich, critical-window bridge & two-term block stability, coarse Trotter resonance & Cayley / local-gate bounds
  (∀ (s w q_c x_D x_B : ℝ),
    1 < s →
    0 ≤ w → w ≤ 1 →
    0 ≤ q_c → q_c < 1 →
    (s - 1) / (s + 1) - ((s ^ 2 - 1) * w * (1 - w)) / (1 + (s ^ 2 - 1) * w) =
      ((s - 1) * ((s + 1) * w - 1) ^ 2) / ((s + 1) * (1 + (s ^ 2 - 1) * w)) ∧
    ((s ^ 2 - 1) * w * (1 - w)) / (1 + (s ^ 2 - 1) * w) ≤ (s - 1) / (s + 1) ∧
    0 < 1 / (s + 1) ∧
    1 / (s + 1) < 1 / 2 ∧
    x_D ^ 2 ≤ x_D ^ 2 + q_c ^ 2 * x_B ^ 2 ∧
    x_D ^ 2 + q_c ^ 2 * x_B ^ 2 ≤ x_D ^ 2 + x_B ^ 2) ∧
  (∀ (u κ η : ℝ),
    0 ≤ u → u ≤ 1 →
    1 ≤ κ →
    0 ≤ η → η ≤ 1 / (2 * κ ^ 2) →
    (4 / 5 : ℝ) ≤ 1 - u / 5 ∧
    1 + u / 5 ≤ (6 / 5 : ℝ) ∧
    (2 * (u / 5)) / (1 - u / 5) = (2 * u) / (5 - u) ∧
    (2 * u) / (5 - u) ≤ u / 2 ∧
    u / 2 ≤ (1 / 2 : ℝ) ∧
    1 / (2 * κ ^ 2) ≤ 1 / κ ^ 2 - η ∧
    2 * η * κ ^ 2 ≤ 1) ∧
  (∀ (u R_t R_hat β s_cont : ℝ) (n : ℕ),
    1 ≤ n →
    1 ≤ R_t →
    R_hat ≤ (9 / 4 : ℝ) * R_t →
    0 ≤ β → β ≤ 2 * R_t →
    0 < s_cont → s_cont < 1 →
    0 < 1 - s_cont ∧
    1 < 1 / s_cont ∧
    ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + ((2 * u) / (1 + u ^ 2)) ^ 2 = 1 ∧
    8 * β * R_hat ≤ 36 * R_t ^ 2 ∧
    2 * (n + 2) + 30 * ((n + 2) - 1) + 1 ≤ 34 * n + 72) ∧
  (∀ (D R_0 β ε0 p4 b2 L_j M_j : ℝ),
    1 ≤ D → D ≤ R_0 →
    0 < β → β ≤ R_0 + 1 →
    0 < ε0 → ε0 < 1 →
    4 ≤ p4 →
    0 ≤ L_j → L_j ≤ b2 →
    0 ≤ M_j → M_j ≤ b2 →
    1 + (16 / 15 : ℝ) * (D - 1) ≤ 2 * D - 1 ∧
    2 * D - 1 < 2 * D ∧
    3 * p4 + 2 ≤ 4 * p4 ∧
    ((b2 + M_j) ^ 2 - L_j ^ 2) ^ 2 + (2 * L_j * (b2 + M_j)) ^ 2 =
      ((b2 + M_j) ^ 2 + L_j ^ 2) ^ 2 ∧
    b2 ^ 2 ≤ (b2 + M_j) ^ 2 + L_j ^ 2 ∧
    (b2 + M_j) ^ 2 + L_j ^ 2 ≤ 5 * b2 ^ 2 ∧
    ε0 / (8 * R_0) + 128 * β * (ε0 / (1024 * R_0 * (R_0 + 1))) ≤ ε0 / (4 * R_0)) ∧
  (∀ (R_t δ ε L_star : ℝ),
    1 ≤ R_t →
    0 ≤ δ → δ < 1 / 8 →
    0 < ε → ε ≤ 1 →
    0 < L_star →
    (7 / 8 : ℝ) < 1 - δ ∧
    (3 / 2 : ℝ) * R_t + δ ≤ (13 / 8 : ℝ) * R_t ∧
    (13 / 8 : ℝ) * R_t ≤ 2 * R_t ∧
    2 * R_t + 2 * δ ≤ (9 / 4 : ℝ) * R_t ∧
    8 * ((13 / 8 : ℝ) * R_t) * ((9 / 4 : ℝ) * R_t) = (117 / 4 : ℝ) * R_t ^ 2 ∧
    (117 / 4 : ℝ) * R_t ^ 2 < 36 * R_t ^ 2 ∧
    (1 / 2 : ℝ) * (1 / 2 - 1 / 8) = 3 / 16 ∧
    2 * L_star * (ε / (256 * L_star)) = ε / 128 ∧
    (15 / 128 : ℝ) ≤ 1 / 8 - ε / 128 ∧
    (1 / 16 : ℝ) < 15 / 128 ∧
    ε / 2 + 2 * (ε / 128) / (1 / 8 : ℝ) = (5 / 8 : ℝ) * ε ∧
    (5 / 8 : ℝ) * ε < ε) ∧
  (∀ (M r n : ℝ),
    1 ≤ M → 1 ≤ n →
    0 ≤ r → r + 1 ≤ M →
    8 * ((M + 1) / 2) = 4 * (M + 1) ∧
    16 * ((M + 1) / 2) = 8 * (M + 1) ∧
    2 * M - 1 < 2 * M ∧
    (2 * r + 1) * (2 * n + 5) + r * ((34 * n + 72) + 1) = r * (38 * n + 83) + 2 * n + 5 ∧
    r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) ∧
    M * (38 * n + 83) < M * (38 * n + 83) + 3 * n + 5) ∧
  (∀ (r_j d_abs R_j α κ_star R1 R2 E : ℝ),
    1 ≤ r_j → 0 ≤ d_abs →
    R_j = r_j + d_abs →
    R_j ≤ κ_star → κ_star ≤ α → α ≤ 2 * κ_star →
    1 ≤ R1 → R1 ≤ 2 →
    1 ≤ R2 → R2 ≤ 3 →
    0 < E →
    let p0 := r_j
    let p1 := d_abs
    let p2 := (α - R_j) / 2
    let p3 := (α - R_j) / 2
    0 ≤ p0 ∧
    0 ≤ p1 ∧
    0 ≤ p2 ∧
    0 ≤ p3 ∧
    p0 + p1 + p2 + p3 = α ∧
    p2 * 1 + p3 * (-1) = 0 ∧
    R_j ^ 2 * α ^ 2 ≤ 4 * κ_star ^ 4 ∧
    1 / (4 * κ_star ^ 4) ≤ 1 / (R_j ^ 2 * α ^ 2) ∧
    (5 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 1 ∧
    (5 / 4 + 3 / 4 : ℝ) / (5 / 4 - 3 / 4 : ℝ) = 2 ^ 2 ∧
    (5 / 3 : ℝ) ^ 2 - (4 / 3 : ℝ) ^ 2 = 1 ∧
    (5 / 3 + 4 / 3 : ℝ) / (5 / 3 - 4 / 3 : ℝ) = 3 ^ 2 ∧
    (4 / 3 : ℝ) - (3 / 4 : ℝ) = 7 / 12 ∧
    E ≤ E * R1 * R2 ∧
    E * R1 * R2 ≤ 6 * E) ∧
  (∀ (x y z M r n : ℝ),
    1 ≤ n →
    0 ≤ r → r + 1 ≤ M →
    x + y + z - (x + y - 2 * x * y) - (x + z - 2 * x * z) - (y + z - 2 * y * z) +
      (x + y + z - 2 * (x * y + x * z + y * z) + 4 * x * y * z) = 4 * x * y * z ∧
    2 * (n + 2) + 30 * ((n + 2) - 1) + 1 = 32 * n + 35 ∧
    32 * n + 35 ≤ 34 * n + 72 ∧
    (2 * r + 1) * (2 * n + 5) + r * ((32 * n + 35) + 1) = r * (36 * n + 46) + 2 * n + 5 ∧
    r * (36 * n + 46) + 2 * n + 5 ≤ r * (38 * n + 83) + 2 * n + 5 ∧
    r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) ∧
    2 * ((M - 1) / 4) + 1 = (M + 1) / 2 ∧
    8 * ((M + 1) / 2) = 4 * (M + 1) ∧
    16 * ((M + 1) / 2) = 8 * (M + 1) ∧
    (2 : ℝ) * 7 ^ 8 < 8 ^ 8 ∧
    (2 : ℝ) * 15 ^ 16 < 16 ^ 16) ∧
  (∀ (γ_0 δ Q T_star χ p_0 ε m : ℝ),
    0 < γ_0 → 0 < δ →
    γ_0 ≤ Q → T_star ≤ 2 * Q / γ_0 + 1 →
    γ_0 ≤ 2 * T_star * δ →
    1 ≤ χ → δ ≤ 2 / χ →
    γ_0 = p_0 * (1 - ε) →
    2 ≤ m →
    2 * Q / γ_0 + 1 ≤ 3 * Q / γ_0 ∧
    γ_0 ≤ 6 * Q * δ / γ_0 ∧
    γ_0 ^ 2 / (6 * δ) ≤ Q ∧
    (p_0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ γ_0 ^ 2 / (6 * δ) ∧
    ((m ^ 2 + 1) / (2 * m)) ^ 2 - ((m ^ 2 - 1) / (2 * m)) ^ 2 = 1 ∧
    (m ^ 2 + 1) / (2 * m) + (m ^ 2 - 1) / (2 * m) = m ∧
    (m ^ 2 + 1) / (2 * m) - (m ^ 2 - 1) / (2 * m) = 1 / m ∧
    4 * (m ^ 2 - 1) - 3 * m ^ 2 = (m - 2) * (m + 2) ∧
    (3 / 8 : ℝ) * m ≤ (m ^ 2 - 1) / (2 * m) ∧
    (9 / 64 : ℝ) * m ^ 2 ≤ ((m ^ 2 - 1) / (2 * m)) ^ 2 ∧
    (γ_0 ^ 2 / 12) * ((9 / 64 : ℝ) * m ^ 2) = (3 * γ_0 ^ 2 / 256) * m ^ 2) ∧
  (∀ (γ_C Q β_R ε τ0 η : ℝ),
    0 ≤ γ_C → 0 ≤ Q → 0 < β_R →
    γ_C + Q ≤ β_R →
    0 < ε → ε ≤ 1 →
    0 < τ0 → τ0 ≤ 1 →
    η = ε * τ0 / (2 ^ 18 : ℝ) →
    let w1 := γ_C / β_R
    let w2 := Q / β_R
    let w3 := 1 - (γ_C + Q) / β_R
    let e_cut := η / 16 + 32 * (η / 128) + η + η + η
    0 ≤ w1 ∧
    0 ≤ w2 ∧
    0 ≤ w3 ∧
    w1 + w2 + w3 = 1 ∧
    e_cut = (53 / 16 : ℝ) * η ∧
    e_cut < 4 * η ∧
    4 * e_cut / τ0 < (16 * η) / τ0 ∧
    (16 * η) / τ0 = ε / (2 ^ 14 : ℝ) ∧
    ε / (2 ^ 14 : ℝ) < ε) ∧
  (∀ (z A Delta N : ℝ),
    2 ≤ Delta → 3 ≤ N →
    -4 * (1 - z ^ 2) + (1 - z ^ 2) * (1 + z) - (1 - z) ^ 3 = -4 * (1 - z) ∧
    (1 : ℝ) - (8 / 3 : ℝ) * (1 / 64 : ℝ) = 23 / 24 ∧
    (1 / 4 : ℝ) < 23 / 24 ∧
    (A ^ 2 - A) ^ 2 - (1 / 4 : ℝ) * A ^ 2 = A ^ 2 * (A - 1 / 2) * (A - 3 / 2) ∧
    (Delta + 1) ^ 2 * N ^ 2 - (1 + Delta * N + (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2) =
      (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 + Delta * N * (2 * N - 1) + (N ^ 2 - 1) ∧
    1 + Delta * N + (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 ≤ (Delta + 1) ^ 2 * N ^ 2 ∧
    N / 3 ≤ N - 2) ∧
  (∀ (T δ t_h x z C_p C_m m : ℝ),
    0 < T → δ ≠ 0 → z ≠ 1 →
    0 < m → m ≤ 1 →
    2 * T * t_h + 2 * T * (-δ) * (t_h / δ) = 0 ∧
    (x / (z - 1)) * ((C_p - C_m) / 2 + z * ((C_p + C_m) / 2)) =
      -(x * (1 + z) / (2 * (1 - z))) * C_p + (x / 2) * C_m ∧
    20 * T ^ 2 - 4 * T ^ 2 * (2 + 3 * m) = 12 * T ^ 2 * (1 - m) ∧
    4 * T ^ 2 * (2 + 3 * m) ≤ 20 * T ^ 2 ∧
    4 * T ^ 2 * (2 / m ^ 2 + 3 / m) ≤ 20 * T ^ 2 / m ^ 2) ∧
  (∀ (u e_t E : ℝ),
    1 / 2 ≤ u → u ≤ 1 →
    1 / 2 ≤ e_t → e_t ≤ 1 →
    0 < E → E ≤ 1 / 32 →
    1 - (2 * u ^ 2 - 1) = 2 * (1 - u) * (1 + u) ∧
    1 - (2 * u ^ 2 - 1) - 3 * (1 - u) = (1 - u) * (2 * u - 1) ∧
    3 * (1 - u) ≤ 1 - (2 * u ^ 2 - 1) ∧
    3 * (1 - e_t) - (1 - e_t ^ 2) = (1 - e_t) * (2 - e_t) ∧
    0 ≤ (1 - e_t) * (2 * e_t - 1) ∧
    4 * E ≤ (1 / 8 : ℝ) ∧
    (1 / 8 : ℝ) < 1 / 2 ∧
    (3 / 2 : ℝ) + (-2 : ℝ) + (1 / 2 : ℝ) = 0 ∧
    (3 / 2 : ℝ) + (2 : ℝ) + (1 / 2 : ℝ) = 2 ^ 2 ∧
    1 ^ 2 * (2 : ℝ) + 2 ^ 2 * (1 / 2 : ℝ) = 2 * 2 ^ (2 - 1) ∧
    -(1 * (-2 : ℝ) + 2 * (1 / 2 : ℝ)) = 1) ∧
  (∀ (c t b R_G : ℝ),
    t + 2 ≠ 0 →
    6 ≤ b → b ≤ c ^ 2 → c ^ 2 ≤ 2 * b →
    R_G = 8 * b →
    let y0 := 1 + 2 * c ^ 2
    y0 ^ 2 - 1 = 4 * c ^ 2 * (1 + c ^ 2) ∧
    4 * c ^ 2 * (1 - y0) + (y0 ^ 2 - 1) = 4 * c ^ 2 * (1 - c ^ 2) ∧
    8 * b * (4 * c ^ 2) ≤ R_G ^ 2 ∧
    (t + 2) + 2 * (2 * t - 1) = 5 * t ∧
    2 * (t + 2) - (2 * t - 1) = 5 ∧
    (1 / 2 + (2 * t - 1) / (t + 2)) / (1 - (1 / 2) * ((2 * t - 1) / (t + 2))) = t ∧
    (2 : ℝ) * (1 / 2 ^ 10 : ℝ) = 1 / 2 ^ 9 ∧
    (1 / 2 ^ 9 : ℝ) < 1 / 2 ^ 8) ∧
  (∀ (t1 t2 : ℝ),
    t1 ≠ t2 →
    let a1 := -t2 / (t1 - t2)
    let a2 := -t1 / (t2 - t1)
    a1 + a2 = 1 ∧
    a1 * t1 + a2 * t2 = 0 ∧
    a1 * t1 ^ 2 + a2 * t2 ^ 2 = -t1 * t2 ∧
    (-1 / 3 : ℝ) + (4 / 3 : ℝ) = 1 ∧
    (-1 / 3 : ℝ) * 1 + (4 / 3 : ℝ) * (1 / 4 : ℝ) = 0 ∧
    (-1 / 3 : ℝ) * 1 ^ 2 + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 = -(1 / 4 : ℝ) ∧
    (1 / 24 : ℝ) + (-16 / 15 : ℝ) + (81 / 40 : ℝ) = 1 ∧
    (1 / 24 : ℝ) * 1 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) + (81 / 40 : ℝ) * (1 / 9 : ℝ) = 0 ∧
    (1 / 24 : ℝ) * 1 ^ 2 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) ^ 2 + (81 / 40 : ℝ) * (1 / 9 : ℝ) ^ 2 = 0 ∧
    (1 / 24 : ℝ) * 1 ^ 3 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) ^ 3 + (81 / 40 : ℝ) * (1 / 9 : ℝ) ^ 3 = 1 / 36 ∧
    ((2 : ℝ) ^ 2 + 1 ^ 2) / 6 ^ 2 = 5 / 36) ∧
  (∀ (N d j : ℝ),
    0 ≤ j → j ≤ d - 1 →
    1 ≤ d → d ≤ N →
    N * d - (N - j) * (j + 1) = N * (d - 1 - j) + j * (j + 1) ∧
    (N - j) * (j + 1) ≤ N * d ∧
    (N - d) * (d + 1) ≤ N * (d + 1) ∧
    (N - 1) + 2 * (N - 2) + (N - 2) * (N - 3) = (N - 1) ^ 2 ∧
    (8 - 2 : ℝ) * (2 + 1) = 18 ∧
    (18 : ℝ) ≤ 24 ∧
    (24 : ℝ) = 8 * 3 ∧
    4 * (8 : ℝ) * 3 ≤ (16 : ℝ) ^ 2 ∧
    (16 : ℝ) ^ 2 = 8 * 8 * 4 ∧
    8 * (8 : ℝ) * 4 < 32 * 8 * 3 ∧
    (7 : ℝ) + 12 + 30 = 7 ^ 2) ∧
  (∀ (η_F z p_0 pbar_0 e_0 : ℝ),
    0 ≤ η_F → η_F ≤ 1 / 8 →
    p_0 + pbar_0 + e_0 = 1 →
    η_F + (2 * η_F) ^ 2 = η_F * (1 + 4 * η_F) ∧
    η_F * (1 + 4 * η_F) ≤ (3 / 2) * η_F ∧
    (3 / 2) * η_F ≤ 2 * η_F ∧
    4 * η_F ≤ 1 / 2 ∧
    z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z ^ 2 - 16) * e_0 =
      z ^ 2 * (p_0 + pbar_0 + e_0) + 4 * z * (p_0 - pbar_0) - 16 * e_0 ∧
    z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z ^ 2 - 16) * e_0 =
      z ^ 2 + 4 * z * (p_0 - pbar_0) - 16 * e_0 ∧
    (1 / 8 : ℝ) + 4 * (1 / 8 : ℝ) ^ 2 = 3 / 16 ∧
    (3 / 16 : ℝ) / (1 - 3 / 16) = 3 / 13 ∧
    (3 / 13 : ℝ) < 1 / 4 ∧
    (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    (4 : ℝ) * (4 + 4) = 32) ∧
  (∀ (N x : ℝ),
    0 ≤ x → x < 1 →
    2 * 1 ^ 2 + (N - 2) * 2 ^ 2 = 2 * (N - 2) + 2 * (N - 1) ∧
    1 / 2 ≤ (1 + x ^ 2) / 2 ∧
    2 * (1 + x ^ 2) - (1 + x) ^ 2 = (1 - x) ^ 2 ∧
    1 - (1 + x) ^ 2 / (2 * (1 + x ^ 2)) = (1 - x) ^ 2 / (2 * (1 + x ^ 2)) ∧
    0 < (1 - x) ^ 2 / (2 * (1 + x ^ 2)) ∧
    16 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 = 8 ∧
    4 * (1 / 2 : ℝ) * (1 + 4 + 1) = 12 ∧
    1 - (1 + (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 / 2 : ℝ) ^ 2)) = 1 / 10) ∧
  (∀ (u η : ℝ),
    (4 / 3 : ℝ) + (-1 / 3 : ℝ) = 1 ∧
    (4 / 3 : ℝ) * (1 / 4 : ℝ) + (-1 / 3 : ℝ) = 0 ∧
    (4 / 3 : ℝ) ^ 2 + (-1 / 3 : ℝ) ^ 2 = 17 / 9 ∧
    (17 / 9 : ℝ) - (8 / 9 : ℝ) * u = 1 + (4 / 9 : ℝ) * (2 - 2 * u) ∧
    (-21 / 125 : ℝ) ^ 2 + (-72 / 125 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    (4 / 5 : ℝ) * (1 - 3 / 5) = 8 / 25 ∧
    (0 : ℝ) < 8 / 25 ∧
    1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 ∧
    (2 * (22 / 7 : ℝ)) ^ 2 / 7 = 1936 / 343 ∧
    (1936 / 343 : ℝ) < 16 ∧
    4 * η + 2 * η = 6 * η) ∧
  (∀ (x y t : ℝ),
    0 ≤ x → 0 ≤ y →
    t ≠ 1 →
    (x ^ 2 + y ^ 2) - 2 * x * y = (x - y) ^ 2 ∧
    2 * x * y ≤ x ^ 2 + y ^ 2 ∧
    2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 ∧
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) ∧
    x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 ∧
    1 / (1 - t) + t / (1 - t) ^ 2 = 1 / (1 - t) ^ 2 ∧
    (4 / 3 : ℝ) + 4 / 9 = 16 / 9 ∧
    1 / (1 - (1 / 4 : ℝ)) ^ 2 = 16 / 9 ∧
    ((1 / 2 : ℝ) / (2 * (1 + 1))) ^ 2 = 1 / 64 ∧
    4 * (1 / 64 : ℝ) * (1 ^ 2 + 1 ^ 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 ∧
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ) ^ 2) ∧
  (∀ (S S_bar r δ_sim m2_pow p2 : ℝ),
    0 < S → S ≤ S_bar →
    0 < r → 0 < δ_sim →
    m2_pow ≤ 2 →
    0 < p2 → p2 ≤ δ_sim / (128 * S_bar * r) →
    36 * S * r * m2_pow * p2 ≤ 72 * S * r * p2 ∧
    72 * S * r * p2 ≤ (9 / 16 : ℝ) * δ_sim ∧
    (9 / 16 : ℝ) * δ_sim < δ_sim ∧
    (1 : ℝ) - 1 / 16 = 15 / 16 ∧
    (1 : ℝ) - 3 / 8 - 1 / 8 = 1 / 2 ∧
    (1 : ℝ) ^ 2 / 2 ^ 1 ≤ 2 ∧
    (2 : ℝ) ^ 2 / 2 ^ 2 ≤ 2 ∧
    (3 : ℝ) ^ 2 / 2 ^ 3 ≤ 2 ∧
    (4 : ℝ) ^ 2 / 2 ^ 4 ≤ 2 ∧
    (1 : ℝ) ≤ (3 : ℝ) ^ 3 / 6 ∧
    (3 : ℝ) ^ 3 / 6 = 9 / 2 ∧
    (1 : ℝ) - (8 / 3 : ℝ) * (1 / 64 : ℝ) = 23 / 24 ∧
    (1 / 4 : ℝ) < 23 / 24) ∧
  (∀ (b_s h_s r K m_v v_R v_I : ℝ),
    0 < r → 0 < K →
    m_v ^ 2 = v_R ^ 2 + v_I ^ 2 →
    b_s ^ 2 / r + h_s ^ 2 * r - 2 * b_s * h_s = (b_s - r * h_s) ^ 2 / r ∧
    2 * b_s * h_s ≤ b_s ^ 2 / r + h_s ^ 2 * r ∧
    (1 / K) * K = 1 ∧
    (1 / K) * K ^ 2 = K ∧
    (m_v - v_R) ^ 2 + v_I ^ 2 = 2 * m_v * (m_v - v_R) ∧
    1 / (2 / 3 : ℝ) + 4 / (4 / 3 : ℝ) = 9 / 2 ∧
    (2 / 3 : ℝ) + (4 / 3 : ℝ) = 3 ^ 2 / (9 / 2 : ℝ) ∧
    (4 : ℝ) / 2 + 2 = 2 * 2) ∧
  (∀ (s q_norm m : ℝ),
    0 ≤ s → s ≤ 1 →
    q_norm ≤ 1 →
    2 ≤ m →
    (1 - s) + s * q_norm ≤ 1 ∧
    6 * (1 / 24 : ℝ) = 1 / 4 ∧
    1 - (2 * m + 1) / 3 = (2 - 2 * m) / 3 ∧
    (2 - 2 * m) / 3 ≤ -2 / 3 ∧
    (-2 / 3 : ℝ) < 0 ∧
    (1 + 1 / 4 : ℝ) ^ 4 - 1 - 4 * (1 / 4 : ℝ) = 113 / 256 ∧
    6 * (1 / 4 : ℝ) ^ 2 = 3 / 8 ∧
    (3 / 8 : ℝ) < 113 / 256 ∧
    (8 : ℝ) * (1 / 2 : ℝ) ^ 5 = 1 / 4) ∧
  (∀ (a b T δ s_a c_a : ℝ),
    a - b ≠ 0 → a + b ≠ 0 →
    δ ≠ 0 →
    c_a ^ 2 - s_a ^ 2 = 1 →
    (2 * T * δ / ((a - b) * (a + b))) * ((a - b) ^ 2 / δ) = 2 * T * ((a - b) / (a + b)) ∧
    1 + 2 * s_a ^ 2 = c_a ^ 2 + s_a ^ 2 ∧
    (c_a ^ 2 + s_a ^ 2) ^ 2 - 1 = (2 * s_a * c_a) ^ 2 ∧
    2 * (1 : ℝ) * ((2 - 1 : ℝ) / (2 + 1 : ℝ)) = 2 / 3 ∧
    1 + 2 * (3 / 4 : ℝ) ^ 2 = 17 / 8 ∧
    (17 / 8 : ℝ) ^ 2 - 1 = (2 * (3 / 4 : ℝ) * (5 / 4 : ℝ)) ^ 2 ∧
    2 * (3 : ℝ) = 6 ∧
    (3 : ℝ) ^ 2 = 9 ∧
    (2 : ℝ) * 2 - 2 * 2 = 0) ∧
  (∀ (K D ν π_rat : ℝ),
    10 ≤ K → 1 ≤ D →
    0 ≤ ν → ν ≤ D →
    3 < π_rat → π_rat < 7 / 2 →
    (3 + π_rat / 2) / K < 5 / K ∧
    5 / K ≤ 1 / 2 ∧
    1 < π_rat - 5 / K ∧
    π_rat + 5 / K < 4 ∧
    (3 + (22 / 7 : ℝ) / 2) / 10 = 64 / 140 ∧
    (64 / 140 : ℝ) < 5 / 10 ∧
    (10 : ℝ) - 1 = 9 ∧
    (2 : ℝ) * 4 * 1 * 1 * (10 - 1) / 4 = 18) ∧
  (∀ (s_d t_d χ M_win t : ℝ),
    s_d ^ 2 + t_d ^ 2 = 1 →
    1 ≤ χ → χ ≤ M_win → M_win ≤ 2 * χ →
    0 ≤ t →
    s_d * s_d + t_d * t_d = 1 ∧
    s_d * t_d - t_d * s_d = 0 ∧
    4 * (M_win + 1) ≤ 12 * χ ∧
    (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) ∧
    (1 / 2 : ℝ) * (1 + t) ≤ 1 + t ∧
    1 + t ≤ 2 * (1 + t) ∧
    (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    4 * (4 + 1 : ℝ) = 20 ∧
    (20 : ℝ) ≤ 12 * 3) ∧
  (∀ (x r m s_1 : ℝ),
    0 ≤ x → x ≤ r → r ^ 2 = 1 + x ^ 2 →
    2 ≤ m → 5 / 6 ≤ s_1 → s_1 ≤ 1 →
    ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 - 2 * (1 + x ^ 2) =
      (1 / 4 : ℝ) * (1 + 2 * x ^ 2) + (3 / 2 : ℝ) * r * x ∧
    2 * (1 + x ^ 2) < ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 ∧
    ((m + 1 / m) / 2) ^ 2 - ((m - 1 / m) / 2) ^ 2 = 1 ∧
    (m + 1 / m) / 2 + (m - 1 / m) / 2 = m ∧
    (3 / 4 : ℝ) * m ≤ m - 1 / m ∧
    (5 / 8 : ℝ) * m ≤ (m - 1 / m) * s_1 ∧
    (9 / 64 : ℝ) * m ^ 2 < (25 / 64 : ℝ) * m ^ 2 ∧
    (25 / 64 : ℝ) * m ^ 2 ≤ ((m - 1 / m) * s_1) ^ 2 ∧
    ((m - 1 / m) * s_1) ^ 2 ≤ m ^ 2 ∧
    ((2 + 1 / 2 : ℝ) / 2) ^ 2 - ((2 - 1 / 2 : ℝ) / 2) ^ 2 = 1 ∧
    ((2 - 1 / 2 : ℝ) * (5 / 6 : ℝ)) ^ 2 = 25 / 16 ∧
    (25 / 64 : ℝ) * (2 : ℝ) ^ 2 = 25 / 16)

example : G15_JointRate := joint_kernel_quadrature_inner_comparison
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.joint_kernel_quadrature_inner_comparison

private theorem x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not

private theorem z_hermitian : PauliZ.IsHermitian := pauliZ_conjTranspose

private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

/-- Concrete Pauli X, Z commutator cycle check at `a = 3, ω = 5`. -/
theorem pauli_xz_commutator_cycle_consumer :
    let H := pauliHamiltonian PauliX 5
    let L := pauliDissipator PauliZ 3
    matComm H L = ((-30 : ℝ) : ℂ) • (PauliX * PauliZ) ∧
    matComm H (matComm H (PauliX * PauliZ)) = ((100 : ℝ) : ℂ) • (PauliX * PauliZ) ∧
    matComm L (matComm H (PauliX * PauliZ)) = 0 ∧
    matComm H (matComm L (PauliX * PauliZ)) = 0 ∧
    matComm L (matComm L (PauliX * PauliZ)) = ((36 : ℝ) : ℂ) • (PauliX * PauliZ) := by
  have helem := pauli_elementary_commutators PauliX PauliZ 3 5
    x_square pauliZ_mul_self xz_anticommute
  have hcycle := pauli_two_step_cycle_commutator PauliX PauliZ 3 5
    x_square pauliZ_mul_self xz_anticommute
  dsimp only at helem hcycle ⊢
  refine ⟨?_, ?_, hcycle.2.1, hcycle.2.2.1, ?_⟩
  · rw [helem.2.2.1]
    congr 1
    norm_num
  · rw [hcycle.1]
    congr 1
    norm_num
  · rw [hcycle.2.2.2]
    congr 1
    norm_num
#print axioms pauli_xz_commutator_cycle_consumer

/-- Explicit numerical values and two-sided rational MPF profile bounds at `a = 1, ω = 2, z = 1`. -/
theorem numeric_mpf_profile_consumer (m : ℕ) (hm : 1 ≤ m) :
    pauliProfileBase 1 2 1 = 20 ∧
    pauliProfileOddFactor 1 2 1 = 12 / 5 ∧
    mpfLeadingPolynomial 1 1 2 1 = 48 ∧
    mpfLeadingPolynomial m 1 2 1 ≤ mpfRationalProfile m 1 2 (1 / 10) 1 ∧
    mpfRationalProfile m 1 2 (1 / 10) 1 ≤
      mpfProfileConstant m (1 / 2) * mpfLeadingPolynomial m 1 2 1 := by
  have hB : pauliProfileBase 1 2 1 = 20 := by
    norm_num [pauliProfileBase]
  have hD : pauliProfileOddFactor 1 2 1 = 12 / 5 := by
    norm_num [pauliProfileOddFactor]
  have hP1 : mpfLeadingPolynomial 1 1 2 1 = 48 := by
    norm_num [mpfLeadingPolynomial, pauliProfileBase, pauliProfileOddFactor]
  have hbounds := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).1
    m hm 1 2 1 (1 / 10) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [pauliProfileBase])
  exact ⟨hB, hD, hP1, hbounds.1, hbounds.2⟩
#print axioms numeric_mpf_profile_consumer

/-- Concrete non-contractivity Gram check on Pauli X and Z: `Cᴴ C = (17 / 9) • 1`. -/
theorem pauli_xz_fourth_order_mpf_gram_consumer :
    (rawFourthOrderMPFMatrix PauliX PauliZ)ᴴ * rawFourthOrderMPFMatrix PauliX PauliZ =
      ((17 / 9 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  exact anticommuting_fourth_order_mpf_gram PauliX PauliZ
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
#print axioms pauli_xz_fourth_order_mpf_gram_consumer

/-- Concrete Apel–Berntson boundary identity, moment envelopes, and weak-coupling barrier check. -/
theorem apel_berntson_and_barrier_numeric_consumer (x : ℝ) :
    apelBerntsonBoundaryDensity (9 / 8) (9 / 16) x * (1 + x ^ 2) = 2 / Real.pi ∧
    0 < apelBerntsonMomentLowerEnvelope (9 / 8) (9 / 16) 10 4 ∧
    apelBerntsonMomentLowerEnvelope (9 / 8) (9 / 16) 10 4 ≤
      apelBerntsonMomentUpperEnvelope (9 / 8) (9 / 16) 10 4 := by
  have hab := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.1
    (9 / 8) (9 / 16) 10 x 4 (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, hab.2.1, hab.2.2⟩
  rw [hab.1]
  field_simp [Real.pi_pos.ne']
  ring
#print axioms apel_berntson_and_barrier_numeric_consumer

/-- Concrete Regime B Pareto reversal check: at intermediate order, a moment-damped kernel
achieves strictly lower `jointCommutatorCost` than a heavy-tailed boundary-optimal kernel. -/
theorem regime_b_pareto_reversal_numeric_consumer :
    jointCommutatorCost 2 3 1 (1 / 2) 1 4 10 <
      jointCommutatorCost (9 / 8) 3 1 (1 / 2) 1 16 40 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.1
    (9 / 8) 16 3 1 (1 / 2) 1 40 2 4 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms regime_b_pareto_reversal_numeric_consumer

/-- Concrete quadrature-to-continuous moment transfer and commutator load consumer. -/
theorem quadrature_moment_transfer_numeric_consumer :
    discreteAbsoluteMoment (fun _ : Unit => (2 : ℂ)) (fun _ : Unit => (-3 : ℝ)) 2 ≤
      (∑ _ : Unit, ‖(2 : ℂ)‖) * (3 : ℝ) ^ 2 ∧
    (∑ _ : Unit, ‖(2 : ℂ)‖ * (10 : ℝ)) ≤
      (2 + 1 / 2) * 1 + 1 * (18 + 1) := by
  have htrans := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    Unit (fun _ => (2 : ℂ)) (fun _ => (-3 : ℝ)) (fun _ => (10 : ℝ))
    1 1 3 2 (1 / 2) 18 1 2
    (by norm_num) (by norm_num)
    (fun _ => by norm_num)
    (fun _ => by norm_num)
    (by norm_num [Fintype.sum_unique])
    (by norm_num [discreteAbsoluteMoment, Fintype.sum_unique])
  exact ⟨htrans.1, htrans.2.2.1⟩
#print axioms quadrature_moment_transfer_numeric_consumer

/-- Concrete adaptive-order Regime A lock restoration check at `p = 2, R = 4`. -/
theorem adaptive_order_lock_numeric_consumer :
    (1 : ℝ) ≤ (2 / 1) * 1 * 4 ∧
    jointCommutatorCost 1 3 1 1 1 4 1 = 3 * 1 * ((2 / 1) * 1) * (1 * 4) ∧
    jointCommutatorCost 1 3 1 1 1 4 1 ≤ 3 * 1 * ((2 / 1) * 1) * ((1 + 1 / 2) * 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have henv_nonneg : 0 ≤ apelBerntsonMomentUpperEnvelope 1 (1 / Real.pi) 4 2 := by
    unfold apelBerntsonMomentUpperEnvelope
    positivity
  have hdiv : 2 * 1 * 1 / (Real.pi * (1 / Real.pi) * ((2 : ℝ) - 1) * 1) = 2 := by
    rw [mul_one_div_cancel hpi.ne']
    norm_num
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 (1 / Real.pi) 4 3 1 1 1 1 1 (1 / 2) 1 1 2
    (by decide)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)
    (by linarith)
#print axioms adaptive_order_lock_numeric_consumer

/-- Concrete four-channel LCHS+MPF operator error and output-state norm consumer. -/
theorem four_channel_lchs_mpf_numeric_consumer :
    ‖(∑ _ : Unit, (1 : ℂ) • (1 : Matrix Bool Bool ℂ) ^ 1) - (1 : Matrix Bool Bool ℂ)‖ ≤
      1 / 10 + 1 / 10 +
        6 * 1 * 1 ^ (1 + 1) * (∑ _ : Unit, ‖(1 : ℂ)‖ * (1 : ℝ)) / ((1 : ℕ) : ℝ) ^ 1 +
        6 * ((1 : ℕ) : ℝ) * (∑ _ : Unit, ‖(1 : ℂ)‖) * 0 ∧
    (0 : ℝ) - (1 / 10 + 1 / 10 +
        6 * 1 * 1 ^ (1 + 1) * (∑ _ : Unit, ‖(1 : ℂ)‖ * (1 : ℝ)) / ((1 : ℕ) : ℝ) ^ 1 +
        6 * ((1 : ℕ) : ℝ) * (∑ _ : Unit, ‖(1 : ℂ)‖) * 0) ≤
      ‖toEuclidean_fromVec
        ((∑ _ : Unit, (1 : ℂ) • (1 : Matrix Bool Bool ℂ) ^ 1) *ᵥ (0 : QState Bool))‖ := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.1
    Bool Unit
    (fun _ => (1 : ℂ))
    (fun _ => (1 : Matrix Bool Bool ℂ))
    (fun _ => (1 : Matrix Bool Bool ℂ))
    (fun _ => (1 : Matrix Bool Bool ℂ))
    (fun _ => (1 : ℝ))
    (1 : Matrix Bool Bool ℂ) (1 : Matrix Bool Bool ℂ) (0 : QState Bool)
    1 1 0 (1 / 10) (1 / 10) 0 1 1
    (by decide)
    (fun _ => l2_norm_one_le)
    (fun _ => l2_norm_one_le)
    (fun _ => by simp)
    (fun _ => by simp)
    (by simp)
    (by simp)
    (by change ‖(0 : EuclideanSpace ℂ Bool)‖ ≤ 1; simp)
    (norm_nonneg _)
#print axioms four_channel_lchs_mpf_numeric_consumer

/-- Concrete MPF vs fractal Suzuki–Trotter stage-cost separation check at `m = 3`. -/
theorem mpf_vs_suzuki_numeric_consumer :
    2 * (3 : ℝ) < 2 * (5 : ℝ) ^ (3 - 1) ∧
    jointCommutatorCost 1 (2 * (3 : ℝ)) 1 (1 / 2) 1 4 2 <
      jointCommutatorCost 1 (2 * (5 : ℝ) ^ (3 - 1)) 1 (1 / 2) 1 4 2 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 1 (1 / 2) 1 4 2 3
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms mpf_vs_suzuki_numeric_consumer

/-- Concrete second-order normal-form coercivity and cubic-time survival window check. -/
theorem normal_form_coercivity_and_survival_numeric_consumer :
    (1 : ℝ) * 2 * 2 * 1 ^ 2 ≤ (∑ _ : Bool, (2 : ℝ) * 1 ^ 2) ∧
    (1 / 2 : ℝ) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    Bool (fun _ => (2 : ℝ)) 2 1 2 1 1 (1 / 2) (7 / 8) (1 / 2)
    (by norm_num)
    (by simp)
    (fun _ => by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num)
#print axioms normal_form_coercivity_and_survival_numeric_consumer

/-- Concrete global vs segmented LCHS cost dominance and `S^{-p}` refinement check at `S = 3, p = 2`. -/
theorem global_vs_segmented_lchs_numeric_consumer :
    (9 / 8 : ℝ) < (9 / 8 : ℝ) ^ 3 ∧
    (9 / 8 : ℝ) * 4 * ((3 : ℝ) * 10) < (9 / 8 : ℝ) ^ 3 * 4 * ((3 : ℝ) * 10) ∧
    (18 : ℝ) / ((3 : ℝ) * 10) ^ 2 = ((18 : ℝ) / 10 ^ 2) / (3 : ℝ) ^ 2 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (9 / 8) 4 10 18 3 2
    (by decide) (by norm_num) (by norm_num) (by norm_num)
#print axioms global_vs_segmented_lchs_numeric_consumer

/-- Concrete finite-moment kernel vs heavy-tailed boundary kernel advantage at `p = 4, R = 4`. -/
theorem finite_moment_kernel_advantage_numeric_consumer :
    (3 : ℝ) < (64 : ℝ) / 17 ∧
    (2 : ℝ) * 3 < 2 * ((64 : ℝ) / 17) := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 1 4 3 (64 / 17) 2 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms finite_moment_kernel_advantage_numeric_consumer

/-- Concrete supplied-input coupling exponent crossover check at `κ = 1 / 2` and `κ = 2 / 5`. -/
theorem coupling_exponent_crossover_numeric_consumer :
    max (0 : ℝ) (1 - 2 * (1 / 2 : ℝ)) = 0 ∧
    max (0 : ℝ) (1 - 2 * (1 / 2 : ℝ)) < (1 - (1 / 2 : ℝ)) / 3 ∧
    (1 - (2 / 5 : ℝ)) / 3 = 1 / 5 ∧
    max (0 : ℝ) (1 - 2 * (2 / 5 : ℝ)) = 1 / 5 := by
  have hcross := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 2)
  have hhalf := hcross.1 ⟨by norm_num, by norm_num⟩
  exact ⟨hhalf.1, hhalf.2, hcross.2.2.2.1, hcross.2.2.2.2⟩
#print axioms coupling_exponent_crossover_numeric_consumer

/-- Concrete interaction-picture drift absorption vs direct-LCHS disk floor check. -/
theorem ip_drift_absorption_numeric_consumer :
    jointCommutatorCost (9 / 8) 4 1 (1 / 2) 1 1 2 =
      (9 / 8 : ℝ) * 4 * 1 * ((2 / (1 / 2 : ℝ)) * 1) ∧
    jointCommutatorCost (9 / 8) 4 1 (1 / 2) 1 1 2 <
      jointCommutatorCost (9 / 8) 4 1 (1 / 2) 10 8 50 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (9 / 8) 4 1 (1 / 2) 10 8 1 50 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ip_drift_absorption_numeric_consumer

/-- Concrete normal-form Young coercivity and conditional cubic-remainder decay check. -/
theorem normal_form_young_coercivity_numeric_consumer :
    (1 / 2 : ℝ) ^ 2 * 2 * 3 * 1 ≤
      1 * (1 : ℝ) ^ 2 + (2 ^ 2 / (4 * (1 : ℝ))) * 3 ^ 2 * (1 / 2 : ℝ) ^ 4 ∧
    ((4 : ℝ) / 2) * 9 * (1 / 2 : ℝ) ^ 2 + 2 * 1 * 1 ≤
      4 * 1 * 1 + (9 * 4 - 4 * 1 * 1) * (1 / 2 : ℝ) ^ 2 -
        (1 * 1 + (2 ^ 2 / (4 * (1 : ℝ))) * 9 * (1 / 2 : ℝ) ^ 4) ∧
    ((4 : ℝ) / 4) * 9 * (1 / 2 : ℝ) ^ 2 + 2 * 1 * 1 ≤
      ((4 : ℝ) / 2) * 9 * (1 / 2 : ℝ) ^ 2 + 2 * 1 * 1 - 2 * 9 * (1 / 2 : ℝ) ^ 3 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 4 2 9 1 (1 / 2) 2 3 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
#print axioms normal_form_young_coercivity_numeric_consumer

/-- Concrete right-logarithmic dyadic majorant and filter-flow norm bound check. -/
theorem right_logarithmic_filter_flow_numeric_consumer :
    (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ∧
    ((Nat.factorial 2 : ℝ) * 3 * (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ (2 + 1) ≤
      2 ^ (2 + 1) * (Nat.factorial 2 : ℝ) * 3 * (1 / 2 : ℝ) ^ 2 ∧
    (5 : ℝ) ≤ 3 + (1 / 2) * 2 + (1 / 12) * 12 ∧
    (1 / 12 : ℝ) * 12 ≤ 12 := by
  have hmaj := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 (1 / 2) (1 / 2) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hflow := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    5 3 2 12 1
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hmaj.1, hmaj.2, hflow.1, hflow.2⟩
#print axioms right_logarithmic_filter_flow_numeric_consumer

/-- Concrete fractal Suzuki–Trotter total-variation recurrence and envelope check at `j = 2, s = 2`. -/
theorem suzuki_variation_envelope_numeric_consumer :
    (5 * (2 * (2 : ℝ) - 1) + 2) / (3 * (2 * (2 : ℝ) - 1) - 2) ≤ (5 / 3 : ℝ) * (((2 : ℝ) + 1) / (2 : ℝ)) ∧
    suzukiVariationEnvelope 3 = ((5 / 3 : ℝ) * (((2 : ℝ) + 2) / ((2 : ℝ) + 1))) * suzukiVariationEnvelope 2 ∧
    1 ≤ suzukiVariationEnvelope 2 := by
  have hsuz := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 2 (by decide) (by decide)
  dsimp only at hsuz
  exact ⟨hsuz.2.2.1, hsuz.2.2.2.1, hsuz.2.2.2.2⟩
#print axioms suzuki_variation_envelope_numeric_consumer

/-- Concrete geometric patching increment tail and patched vs global barrier crossover check. -/
theorem geometric_patching_and_crossover_numeric_consumer :
    (2 * 1 * (2 * 1 * 1 * (1 / 8 : ℝ)) ^ 2) / (1 - 2 * 1 * 1 * (1 / 8 : ℝ)) ≤
      (8 / 3 : ℝ) * 1 * (1 / 4 : ℝ) ^ 2 ∧
    (1 : ℝ) * ((1 / 4 : ℝ) ^ 2 / (3 * 1)) + (3 / 32 : ℝ) * 1 ≤ (17 / 96 : ℝ) * 1 ∧
    (2 : ℝ) ^ 3 < (4 : ℝ) ^ 3 ∧
    (2 : ℝ) < 4 := by
  have hpatch := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 (1 / 8) 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hcross := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 4 1 1 1 3 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpatch.1, hpatch.2.2.1, hcross.1, hcross.2⟩
#print axioms geometric_patching_and_crossover_numeric_consumer

/-- Concrete IP star spatial cutoff and cut-smoothing Taylor OAA segment numeric consumer. -/
theorem ip_star_and_cut_smoothing_numeric_consumer :
    (2 * ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) * 1 * (1 / 4 : ℝ) ^ (2 + 1)) / (1 - (1 / 4 : ℝ)) ≤ 1 / 12 ∧
    (4 : ℝ) ^ 3 * (1 + (1 : ℝ)) * (1 / 2 : ℝ) ^ (2 * 3 + 5) = (1 + (1 : ℝ)) * (1 / 2 : ℝ) ^ 5 ∧
    (4 : ℝ) ^ 3 * (1 + (1 : ℝ)) * (1 / 2 : ℝ) ^ (2 * 3 + 5) ≤ 1 / 16 ∧
    12 * ((1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ 7 ≤ (3 / 32 : ℝ) * 1 := by
  have hip := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 1 2 (1 / 2) 1 1 (1 / 4) (3 / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hcut := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 5 7 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨hip.2.1, hcut.1, hcut.2.1, hcut.2.2.1⟩
#print axioms ip_star_and_cut_smoothing_numeric_consumer

/-- Concrete Volterra trajectory observability transfer and quadratic-loss sharpness check. -/
theorem volterra_observability_numeric_consumer :
    2 * (1 : ℝ) / (1 + 2 * 1 + (2 * (1 : ℝ)) ^ 2 / 2) ≤ 2 ∧
    2 * (1 : ℝ) ≤ (1 + 2 * 1 + (2 * (1 : ℝ)) ^ 2 / 2) * 2 ∧
    (1 : ℝ) * 1 / 2 ^ 2 < 1 * 1 / (1 + (2 : ℝ)) := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 2 1 2 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms volterra_observability_numeric_consumer

/-- Concrete coloring low-excitation error budget and Gaussian dark-ratio filter check. -/
theorem coloring_and_gaussian_dark_ratio_numeric_consumer :
    (1 / 2 : ℝ) ≤ 1 - 4 * (1 / 4 : ℝ) ^ 2 * 1 ^ 2 / 2 ∧
    8 * ((1 / 128 : ℝ) + 1 / 128 + 1 / 128) ≤ (3 / 16 : ℝ) * 1 ∧
    (1 / 4 : ℝ) ≤ (1 : ℝ) / 2 ∧
    (1 / 16 : ℝ) ≤ ((1 : ℝ) / 2) ^ 2 := by
  have hcol := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    4 (1 / 4) 1 1 (1 / 128) (1 / 128) (1 / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdark := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 65536) 1
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcol.1, hcol.2.2.1, hdark.2.2.2.1, hdark.2.2.2.2.2⟩
#print axioms coloring_and_gaussian_dark_ratio_numeric_consumer

/-- Concrete Gaussian polar-frame bulk perturbation and rescaled operator block check. -/
theorem gaussian_operator_block_numeric_consumer :
    75 * (1 / 16384 : ℝ) * (1 + 2240 * (1 / 16384 : ℝ)) ^ 2 +
      8 * (2240 * (1 / 16384 : ℝ)) ^ 2 < 1 / 4 ∧
    (1 / 2 : ℝ) / 32 ≤ (3 / 4 : ℝ) / (32 * (1 / 2 : ℝ)) ∧
    (1 / 2 : ℝ) / 64 ≤ (3 / 4 : ℝ) / (32 * (1 / 2 : ℝ)) - (1 / 128 : ℝ) := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 16384) (1 / 2) (1 / 2) (1 / 128) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
#print axioms gaussian_operator_block_numeric_consumer

/-- Concrete Schur memory rational window and positive-edge dissipation non-monotonicity check. -/
theorem schur_memory_and_nonmonotonicity_numeric_consumer :
    (1 * (2 : ℝ) ^ 3) / 12 ≤ (1 * (2 : ℝ) ^ 3) / (6 * (1 + (1 * (2 : ℝ) / 2) ^ 2)) ∧
    (2 : ℝ) / (3 * 1) ≤ (1 * (2 : ℝ) ^ 3) / (6 * (1 + (1 * (2 : ℝ) / 2) ^ 2)) ∧
    (0 : ℝ) < 0 + 1 / 2 ∧
    (2 : ℝ) ^ 2 / (1 + 1) < (2 : ℝ) ^ 2 / 1 := by
  have hschur := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 2 (by norm_num) (by norm_num)
  have hnonmono := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    0 (1 / 2) 2 1 1 (rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hschur.2.2.1 (by norm_num), hschur.2.2.2 (by norm_num), hnonmono.1, hnonmono.2.1⟩
#print axioms schur_memory_and_nonmonotonicity_numeric_consumer

/-- Concrete open-path Schwarz contraction and window threshold crossover check. -/
theorem open_path_schwarz_and_window_numeric_consumer :
    ((1 : ℝ) / 2) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 ∧
    (1 / 2 : ℝ) ^ (3 + 1) ≤ (1 / 2 : ℝ) ^ 3 ∧
    0 < 1 - 2 * (1 / 4 : ℝ) ∧
    (1 - 2 * (1 / 4 : ℝ)) - 3 * ((1 - 2 * (1 / 4 : ℝ)) / 3) = 0 := by
  have hwin := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 (1 / 2) 2 (1 / 4) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hwin.1, hwin.2.2.1, hwin.2.2.2.1 (by norm_num), hwin.2.2.2.2.2⟩
#print axioms open_path_schwarz_and_window_numeric_consumer

/-- Concrete tensor-copy local amplification telescoping and overlapping-local transport check. -/
theorem tensor_copy_and_local_transport_numeric_consumer :
    (5 / 3 : ℝ) < (5 / 3 : ℝ) ^ 3 ∧
    (17 / 9 : ℝ) < (17 / 9 : ℝ) ^ 3 ∧
    (1 / 30 : ℝ) ≤ (1 / 10 : ℝ) / (3 : ℝ) ∧
    (2 * (2 : ℝ) * 1 * (1 / 8 : ℝ)) ^ 2 < (2 * (10 : ℝ) * 1 * (1 / 8 : ℝ)) ^ 2 ∧
    ((2 : ℝ) / 10) ^ 2 ≤ (2 : ℝ) / 10 := by
  have hten := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 (1 / 30) (1 / 10) (by decide) (by norm_num) (by norm_num)
  have hloc := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 10 1 (1 / 8) 2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hten.1, hten.2.1, hten.2.2.2, hloc.1, hloc.2.1⟩
#print axioms tensor_copy_and_local_transport_numeric_consumer

/-- Concrete table-free dyadic threshold outer weight quantization check. -/
theorem dyadic_threshold_outer_weight_numeric_consumer :
    (32 : ℝ) * (1 / 2 : ℝ) ^ 8 ≤ (2 : ℝ) * (1 / 4 : ℝ) / 2 ∧
    2 * ((32 : ℝ) * (1 / 2 : ℝ) ^ 8) / (2 : ℝ) ≤ 1 / 4 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    32 8 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
#print axioms dyadic_threshold_outer_weight_numeric_consumer

/-- Concrete real-axis double-commutator adaptive order and direct Pauli baseline check. -/
theorem real_axis_and_moment_comparison_numeric_consumer :
    4 * (1 : ℝ) * (2 * 3) * (1 + 2 * 2 * (3 : ℝ)) ^ (2 - 1) ≤
      2 * (1 : ℝ) * (1 + 2 * 2 * (3 : ℝ)) ^ 2 ∧
    (3 / 2 : ℝ) * 1 * (1 / 2 : ℝ) ^ 3 ≤ (3 / 4 : ℝ) * (1 / 4 : ℝ) ∧
    (1 / 64 : ℝ) < (1 / 8 - (2 * (1 / 4096 : ℝ) + 2 * 1 / 65536)) / 4 ∧
    (1 / 8 - (2 * (1 / 4096 : ℝ) + 2 * 1 / 65536)) / 4 ≤
      (1 / 8 - (2 * (1 / 4096 : ℝ) + 2 * 1 / 65536)) / 2 := by
  have hreal := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 2 3 (1 / 4) 2 3
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmom := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 (1 / 4096) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hreal.1, hreal.2.1, hmom.2.2.2.2.1, hmom.2.2.2.2.2⟩
#print axioms real_axis_and_moment_comparison_numeric_consumer

/-- Concrete certified MPF node-rounding perturbation and conditioning check at `m = 1`. -/
theorem certified_mpf_node_rounding_numeric_consumer :
    (1 : ℝ) / (1 / 4 : ℝ) - 1 / (1 / 4 + 1 / 1048576 : ℝ) ≤
      32 * ((1 : ℕ) : ℝ) ^ 2 * ((1 / 1048576 : ℝ) / ((1 : ℕ) : ℝ) ^ 3) ∧
    (2048 : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℝ) / (1 / 4 : ℝ) - 1 / (1 / 4 + 1 / 1048576 : ℝ)) ≤ 1 / 16 := by
  have hmpf := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 (1 / 4) (1 / 4 + 1 / 1048576) ((1 / 1048576 : ℝ) / ((1 : ℕ) : ℝ) ^ 3)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (rfl)
  exact ⟨hmpf.2.1, hmpf.2.2.1⟩
#print axioms certified_mpf_node_rounding_numeric_consumer

/-- Concrete hyperbolic/critical frontend and coherent multiblock attenuation check. -/
theorem hyperbolic_and_multiblock_attenuation_numeric_consumer :
    (4 : ℝ) ≤ 4 * 2 * (4 : ℝ) ^ 1 ∧
    (1 / 1024 : ℝ) < 1 / 8 ∧
    (7 / 8 : ℝ) < 1 - 1 / 1024 ∧
    (0 : ℝ) ≤ 1 - ((3 / 2 : ℝ) / 3) ^ 2 ∧
    1 - ((3 / 2 : ℝ) / 3) ^ 2 < 1 ∧
    4 * (2 : ℝ) * ((1 / 64 : ℝ) + 160 * 3 * (1 / 2 : ℝ) ^ 15) ≤ 1 / 2 := by
  have hhyp := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 4 (1 / 2) (1 / 1024) (1 - 1 / 1024) 1
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmb := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 (3 / 2) 3 (1 / 2) 2 (1 / 64) 15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hhyp.1, hhyp.2.2.1, hhyp.2.2.2.1, hmb.1, hmb.2.1, hmb.2.2.2⟩
#print axioms hyperbolic_and_multiblock_attenuation_numeric_consumer

/-- Concrete table-free arithmetic outer dyadic Cauchy proposal and block error check. -/
theorem arithmetic_outer_dyadic_cauchy_numeric_consumer :
    (3 : ℝ) / (3 ^ 2 + 2 ^ 2) ≤ 2 / 4 ∧
    (3 : ℝ) / (3 ^ 2 + (4 * (2 : ℝ) ^ 2) ^ 2) ≤ 1 / (4 * (4 : ℝ) ^ 2) ∧
    2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) / 64) +
      4 * 8 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (262144 * 8)) <
      (1 / 2 : ℝ) * (1 / 2 : ℝ) / 16 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 4 2 (1 / 2) (1 / 2) 8
    ((1 / 2 : ℝ) * (1 / 2 : ℝ) / 64)
    ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (262144 * 8)) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (rfl) (rfl)
#print axioms arithmetic_outer_dyadic_cauchy_numeric_consumer

/-- Concrete heterogeneous cubic AM-GM identity, positive Cauchy rule, and tapered/Gaussian compiler check. -/
theorem heterogeneous_and_tapered_compiler_numeric_consumer :
    27 * (2 : ℝ) * 1 ^ 2 ≤ (2 + 2 * (1 : ℝ)) ^ 3 ∧
    (10 : ℝ) / 20 ≤ 1 / 2 ∧
    (4 - 1 : ℝ) / (4 * ((2 : ℝ) - 1)) < 4 / 4 ∧
    (8 * (6 : ℝ)) < 24 * (6 : ℝ) ∧
    (15 / 512 : ℝ) * (1 / 2 : ℝ) ≤
      ((1 / 2 : ℝ) - (2 * ((1 : ℝ) * (1 / 2 : ℝ) / 64) +
        (1 : ℝ) * (1 / 2 : ℝ) / 64 + 8 * 1 * (1 / 2 : ℝ) / 2048)) / 32 := by
  have hhet := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 1 (1 / 2) 20 4 2
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htap := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    6 3 1 1 (1 / 2) 8 ((1 : ℝ) * (1 / 2 : ℝ) / 64)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rfl)
  exact ⟨hhet.2.1, hhet.2.2.1, hhet.2.2.2.1, htap.1, htap.2.2.2.2.2.2.2⟩
#print axioms heterogeneous_and_tapered_compiler_numeric_consumer

/-- Concrete rational Suzuki stage cancellation and graph-state compiler error budget check. -/
theorem suzuki_rational_stage_compiler_numeric_consumer :
    (4 : ℝ) * 5 * (((2 : ℝ) / 4) * 3 * (1 / (128 * (1 + (2 : ℝ)) * 5 * 3))) < 1 / 128 ∧
    4 * ((1 : ℝ) * (1 / 2 : ℝ) / 65536 + (1 : ℝ) * (1 / 2 : ℝ) / 65536 +
      ((1 : ℝ) * (1 / 2 : ℝ) / 65536) / 2 + (1 : ℝ) * (1 / 2 : ℝ) / 65536) / (1 / 2 : ℝ) <
      (1 : ℝ) / 4096 ∧
    (1 + ((1 : ℝ) * (1 / 2 : ℝ) / 65536 + (1 : ℝ) * (1 / 2 : ℝ) / 65536 +
      ((1 : ℝ) * (1 / 2 : ℝ) / 65536) / 2 + (1 : ℝ) * (1 / 2 : ℝ) / 65536)) / 32 < 1 / 16 := by
  have hsuz := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 4 5 3 1 (1 / (128 * (1 + (2 : ℝ)) * 5 * 3)) 1 (1 / 2) ((1 : ℝ) * (1 / 2 : ℝ) / 65536)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (rfl)
  dsimp only at hsuz
  rw [hsuz.1]
  exact ⟨hsuz.2.2.1, hsuz.2.2.2.2.2.1, hsuz.2.2.2.2.2.2.2⟩
#print axioms suzuki_rational_stage_compiler_numeric_consumer

/-- Concrete preparation-query two-sided conditioning and Pauli three-phase regime check. -/
theorem preparation_query_and_phase_regime_numeric_consumer :
    (0 : ℝ) < ((1 / 2 : ℝ) ^ 2 * (1 - (1 / 4 : ℝ)) ^ 2 / 12) * 4 ∧
    ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 4 : ℝ)) ^ 2 / 12) * 4 ≤ 12 * 4 ∧
    4 * ((6 : ℝ) + 1) ≤ 12 * 4 ∧
    1 + 2 * (3 : ℝ) + 2 * (3 : ℝ) ^ 2 ≤ (1 + 2 * (3 : ℝ)) ^ 2 ∧
    (5 : ℝ) - 3 = (4 : ℝ) ^ 2 / (5 + 3) ∧
    (1 : ℝ) < 5 / 3 := by
  have hq := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    4 (1 / 2) (1 / 4) (1 / 2) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hph := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 2 2 3 5 3 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hq.1, hq.2.2.1, hq.2.2.2.1, hph.2.2.2.1, hph.2.2.2.2.1, hph.2.2.2.2.2.2⟩
#print axioms preparation_query_and_phase_regime_numeric_consumer

/-- Concrete positive-scale LCU invariance and universal single-copy ray-fidelity optimum check. -/
theorem scale_invariance_and_single_copy_numeric_consumer :
    ((3 : ℝ) * 2) ^ 2 / ((3 : ℝ) * 5) ^ 2 = (2 : ℝ) ^ 2 / (5 : ℝ) ^ 2 ∧
    0 < ((2 : ℝ) / 5) ^ 2 ∧
    ((2 : ℝ) / 5) ^ 2 ≤ 1 ∧
    ((5 : ℝ) / 2) ^ 2 * ((2 : ℝ) / 5) ^ 2 = 1 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 5 2 2 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms scale_invariance_and_single_copy_numeric_consumer

/-- Concrete untouched-spectator minimax filter identity, dark Pythagorean sandwich, and critical-window bridge check. -/
theorem spectator_minimax_and_critical_window_numeric_consumer :
    (((3 : ℝ) ^ 2 - 1) * (1 / 4 : ℝ) * (1 - (1 / 4 : ℝ))) /
      (1 + ((3 : ℝ) ^ 2 - 1) * (1 / 4 : ℝ)) ≤ (3 - 1 : ℝ) / (3 + 1) ∧
    (1 : ℝ) / (3 + 1) < 1 / 2 ∧
    (2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 + (3 : ℝ) ^ 2 ∧
    (2 * (1 / 2 : ℝ)) / (5 - (1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) / 2 ∧
    1 / (2 * (2 : ℝ) ^ 2) ≤ 1 / (2 : ℝ) ^ 2 - (1 / 16 : ℝ) ∧
    2 * (1 / 16 : ℝ) * (2 : ℝ) ^ 2 ≤ 1 := by
  have hspec := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 (1 / 4) (1 / 2) 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcrit := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 2) 2 (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2, hcrit.2.2.2.1, hcrit.2.2.2.2.2.1, hcrit.2.2.2.2.2.2⟩
#print axioms spectator_minimax_and_critical_window_numeric_consumer

/-- Concrete coarse-step Trotter resonance defect, rational Cayley unitarity, and local gate count check. -/
theorem coarse_trotter_and_cayley_gate_numeric_consumer :
    (0 : ℝ) < 1 - (1 / 4 : ℝ) ∧
    (1 : ℝ) < 1 / (1 / 4 : ℝ) ∧
    ((1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2)) ^ 2 +
      ((2 * (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ) ^ 2)) ^ 2 = 1 ∧
    8 * (3 : ℝ) * 4 ≤ 36 * (2 : ℝ) ^ 2 ∧
    2 * (4 + 2) + 30 * ((4 + 2) - 1) + 1 ≤ 34 * 4 + 72 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 2) 2 4 3 (1 / 4) 4
    (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms coarse_trotter_and_cayley_gate_numeric_consumer

/-- Concrete dyadic squaring recurrence, integer Cayley block budget, and compiled trial density check. -/
theorem dyadic_squaring_and_compiled_trial_numeric_consumer :
    1 + (16 / 15 : ℝ) * ((2 : ℝ) - 1) ≤ 2 * (2 : ℝ) - 1 ∧
    3 * (4 : ℝ) + 2 ≤ 4 * (4 : ℝ) ∧
    ((4 + (2 : ℝ)) ^ 2 + (3 : ℝ) ^ 2) ≤ 5 * (4 : ℝ) ^ 2 ∧
    (1 / 2 : ℝ) / (8 * 3) + 128 * 2 * ((1 / 2 : ℝ) / (1024 * 3 * (3 + 1))) ≤ (1 / 2 : ℝ) / (4 * 3) ∧
    (117 / 4 : ℝ) * (2 : ℝ) ^ 2 < 36 * (2 : ℝ) ^ 2 ∧
    (15 / 128 : ℝ) ≤ 1 / 8 - (1 / 2 : ℝ) / 128 ∧
    (5 / 8 : ℝ) * (1 / 2 : ℝ) < (1 / 2 : ℝ) := by
  have hsq := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 3 2 (1 / 2) 4 4 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htr := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 (1 / 16) (1 / 2) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hsq.1, hsq.2.2.1, hsq.2.2.2.2.2.1, hsq.2.2.2.2.2.2, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2⟩
#print axioms dyadic_squaring_and_compiled_trial_numeric_consumer

/-- Concrete end-to-end expected vs per-attempt query and local gate accounting check. -/
theorem end_to_end_query_and_local_gate_numeric_consumer :
    8 * (((8 : ℝ) + 1) / 2) = 4 * ((8 : ℝ) + 1) ∧
    16 * (((8 : ℝ) + 1) / 2) = 8 * ((8 : ℝ) + 1) ∧
    2 * (8 : ℝ) - 1 < 2 * (8 : ℝ) ∧
    (2 * (3 : ℝ) + 1) * (2 * (4 : ℝ) + 5) + (3 : ℝ) * ((34 * (4 : ℝ) + 72) + 1) =
      (3 : ℝ) * (38 * (4 : ℝ) + 83) + 2 * (4 : ℝ) + 5 ∧
    (3 : ℝ) * (38 * (4 : ℝ) + 83) + 2 * (4 : ℝ) + 5 ≤ (8 : ℝ) * (38 * (4 : ℝ) + 83) ∧
    (8 : ℝ) * (38 * (4 : ℝ) + 83) < (8 : ℝ) * (38 * (4 : ℝ) + 83) + 3 * (4 : ℝ) + 5 := by
  exact (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    8 3 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms end_to_end_query_and_local_gate_numeric_consumer

/-- Concrete conditional READ padding, two-block decay witness, and Boolean Toffoli phase check. -/
theorem conditional_read_and_toffoli_phase_numeric_consumer :
    (3 / 2 : ℝ) + (1 / 2 : ℝ) + ((4 - (2 : ℝ)) / 2) + ((4 - (2 : ℝ)) / 2) = 4 ∧
    1 / (4 * (3 : ℝ) ^ 4) ≤ 1 / ((2 : ℝ) ^ 2 * (4 : ℝ) ^ 2) ∧
    (4 / 3 : ℝ) - (3 / 4 : ℝ) = 7 / 12 ∧
    (2 : ℝ) * (3 / 2 : ℝ) * (5 / 2 : ℝ) ≤ 6 * (2 : ℝ) ∧
    (1 : ℝ) + 1 + 1 - (1 + 1 - 2 * 1 * 1) - (1 + 1 - 2 * 1 * 1) - (1 + 1 - 2 * 1 * 1) +
      (1 + 1 + 1 - 2 * (1 * 1 + 1 * 1 + 1 * 1) + 4 * 1 * 1 * 1) = 4 * (1 : ℝ) * 1 * 1 ∧
    (2 : ℝ) * 7 ^ 8 < 8 ^ 8 ∧
    (2 : ℝ) * 15 ^ 16 < 16 ^ 16 := by
  have hread := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (3 / 2) (1 / 2) 2 4 3 (3 / 2) (5 / 2) 2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htof := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 1 1 8 3 4
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hread.2.2.2.2.1, hread.2.2.2.2.2.2.2.1, hread.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hread.2.2.2.2.2.2.2.2.2.2.2.2.2.2, htof.1, htof.2.2.2.2.2.2.2.2.2.1, htof.2.2.2.2.2.2.2.2.2.2⟩
#print axioms conditional_read_and_toffoli_phase_numeric_consumer

/-- Concrete two-oracle Markov truncation and explicit rational hard family at `t = 1` check. -/
theorem two_oracle_markov_and_rational_hard_family_numeric_consumer :
    (1 / 2 : ℝ) ^ 2 / (6 * (1 / 2 : ℝ)) ≤ 1 ∧
    (((3 / 4 : ℝ) ^ 2 * (1 - (1 / 3 : ℝ)) ^ 2 / 12) * 4) ≤ (1 / 2 : ℝ) ^ 2 / (6 * (1 / 2 : ℝ)) ∧
    (((2 : ℝ) ^ 2 + 1) / (2 * (2 : ℝ))) ^ 2 - (((2 : ℝ) ^ 2 - 1) / (2 * (2 : ℝ))) ^ 2 = 1 ∧
    (3 / 8 : ℝ) * 2 ≤ ((2 : ℝ) ^ 2 - 1) / (2 * (2 : ℝ)) ∧
    ((1 / 2 : ℝ) ^ 2 / 12) * ((9 / 64 : ℝ) * (2 : ℝ) ^ 2) = (3 * (1 / 2 : ℝ) ^ 2 / 256) * (2 : ℝ) ^ 2 := by
  have hmk := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 2) (1 / 2) 1 5 4 (3 / 4) (1 / 3) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hmk.2.2.1, hmk.2.2.2.1, hmk.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.2.2⟩
#print axioms two_oracle_markov_and_rational_hard_family_numeric_consumer

/-- Concrete cut-incidence 3-branch normalizer, 5-channel budget, and wedge singlet Jordan quartic check. -/
theorem cut_incidence_and_wedge_singlet_numeric_consumer :
    (2 : ℝ) / 5 + (2 : ℝ) / 5 + (1 - ((2 : ℝ) + 2) / 5) = 1 ∧
    (16 * ((1 : ℝ) * (1 / 2 : ℝ) / (2 ^ 18 : ℝ))) / (1 / 2 : ℝ) = (1 : ℝ) / (2 ^ 14 : ℝ) ∧
    (1 : ℝ) - (8 / 3 : ℝ) * (1 / 64 : ℝ) = 23 / 24 ∧
    ((2 : ℝ) ^ 2 - 2) ^ 2 - (1 / 4 : ℝ) * (2 : ℝ) ^ 2 = (2 : ℝ) ^ 2 * (2 - 1 / 2) * (2 - 3 / 2) ∧
    1 + (3 : ℝ) * 4 + (1 / 2 : ℝ) * (3 : ℝ) ^ 2 * (4 : ℝ) ^ 2 ≤ ((3 : ℝ) + 1) ^ 2 * (4 : ℝ) ^ 2 := by
  have hcut := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 2 5 1 (1 / 2) ((1 : ℝ) * (1 / 2 : ℝ) / (2 ^ 18 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (rfl)
  have hwedge := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 2) 2 3 4
    (by norm_num) (by norm_num)
  exact ⟨hcut.2.2.2.1, hcut.2.2.2.2.2.2.2.1, hwedge.2.1, hwedge.2.2.2.1, hwedge.2.2.2.2.2.1⟩
#print axioms cut_incidence_and_wedge_singlet_numeric_consumer

/-- Concrete divided-difference right-logarithmic flow and two-site resolvent pair-block check. -/
theorem divided_difference_and_pair_resolvent_numeric_consumer :
    2 * (2 : ℝ) * 3 + 2 * (2 : ℝ) * (-(1 / 2 : ℝ)) * (3 / (1 / 2 : ℝ)) = 0 ∧
    ((4 : ℝ) / ((3 : ℝ) - 1)) * (((5 : ℝ) - 1) / 2 + 3 * (((5 : ℝ) + 1) / 2)) =
      -((4 : ℝ) * (1 + 3) / (2 * (1 - 3))) * 5 + ((4 : ℝ) / 2) * 1 ∧
    4 * (2 : ℝ) ^ 2 * (2 / (1 / 2 : ℝ) ^ 2 + 3 / (1 / 2 : ℝ)) ≤ 20 * (2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2 := by
  have hdiv := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 (1 / 2) 3 4 3 5 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.2.2⟩
#print axioms divided_difference_and_pair_resolvent_numeric_consumer

/-- Concrete positive-quadrature double-angle radius and shifted-contour Gaussian / rational-arctan check. -/
theorem positive_quadrature_and_shifted_contour_numeric_consumer :
    3 * (1 - (3 / 4 : ℝ)) ≤ 1 - (2 * (3 / 4 : ℝ) ^ 2 - 1) ∧
    4 * (1 / 32 : ℝ) ≤ 1 / 8 ∧
    1 ^ 2 * (2 : ℝ) + 2 ^ 2 * (1 / 2 : ℝ) = 2 * 2 ^ (2 - 1) ∧
    8 * (6 : ℝ) * (4 * (3 : ℝ) ^ 2) ≤ (48 : ℝ) ^ 2 ∧
    (1 / 2 + (2 * (1 : ℝ) - 1) / ((1 : ℝ) + 2)) /
      (1 - (1 / 2) * ((2 * (1 : ℝ) - 1) / ((1 : ℝ) + 2))) = 1 := by
  have hpq := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (3 / 4) (3 / 4) (1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsh := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 1 6 48
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpq.2.2.1, hpq.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.1, hsh.2.2.1, hsh.2.2.2.2.2.1⟩
#print axioms positive_quadrature_and_shifted_contour_numeric_consumer

/-- Concrete two-node and three-node Lagrange moment and Pauli eigenvalue square check. -/
theorem independent_copy_lagrange_and_pauli_eigenvalue_numeric_consumer :
    (-(1 / 4 : ℝ) / ((1 : ℝ) - 1 / 4)) + (-(1 : ℝ) / ((1 / 4 : ℝ) - 1)) = 1 ∧
    (-(1 / 4 : ℝ) / ((1 : ℝ) - 1 / 4)) * 1 + (-(1 : ℝ) / ((1 / 4 : ℝ) - 1)) * (1 / 4 : ℝ) = 0 ∧
    (-(1 / 4 : ℝ) / ((1 : ℝ) - 1 / 4)) * (1 : ℝ) ^ 2 +
      (-(1 : ℝ) / ((1 / 4 : ℝ) - 1)) * (1 / 4 : ℝ) ^ 2 = -(1 : ℝ) * (1 / 4 : ℝ) ∧
    (1 / 24 : ℝ) * 1 ^ 3 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) ^ 3 + (81 / 40 : ℝ) * (1 / 9 : ℝ) ^ 3 = 1 / 36 ∧
    ((2 : ℝ) ^ 2 + 1 ^ 2) / 6 ^ 2 = 5 / 36 := by
  have hlag := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 (1 / 4) (by norm_num)
  exact ⟨hlag.1, hlag.2.1, hlag.2.2.1, hlag.2.2.2.2.2.2.2.2.2.1, hlag.2.2.2.2.2.2.2.2.2.2⟩
#print axioms independent_copy_lagrange_and_pauli_eigenvalue_numeric_consumer

/-- Concrete excitation-incidence sector normalizer and banded Cholesky / three-pole resolvent check. -/
theorem excitation_incidence_and_cholesky_qr_numeric_consumer :
    ((8 : ℝ) - 2) * (2 + 1) ≤ (8 : ℝ) * 3 ∧
    ((8 : ℝ) - 1) + 2 * ((8 : ℝ) - 2) + ((8 : ℝ) - 2) * ((8 : ℝ) - 3) = ((8 : ℝ) - 1) ^ 2 ∧
    (1 / 8 : ℝ) * (1 + 4 * (1 / 8 : ℝ)) ≤ (3 / 2 : ℝ) * (1 / 8 : ℝ) ∧
    (2 : ℝ) * (2 + 4) * (1 / 4 : ℝ) + (2 : ℝ) * (2 - 4) * (1 / 4 : ℝ) + ((2 : ℝ) ^ 2 - 16) * (1 / 2 : ℝ) =
      (2 : ℝ) ^ 2 + 4 * (2 : ℝ) * ((1 / 4 : ℝ) - 1 / 4) - 16 * (1 / 2 : ℝ) ∧
    (3 / 16 : ℝ) / (1 - 3 / 16) = 3 / 13 := by
  have hexc := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    8 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hchol := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 8) 2 (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hexc.2.1, hexc.2.2.2.1, hchol.2.1, hchol.2.2.2.2.2.1, hchol.2.2.2.2.2.2.2.1⟩
#print axioms excitation_incidence_and_cholesky_qr_numeric_consumer

/-- Concrete bipartite degree-square identity and three-vertex boundary-deletion infidelity check. -/
theorem bipartite_commutator_and_boundary_deletion_numeric_consumer :
    2 * 1 ^ 2 + ((3 : ℝ) - 2) * 2 ^ 2 = 2 * ((3 : ℝ) - 2) + 2 * ((3 : ℝ) - 1) ∧
    1 - (1 + (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 / 2 : ℝ) ^ 2)) =
      (1 - (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 / 2 : ℝ) ^ 2)) ∧
    0 < (1 - (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 / 2 : ℝ) ^ 2)) ∧
    1 - (1 + (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 / 2 : ℝ) ^ 2)) = 1 / 10 := by
  have hbip := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 (1 / 2)
    (by norm_num) (by norm_num)
  exact ⟨hbip.1, hbip.2.2.2.1, hbip.2.2.2.2.1, hbip.2.2.2.2.2.2.2⟩
#print axioms bipartite_commutator_and_boundary_deletion_numeric_consumer

/-- Concrete Strang Gram non-contraction, OAA Chebyshev Lipschitz, and Pauli Vandermonde profile check. -/
theorem strang_gram_and_vandermonde_profile_numeric_consumer :
    (17 / 9 : ℝ) - (8 / 9 : ℝ) * (3 / 5 : ℝ) = 1 + (4 / 9 : ℝ) * (2 - 2 * (3 / 5 : ℝ)) ∧
    (-21 / 125 : ℝ) ^ 2 + (-72 / 125 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    (1936 / 343 : ℝ) < 16 ∧
    1 / (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) ^ 2 = 1 / (1 - (1 / 4 : ℝ)) ^ 2 ∧
    4 * (1 / 64 : ℝ) * (1 ^ 2 + 1 ^ 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 := by
  have hstr := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (3 / 5) (1 / 16)
  have hvan := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    1 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hstr.2.2.2.1, hstr.2.2.2.2.1, hstr.2.2.2.2.2.2.2.2.2.1, hvan.2.2.2.2.2.1, hvan.2.2.2.2.2.2.2.2.2.1⟩
#print axioms strang_gram_and_vandermonde_profile_numeric_consumer

/-- Concrete global positive-barrier tail domination and matching-selector check. -/
theorem global_barrier_holder_selector_numeric_consumer :
    36 * (2 : ℝ) * 4 * (9 / 8 : ℝ) * ((1 / 2 : ℝ) / (128 * 2 * 4)) ≤
      72 * (2 : ℝ) * 4 * ((1 / 2 : ℝ) / (128 * 2 * 4)) ∧
    72 * (2 : ℝ) * 4 * ((1 / 2 : ℝ) / (128 * 2 * 4)) ≤ (9 / 16 : ℝ) * (1 / 2 : ℝ) ∧
    (9 / 16 : ℝ) * (1 / 2 : ℝ) < (1 / 2 : ℝ) ∧
    (3 : ℝ) ^ 2 / 2 ^ 3 ≤ 2 ∧
    (1 : ℝ) - (8 / 3 : ℝ) * (1 / 64 : ℝ) = 23 / 24 := by
  have hsel := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 2 4 (1 / 2) (9 / 8) ((1 / 2 : ℝ) / (128 * 2 * 4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hsel.1, hsel.2.1, hsel.2.2.1, hsel.2.2.2.2.2.2.2.1, hsel.2.2.2.2.2.2.2.2.2.2.2.1⟩
#print axioms global_barrier_holder_selector_numeric_consumer

/-- Concrete serial Hölder step schedule, polar-phase defect, and independent-copy OAA check. -/
theorem serial_holder_and_independent_copy_oaa_numeric_consumer :
    2 * (3 : ℝ) * 2 ≤ (3 : ℝ) ^ 2 / 2 + (2 : ℝ) ^ 2 * 2 ∧
    ((5 : ℝ) - 3) ^ 2 + (4 : ℝ) ^ 2 = 2 * (5 : ℝ) * (5 - 3) ∧
    1 / (2 / 3 : ℝ) + 4 / (4 / 3 : ℝ) = 9 / 2 ∧
    (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * (3 / 4 : ℝ) ≤ 1 ∧
    (3 / 8 : ℝ) < 113 / 256 ∧
    (8 : ℝ) * (1 / 2 : ℝ) ^ 5 = 1 / 4 := by
  have hser := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    3 2 2 4 5 3 4
    (by norm_num) (by norm_num) (by norm_num)
  have hcop := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (1 / 2) (3 / 4) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hser.2.1, hser.2.2.2.2.1, hser.2.2.2.2.2.1, hcop.1, hcop.2.2.2.2.2.2.2.1, hcop.2.2.2.2.2.2.2.2⟩
#print axioms serial_holder_and_independent_copy_oaa_numeric_consumer

/-- Concrete divided-difference tanh cancellation and hyperbolic double-angle / leakage Gram check. -/
theorem divided_difference_tanh_and_leakage_gram_numeric_consumer :
    (2 * (1 : ℝ) * (1 / 2 : ℝ) / (((2 : ℝ) - 1) * (2 + 1))) * (((2 : ℝ) - 1) ^ 2 / (1 / 2 : ℝ)) =
      2 * (1 : ℝ) * (((2 : ℝ) - 1) / (2 + 1)) ∧
    1 + 2 * (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 2 ∧
    ((5 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 2) ^ 2 - 1 = (2 * (3 / 4 : ℝ) * (5 / 4 : ℝ)) ^ 2 ∧
    (17 / 8 : ℝ) ^ 2 - 1 = (2 * (3 / 4 : ℝ) * (5 / 4 : ℝ)) ^ 2 := by
  have htanh := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 1 1 (1 / 2) (3 / 4) (5 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨htanh.1, htanh.2.1, htanh.2.2.1, htanh.2.2.2.2.2.1⟩
#print axioms divided_difference_tanh_and_leakage_gram_numeric_consumer

/-- Concrete positive Cauchy midpoint error and involutory SVD / Jordan condition growth check. -/
theorem positive_cauchy_midpoint_and_svd_dilation_numeric_consumer :
    (3 + (22 / 7 : ℝ) / 2) / 10 < 5 / 10 ∧
    1 < (22 / 7 : ℝ) - 5 / 10 ∧
    (22 / 7 : ℝ) + 5 / 10 < 4 ∧
    (3 / 5 : ℝ) * (3 / 5 : ℝ) + (4 / 5 : ℝ) * (4 / 5 : ℝ) = 1 ∧
    4 * ((4 : ℝ) + 1) ≤ 12 * 3 ∧
    (1 + (2 : ℝ)) ^ 2 ≤ 2 * (1 + (2 : ℝ) ^ 2) := by
  have hcau := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    10 2 1 (22 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsvd := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (3 / 5) (4 / 5) 3 4 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcau.1, hcau.2.2.1, hcau.2.2.2.1, hsvd.1, hsvd.2.2.1, hsvd.2.2.2.1⟩
#print axioms positive_cauchy_midpoint_and_svd_dilation_numeric_consumer

/-- Concrete positive-discriminant quadratic dominance and rational hard-family spectral sandwich check. -/
theorem entire_wronskian_horner_and_family_witness_numeric_consumer :
    2 * (1 + (3 / 4 : ℝ) ^ 2) < ((3 / 2 : ℝ) * (5 / 4 : ℝ) + (1 / 2 : ℝ) * (3 / 4 : ℝ)) ^ 2 ∧
    (((2 : ℝ) + 1 / 2) / 2) ^ 2 - (((2 : ℝ) - 1 / 2) / 2) ^ 2 = 1 ∧
    (25 / 64 : ℝ) * (2 : ℝ) ^ 2 ≤ (((2 : ℝ) - 1 / 2) * (5 / 6 : ℝ)) ^ 2 ∧
    (((2 : ℝ) - 1 / 2) * (5 / 6 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
  have hwron := (show G15_JointRate from joint_kernel_quadrature_inner_comparison).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (3 / 4) (5 / 4) 2 (5 / 6)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hwron.2.1, hwron.2.2.1, hwron.2.2.2.2.2.2.2.1, hwron.2.2.2.2.2.2.2.2.1⟩
#print axioms entire_wronskian_horner_and_family_witness_numeric_consumer

end Qatlib.Tests.LCHSJointRateComparison
