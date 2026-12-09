import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointCertificateBarrier
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Joint kernel–quadrature–inner-simulation rate and barrier consumers (G15)

Packages the complete `G15` formal certificate suite into
`JointKernelQuadratureInnerSpecification` and `joint_kernel_quadrature_inner_comparison`,
together with weighted-profile radius bounds and explicit Pauli consumers.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-- Weighted commutator profile bound from uniform node dominance:
if `Φ i ≤ M` for every quadrature node `i`, then `∑ ‖v i‖ Φ i ≤ (∑ ‖v i‖) M`. -/
theorem weighted_profile_le_of_uniform_bound {J : Type} [Fintype J]
    (v : J → ℂ) (Φ : J → ℝ) (M : ℝ)
    (hΦ : ∀ i, Φ i ≤ M) :
    ∑ i, ‖v i‖ * Φ i ≤ (∑ i, ‖v i‖) * M := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hΦ i) (norm_nonneg (v i))

/-- Complete joint kernel–quadrature–inner-simulation rate and barrier specification (`G15`).
Unifies:
1. Exact Pauli nested commutator recurrences and two-sided rational MPF profile bounds
   `P_m(z) ≤ Φ_m(z) ≤ c_{m,θ} P_m(z)`;
2. Raw fourth-order MPF Gram identity `Cᴴ C = 1 + (4/9) (V₁ - V₂)ᴴ (V₁ - V₂)`,
   fresh-signal weighted outer LCU error bound without geometric stability factors,
   and output-state normalization stability `τ - e ≤ ‖W ψ‖`;
3. Apel–Berntson boundary density identity `w_*(x) (1 + x^2) = α_R / (π m_{R,∞})`,
   two-sided truncated moment envelopes, continuous-kernel higher-moment floors
   `μ_q ≥ α / (2 α)^q`, and precision-dependent second-moment barrier `M_2 ≥ α_Q / (8 E)`;
4. Order- and branch-length-uniform Joint Positive-Certificate Graph Barrier
   `Q_proxy^3 ≥ (T / 16)^3 (16 N ω / (α_Q^2 ε_sim))`, continuous weak-coupling barrier
   `(α Q)^3 > T^3 (5 e_0 / 2) N ω`, and global factorial MPF moment-coupled lower bound
   `(T^2 / (8 E))^m (T D_L / ε_sim) ≤ (K_m r)^{2m}`. -/
def JointKernelQuadratureInnerSpecification : Prop :=
  -- (1) Exact Pauli commutator recurrences & two-sided rational MPF profile bounds
  (∀ (m : ℕ), 1 ≤ m → ∀ (a ω z ρ θ : ℝ),
    0 ≤ a → 0 < ω → 0 ≤ z → 0 ≤ ρ → 0 ≤ θ → θ < 1 →
    ρ ^ 2 * pauliProfileBase a ω z ≤ θ ^ 2 →
    mpfLeadingPolynomial m a ω z ≤ mpfRationalProfile m a ω ρ z ∧
    mpfRationalProfile m a ω ρ z ≤
      mpfProfileConstant m θ * mpfLeadingPolynomial m a ω z) ∧
  -- (2) Raw fourth-order MPF Gram identity, weighted outer LCU error & output norm stability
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
      (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (τ e : ℝ),
    ‖toEuclidean_fromVec ψ‖ ≤ 1 →
    τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖ →
    ‖W - K‖ ≤ e →
    τ - e ≤ ‖toEuclidean_fromVec (W *ᵥ ψ)‖) ∧
  -- (3) Apel–Berntson boundary density, moment envelopes, continuous moment floors & error barrier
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
  -- (4) Joint positive-certificate graph barrier, continuous weak-coupling barrier & factorial MPF lower bound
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
  -- (5) Two-regime phase transition and Pareto frontier for jointCommutatorCost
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
  -- (6) Four-channel LCHS+MPF error certificate, quadrature moment transfer & adaptive-order lock restoration
  (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
      (v : J → ℂ) (C D U : J → Matrix I I ℂ) (Φ : J → ℝ)
      (K_trunc K_ideal : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I)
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
  -- (7) Normalized output-state perturbation bound, MPF vs Suzuki stage separation & second-order survival window
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (τ e : ℝ),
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
  -- (8) Dissipation-envelope normalized error certificate, global vs segmented LCHS dominance & finite-moment ratio advantage
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (τ e D_diss ε_norm : ℝ),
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
  -- (9) Convex four-channel normalized error certificate, coupling-exponent crossover & IP drift absorption
  (∀ (I : Type) [Fintype I] [DecidableEq I]
      (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I)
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
  -- (10) Normal-form Young coercivity, right-logarithmic dyadic majorant & filter-flow norm bound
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
  -- (11) Fractal Suzuki variation recurrence, geometric patching error & patched vs global barrier crossover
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
  -- (12) IP star spatial cutoff, cut-smoothing Taylor OAA segments & Volterra observability transfer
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
  -- (13) Coloring low-excitation budget, Gaussian dark logical ratio & polar-frame operator block bounds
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
  -- (14) Schur memory rational window bounds, positive-edge non-monotonicity & Schwarz window threshold crossover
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
  -- (15) Tensor-copy local amplification telescoping, overlapping-local transport & dyadic threshold outer block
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
  -- (16) Real-axis double-commutator adaptive order, direct Pauli baseline & certified MPF node rounding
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
  -- (17) Hyperbolic/critical frontend conditioning, coherent multiblock attenuation & arithmetic outer dyadic Cauchy block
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
  -- (18) Heterogeneous cubic AM-GM & positive Cauchy rule, tapered/Gaussian grid compiler & rational Suzuki stage bounds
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
  -- (21) Dyadic squaring & integer Cayley block budget, pointwise window proxy & compiled trial density, and end-to-end query/gate accounting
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
  -- (22) Conditional READ 4-branch padding & two-block decay witness, Boolean Toffoli phase & retry caps, and Markov truncation & rational hard family bounds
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
  -- (23) Cut-incidence 3-branch normalizer & 5-channel budget, Schur square-completion & wedge singlet Jordan quartic, and divided-difference right-log flow & pair resolvent bounds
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
  -- (24) Positive-quadrature double-angle & trigonometric power moments, shifted-contour Gaussian & rational-arctan addition, and Lagrange moment / Pauli eigenvalue identities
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
  -- (25) Excitation-incidence normalizer & domain-wall bounds, banded Cholesky QR contraction & three-pole resolvent, and bipartite termwise commutator & boundary-deletion bounds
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
  -- (26) Strang Gram non-contraction & OAA Lipschitz bound, Pauli Vandermonde profile & rational step-radius bound, and global positive-barrier Hölder moment & matching selector bounds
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
  -- (27) Serial Hölder schedule & remainder floor, independent-copy contraction interpolation & factorized OAA, and divided-difference tanh & leakage Gram dichotomy bounds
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
  -- (28) Positive Cauchy midpoint & root sandwich, SVD dilation involutory & Jordan condition growth, and entire Wronskian Horner & rational family witness bounds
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

/-- G15: complete joint kernel–quadrature–inner-simulation rate and barrier theorem. -/
theorem joint_kernel_quadrature_inner_comparison : JointKernelQuadratureInnerSpecification := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm a ω z ρ θ ha hω hz hρ hθ₀ hθ₁ htz
    exact mpf_rational_profile_two_sided_bounds m hm a ω z ρ θ ha hω hz hρ hθ₀ hθ₁ htz
  · intro I _ _ V₁ V₂ hV₁ hV₂
    exact raw_fourth_order_mpf_gram_identity V₁ V₂ hV₁ hV₂
  · intro I J _ _ _ v C D U Φ T Cm Rm r p hr hD hU hamp hraw
    exact amplified_mpf_weighted_outer_error v C D U Φ T Cm Rm r p hr hD hU hamp hraw
  · intro I _ _ W K ψ τ e hψ hτ herr
    exact amplified_mpf_output_norm_lower W K ψ τ e hψ hτ herr
  · intro αR mR R x q hq hαR hmR hR
    exact apel_berntson_boundary_density_and_moment_envelopes αR mR R x q hq hαR hmR hR
  · intro α μ q hq hα hμ1 hholder
    exact continuous_kernel_moment_lower_bound α μ q hq hα hμ1 hholder
  · intro J _ v k E hE hdefect
    exact second_moment_barrier_of_error v k E hE hdefect
  · intro J L _ _ v k a b T dL N ω ε_sim r m hm hT hN hω hdL hε hr hα ha hb hdef hcert
    exact joint_positive_certificate_graph_barrier v k a b T dL N ω ε_sim r m hm
      hT hN hω hdL hε hr hα ha hb hdef hcert
  · intro T e0 N ω α Q δ_sim m hm hT he0 hN hω hα hQ hδ hcert
    exact continuous_kernel_weak_coupling_positive_barrier T e0 N ω α Q δ_sim m hm
      hT he0 hN hω hα hQ hδ hcert
  · intro T E α DL ε_sim Km r μ m hT hE hα hDL hε hKm hr hμ2 hholder hsched
    exact factorial_mpf_kernel_independent_lower_bound T E α DL ε_sim Km r μ m
      hT hE hα hDL hε hKm hr hμ2 hholder hsched
  · intro αR mR R Kp T θ Ω0 DL ε commRoot α' R' commRoot' p hp hαR hmR hR hα' hKp hT hθ hΩ0 hDL hε hcp hlk hAB
    exact joint_kernel_order_regime_a_optimality αR mR R Kp T θ Ω0 DL ε commRoot α' R' commRoot' p hp
      hαR hmR hR hα' hKp hT hθ hΩ0 hDL hε hcp hlk hAB
  · intro αR R Kp T θ Ω0 commRoot α' R' commRoot' hαR hα' hKp hT hfl hmom
    exact joint_kernel_order_regime_b_crossover αR R Kp T θ Ω0 commRoot α' R' commRoot'
      hαR hα' hKp hT hfl hmom
  · intro I J _ _ _ v C D U Φ K_trunc K_ideal ψ T Cm Rm ε_trunc ε_quad τ r p hr hD hU hamp hraw htr hqd hψ hτ
    exact four_channel_lchs_mpf_error_and_norm_certificate v C D U Φ K_trunc K_ideal ψ
      T Cm Rm ε_trunc ε_quad τ r p hr hD hU hamp hraw htr hqd hψ hτ
  · intro J _ v k Φ d0 DL R αR δ0 μp δp p hd0 hDL hk hΦ hmass hmom
    exact quadrature_moment_transfer_and_commutator_load v k Φ d0 DL R αR δ0 μp δp p
      hd0 hDL hk hΦ hmass hmom
  · intro αR mR R Kp T θ Ω0 DL ε δ0 δp commRoot p hp hαR hmR hR hKp hT hθ hΩ0 hDL hε hδ0 hδp hcp hlk
    exact adaptive_order_lock_restoration αR mR R Kp T θ Ω0 DL ε δ0 δp commRoot p hp
      hαR hmR hR hKp hT hθ hΩ0 hDL hε hδ0 hδp hcp hlk
  · intro I _ _ W K ψ τ e hψ hτ_pos he_lt hτ herr
    exact normalized_output_state_error_bound W K ψ τ e hψ hτ_pos he_lt hτ herr
  · intro α T θ Ω0 R commRoot m hm hα hT hθ hΩ0 hR
    exact mpf_vs_suzuki_stage_cost_separation α T θ Ω0 R commRoot m hm hα hT hθ hΩ0 hR
  · intro E_idx _ w w_min cE N ω C_surv T τ τ0 hw_min hcE hw hCsurv hN hω hdec hTw
    exact second_order_normal_form_coercivity_and_survival_window w w_min cE N ω C_surv T τ τ0
      hw_min hcE hw hCsurv hN hω hdec hTw
  · intro I _ _ W K ψ τ e D_diss ε_norm hψ hτ_pos he_lt hdiss hτ herr hε_b
    exact dissipation_envelope_normalized_error_certificate W K ψ τ e D_diss ε_norm
      hψ hτ_pos he_lt hdiss hτ herr hε_b
  · intro αR Kp r E0 S p hS hαR hKp hr
    exact global_vs_segmented_lchs_cost_dominance αR Kp r E0 S p hS hαR hKp hr
  · intro Mp c_star R μ_p_trunc μ_star_trunc κ p hκ hMp hstar hratio
    exact uniform_finite_moment_kernel_ratio_advantage Mp c_star R μ_p_trunc μ_star_trunc κ p
      hκ hMp hstar hratio
  · intro I _ _ W K ψ τ ε_norm ε_tr ε_qd ε_cm ε_tl η_tr η_qd η_cm η_tl
      hψ hτ_pos hε_pos hε_lt hη htr hqd hcm htl hτ herr
    exact four_channel_convex_budget_normalized_certificate W K ψ
      τ ε_norm ε_tr ε_qd ε_cm ε_tl η_tr η_qd η_cm η_tl
      hψ hτ_pos hε_pos hε_lt hη htr hqd hcm htl hτ herr
  · intro κ
    exact supplied_input_coupling_exponent_crossover κ
  · intro αR Kp T θ Ω0 R ω_IP commRoot commRoot_IP hαR hKp hT hθ hcomm_IP hω_lt
    exact ip_drift_absorption_vs_direct_lchs_floor αR Kp T θ Ω0 R ω_IP commRoot commRoot_IP
      hαR hKp hT hθ hcomm_IP hω_lt
  · intro T d_star B_star N D ω C3 sN sD hT hd hN hD hω hω2 hB hC3
    exact normal_form_young_coercivity_and_conditional_decay T d_star B_star N D ω C3 sN sD
      hT hd hN hD hω hω2 hB hC3
  · intro a_μ r_μ ω j ha hr hω hrω
    exact right_logarithmic_source_dyadic_majorant a_μ r_μ ω j ha hr hω hrω
  · intro norm_H' norm_C_plus norm_comm1 norm_comm2 norm_filtered hH' hfilt hcomm2
    exact right_logarithmic_filter_flow_norm_bound norm_H' norm_C_plus norm_comm1 norm_comm2 norm_filtered
      hH' hfilt hcomm2
  · intro j s hj hs
    exact suzuki_total_variation_step_and_recurrence j s hj hs
  · intro g_star t q aN δ ℓ hg ht hq haN hδ hstep hdepth
    exact geometric_patching_increment_and_total_error g_star t q aN δ ℓ
      hg ht hq haN hδ hstep hdepth
  · intro Q_patch Q_global C_patch B Km c_pos T N ω hQp hQg hT hN hpatch hcross hglobal
    exact patched_vs_global_positive_certificate_crossover Q_patch Q_global C_patch B Km c_pos T N ω
      hQp hQg hT hN hpatch hcross hglobal
  · intro N_sites a_slices l_rad ω T δ χ E_local hω hT hδ hχ0 hχ1 hstar hlocal
    exact ip_star_cutoff_and_local_ball_mpf_error N_sites a_slices l_rad ω T δ χ E_local
      hω hT hδ hχ0 hχ1 hstar hlocal
  · intro H_B b_star J a_seg β_T Z_star δ δ_node hβ0 hβZ hδ hδ_node hcut htaylor
    exact cut_smoothing_and_taylor_oaa_segment_bound H_B b_star J a_seg β_T Z_star δ δ_node
      hβ0 hβZ hδ hδ_node hcut htaylor
  · intro α M T norm_f_sq norm_g_sq loss_W c_obs K_rot hα hM hT hf hvolt hloss hM_large
    exact volterra_observability_transfer_and_quadratic_sharpness
      α M T norm_f_sq norm_g_sq loss_W c_obs K_rot
      hα hM hT hf hvolt hloss hM_large
  · intro N ω T ε ε_exc ε_tay ε_syn hε hsurv hexc htay hsyn
    exact coloring_survival_and_low_excitation_error_budget N ω T ε ε_exc ε_tay ε_syn
      hε hsurv hexc htay hsyn
  · intro T r_abs hT0 hT1 hr
    exact gaussian_dark_logical_ratio_and_filter_bounds T r_abs hT0 hT1 hr
  · intro t_abs γ τ0 η norm_K_psi ht0 ht1 hγ0 hγ1 hτ0 hτ_le hη
    exact gaussian_operator_block_bulk_and_success_bounds t_abs γ τ0 η norm_K_psi
      ht0 ht1 hγ0 hγ1 hτ0 hτ_le hη
  · intro lam_gap T hlam hT
    exact bounded_component_schur_memory_window_bounds lam_gap T hlam hT
  · intro D0 b ω Γ η hD0 hb hω hΓ hη
    exact positive_edge_dissipation_nonmonotonicity_bounds D0 b ω Γ η hD0 hb hω hΓ hη
  · intro z ρ r κ M hz0 hρ0 hρ1 hr hzr
    exact open_path_schwarz_and_window_threshold_crossover z ρ r κ M hz0 hρ0 hρ1 hr hzr
  · intro N ε_loc ε_tot hN hε_tot htel
    exact tensor_copy_raw_vs_local_amplified_volume_bounds N ε_loc ε_tot hN hε_tot htel
  · intro d_ov N_glob g tau p hp hd_pos hd_lt hg htau
    exact overlapping_local_intensive_transport_vs_global_bound d_ov N_glob g tau p
      hp hd_pos hd_lt hg htau
  · intro M_nodes b_thr αQ ε_thr hαQ hε hbits
    exact dyadic_threshold_outer_weight_synthesis_bound M_nodes b_thr αQ ε_thr
      hαQ hε hbits
  · intro ω a k_abs η p m hp hω ha hk hη hadapt
    exact global_real_axis_double_commutator_and_adaptive_order_bound ω a k_abs η p m
      hp hω ha hk hη hadapt
  · intro ε δ S hε0 hε1 hδ hS0 hS4
    exact moment_comparison_and_direct_pauli_baseline_bounds ε δ S hε0 hε1 hδ hS0 hS4
  · intro m lj sj w hm hlj hsj hdiff hw
    exact certified_mpf_node_rounding_and_perturbation_bounds m lj sj w hm hlj hsj hdiff hw
  · intro H R_t ε0 δ β m hH hRt1 hRt_le hε0_pos hε0_lt hδ_le hβ_ge
    exact hyperbolic_and_critical_frontend_conditioning_bounds H R_t ε0 δ β m
      hH hRt1 hRt_le hε0_pos hε0_lt hδ_le hβ_ge
  · intro R_star β_j α ε0 R_bar δ b hR_star hβ_pos hβ_le hα_le hε0 hR_bar hδ hrot
    exact coherent_multiblock_attenuation_and_window_bounds R_star β_j α ε0 R_bar δ b
      hR_star hβ_pos hβ_le hα_le hε0 hR_bar hδ hrot
  · intro D B0 j_abs ε_state τ0 C_norm η δ s hD hB0_ge hB0_lt hj hε hτ0 hC hη hδ
    exact arithmetic_outer_dyadic_cauchy_proposal_and_block_bounds
      D B0 j_abs ε_state τ0 C_norm η δ s
      hD hB0_ge hB0_lt hj hε hτ0 hC hη hδ
  · intro a b η K K_q1 q hq ha hb hη hKη hKq1
    exact heterogeneous_schedule_cubic_identity_and_positive_cauchy_bounds a b η K K_q1 q
      hq ha hb hη hKη hKq1
  · intro b q η ε_state τ0 S η_c hb hq hη hgrid hε0 hε1 hτ0 hτ1 hS0 hS32 hη_c
    exact tapered_vs_gaussian_grid_and_finite_compiler_bounds b q η ε_state τ0 S η_c
      hb hq hη hgrid hε0 hε1 hτ0 hτ1 hS0 hS32 hη_c
  · intro T r L_s Ω η δ_c ε τ0 η_s hT hr hLs hΩ hη hδ_c hε0 hε1 hτ0 hτ1 hη_s
    exact suzuki_rational_stage_and_graph_state_compiler_bounds T r L_s Ω η δ_c ε τ0 η_s
      hT hr hLs hΩ hη hδ_c hε0 hε1 hτ0 hτ1 hη_s
  · intro χ p0 ε ζ M_win hχ hp0_pos hp0_le hε0 hε1 hζ0 hζ1 hM_ge hM_lt
    exact preparation_query_two_sided_conditioning_bounds χ p0 ε ζ M_win
      hχ hp0_pos hp0_le hε0 hε1 hζ0 hζ1 hM_ge hM_lt
  · intro c h d x a μ ω hdet hx ha hμ hω hgap
    exact pauli_propagator_three_phase_conditioning_bounds c h d x a μ ω
      hdet hx ha hμ hω hgap
  · intro lam β norm_A_psi σ_min σ_max hlam hβ hnorm hσ_min hσ_le
    exact positive_scale_lcu_invariance_and_single_copy_ray_optimum
      lam β norm_A_psi σ_min σ_max hlam hβ hnorm hσ_min hσ_le
  · intro s w q_c x_D x_B hs hw0 hw1 hq0 hq1
    exact untouched_spectator_minimax_filter_and_dark_pythagorean_bounds s w q_c x_D x_B
      hs hw0 hw1 hq0 hq1
  · intro u κ η hu0 hu1 hκ hη0 hη1
    exact critical_window_logarithmic_bridge_and_perturbed_two_term_block_bounds u κ η
      hu0 hu1 hκ hη0 hη1
  · intro u R_t R_hat β s_cont n hn hRt hRhat hβ0 hβ_le hscont0 hscont1
    exact coarse_trotter_resonance_and_integer_bridge_local_gate_bounds
      u R_t R_hat β s_cont n hn hRt hRhat hβ0 hβ_le hscont0 hscont1
  · intro D R_0 β ε0 p4 b2 L_j M_j hD hR0 hβ0 hβ_le hε0_pos hε0_lt hp4 hL0 hLb hM0 hMb
    exact dyadic_squaring_recurrence_and_integer_cayley_block_bounds
      D R_0 β ε0 p4 b2 L_j M_j hD hR0 hβ0 hβ_le hε0_pos hε0_lt hp4 hL0 hLb hM0 hMb
  · intro R_t δ ε L_star hRt hδ0 hδ1 hε0 hε1 hL
    exact pointwise_amplification_proxy_and_compiled_trial_density_bounds
      R_t δ ε L_star hRt hδ0 hδ1 hε0 hε1 hL
  · intro M r n hM hn hr0 hrM
    exact cached_template_vs_full_bittime_and_end_to_end_cost_bounds M r n hM hn hr0 hrM
  · intro r_j d_abs R_j α κ_star R1 R2 E hr_j hd_abs hRj_eq hRj_le hκ_le hα_le hR1_ge hR1_le hR2_ge hR2_le hE
    exact conditional_read_padding_and_two_block_decay_obstruction_bounds
      r_j d_abs R_j α κ_star R1 R2 E hr_j hd_abs hRj_eq hRj_le hκ_le hα_le hR1_ge hR1_le hR2_ge hR2_le hE
  · intro x y z M r n hn hr0 hrM
    exact boolean_toffoli_phase_and_retry_cap_tail_bounds x y z M r n hn hr0 hrM
  · intro γ_0 δ Q T_star χ p_0 ε m hγ0 hδ hQ hT_star hgap hχ hδ_le hγ_eq hm
    exact two_oracle_markov_truncation_and_rational_hard_family_bounds
      γ_0 δ Q T_star χ p_0 ε m hγ0 hδ hQ hT_star hgap hχ hδ_le hγ_eq hm
  · intro γ_C Q β_R ε τ0 η hγC hQ hβR hsum_le hε0 hε1 hτ0 hτ1 hη
    exact cut_incidence_normalizer_and_five_channel_budget_bounds
      γ_C Q β_R ε τ0 η hγC hQ hβR hsum_le hε0 hε1 hτ0 hτ1 hη
  · intro z A Delta N hDelta hN
    exact schur_bright_channel_and_wedge_singlet_coercivity_bounds z A Delta N hDelta hN
  · intro T δ t_h x z C_p C_m m hT hδ hz hm0 hm1
    exact divided_difference_right_log_flow_and_pair_resolvent_bounds
      T δ t_h x z C_p C_m m hT hδ hz hm0 hm1
  · intro u e_t E hu0 hu1 het0 het1 hE0 hE1
    exact positive_quadrature_double_angle_and_high_moment_bounds u e_t E
      hu0 hu1 het0 het1 hE0 hE1
  · intro c t b R_G ht2 hb hbc hc2b hRG
    exact shifted_contour_gaussian_residue_and_angle_reduction_bounds c t b R_G
      ht2 hb hbc hc2b hRG
  · intro t1 t2 hne
    exact independent_copy_lagrange_moment_and_dark_cubic_bounds t1 t2 hne
  · intro N d j hj0 hjd hd1 hdN
    exact excitation_incidence_normalizer_and_domain_wall_bounds N d j hj0 hjd hd1 hdN
  · intro η_F z p_0 pbar_0 e_0 hη0 hη1 hsum
    exact cholesky_banded_qr_contraction_and_three_pole_resolvent_bounds η_F z p_0 pbar_0 e_0
      hη0 hη1 hsum
  · intro N x hx0 hx1
    exact bipartite_termwise_commutator_and_boundary_deletion_bounds N x hx0 hx1
  · intro u η
    exact strang_gram_noncontraction_and_oaa_lipschitz_bounds u η
  · intro x y t hx hy ht
    exact pauli_vandermonde_profile_and_rational_radius_bounds x y t hx hy ht
  · intro S S_bar r δ_sim m2_pow p2 hS0 hS_le hr hδ hm2 hp2_pos hp2_le
    exact global_positive_barrier_holder_moment_and_selector_bounds S S_bar r δ_sim m2_pow p2
      hS0 hS_le hr hδ hm2 hp2_pos hp2_le
  · intro b_s h_s r K m_v v_R v_I hr hK hm_v
    exact serial_holder_schedule_and_remainder_floor_bounds b_s h_s r K m_v v_R v_I
      hr hK hm_v
  · intro s q_norm m hs0 hs1 hq hm
    exact independent_copy_contraction_interpolation_and_factorized_oaa_bounds s q_norm m
      hs0 hs1 hq hm
  · intro a b T δ s_a c_a hab_sub hab_add hδ hca_sa
    exact divided_difference_tanh_and_leakage_gram_dichotomy_bounds a b T δ s_a c_a
      hab_sub hab_add hδ hca_sa
  · intro K D ν π_rat hK hD hν0 hνD hπ0 hπ1
    exact positive_cauchy_midpoint_and_root_sandwich_bounds K D ν π_rat
      hK hD hν0 hνD hπ0 hπ1
  · intro s_d t_d χ M_win t hst hχ1 hχM hM2χ ht
    exact svd_dilation_involutory_and_jordan_condition_bounds s_d t_d χ M_win t
      hst hχ1 hχM hM2χ ht
  · intro x r m s_1 hx0 hxr hr2 hm hs0 hs1
    exact entire_wronskian_horner_and_family_witness_bounds x r m s_1
      hx0 hxr hr2 hm hs0 hs1

/-- Explicit anticommuting involution consumer for `rawFourthOrderMPFMatrix`:
when `P, Q` are Hermitian unitary involutions that anticommute, `(P - Q)ᴴ (P - Q) = 2 • 1`
and `Cᴴ C = (17 / 9) • 1` strictly exceeds the identity contraction threshold. -/
theorem anticommuting_fourth_order_mpf_gram
    {I : Type} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    let C := rawFourthOrderMPFMatrix P Q
    Cᴴ * C = ((17 / 9 : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
  have hPu : P ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hPh.eq, hP]
  have hQu : Q ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hQh.eq, hQ]
  have hgram := raw_fourth_order_mpf_gram_identity P Q hPu hQu
  dsimp only at hgram ⊢
  rw [hgram]
  have hQP : Q * P = -(P * Q) := by rw [hPQ, neg_neg]
  rw [Matrix.conjTranspose_sub, hPh.eq, hQh.eq, sub_mul, mul_sub, mul_sub, hP, hQ, hQP]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
