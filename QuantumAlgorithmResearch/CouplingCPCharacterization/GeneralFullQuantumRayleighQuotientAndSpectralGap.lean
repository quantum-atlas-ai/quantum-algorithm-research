import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
set_option backward.isDefEq.respectTransparency false
/-!
# Centered full-operator projection, full-operator quantum Rayleigh–Poincaré spectral gap equivalence, and damped-decoupled Rayleigh upper bounds

This module develops the centered full-operator projection `centeredFullOperator`, the
multi-step full-operator quantum Rayleigh covariance functional `fullQuantumRayleighCovariance`,
its exact duality with `fullQuantumDirichletEnergy` and `totalCenteredQuantumEnergy`,
reversible even-power Rayleigh positivity, $\gamma$-damped decoupled Rayleigh covariance,
and explicit Rayleigh upper bounds for `refreshSource` and `lazyRefreshSource`:
1. **Centered Full-Operator Projection & Exact KMS–Coherence Norm-to-Total-Energy Identity**:
   - Defines `centeredFullOperator π_prob A = A - diagObservable π_prob (fun _ => stationaryExpectation π_prob (realDiag π_prob A))`.
   - Proves coherence preservation `offDiagPart_centeredFullOperator`, diagonal centering
     `realDiag_centeredFullOperator`, zero stationary expectation
     `stationaryExpectation_realDiag_centeredFullOperator`, and the exact norm identities
     `kmsDiagInner_centeredFullOperator_self`,
     `fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy`, and
     `totalCenteredQuantumEnergy_centeredFullOperator`.
2. **Full-Operator Quantum Rayleigh Covariance Functional & Spectral Gap Equivalence**:
   - Defines `fullQuantumRayleighCovariance S π t A` and proves
     `fullQuantumRayleighCovariance S π t A + fullQuantumDirichletEnergy S π t A = totalCenteredQuantumEnergy π.prob A`.
   - Proves invariance under `centeredFullOperator` and the exact Rayleigh–Poincaré
     spectral gap equivalence `fullQuantumPoincare_iff_rayleigh_upper_bound` (both pointwise
     and universal).
3. **Reversible Even-Power Full-Operator Quantum Rayleigh Positivity & $2t$-Step Energy Identity**:
   - Under `S.DetailedBalanced π.prob`, proves
     `fullQuantumRayleighCovariance S π (2 * t) A = totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A)`,
     non-negativity, upper bound by `totalCenteredQuantumEnergy π.prob A`, and antitonicity in $t$.
4. **$\gamma$-Damped Decoupled Full-Operator Quantum Rayleigh Covariance & Refresh/Lazy-Refresh Bounds**:
   - Defines `decoupledFullQuantumRayleighCovariance S π γ t A` and proves its complementary
     sum identity with `decoupledFullQuantumDirichlet` and specialization at $\gamma = 0$.
   - Proves 1-step and $2t$-step Rayleigh covariance upper bounds for `refreshSource` and
     `lazyRefreshSource`.
5. **Master Synthesis**:
   - Packages all main results into `general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Centered Full-Operator Projection & Exact KMS–Coherence Norm-to-Total-Energy Identity -/

/-- Centered full-operator projection subtracting the stationary-weighted diagonal mean
`diagObservable π_prob (fun _ => stationaryExpectation π_prob (realDiag π_prob A))`. -/
noncomputable def centeredFullOperator (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    Matrix Ω Ω ℂ :=
  A - diagObservable π_prob (fun _ => stationaryExpectation π_prob (realDiag π_prob A))

/-- `offDiagPart` is invariant under `centeredFullOperator`. -/
@[simp] theorem offDiagPart_centeredFullOperator
    (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    offDiagPart (centeredFullOperator π_prob A) = offDiagPart A := by
  unfold centeredFullOperator
  rw [offDiagPart_sub, offDiagPart_diagObservable, sub_zero]

/-- Under `0 < π_prob`, `realDiag π_prob (centeredFullOperator π_prob A)` centers
`realDiag π_prob A` by subtracting its stationary expectation. -/
theorem realDiag_centeredFullOperator {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 < π_prob x) (A : Matrix Ω Ω ℂ) :
    realDiag π_prob (centeredFullOperator π_prob A) =
      fun x => realDiag π_prob A x - stationaryExpectation π_prob (realDiag π_prob A) := by
  ext x
  have hconst :=
    congr_fun
      (realDiag_diagObservable hpos
        (fun _ => stationaryExpectation π_prob (realDiag π_prob A))) x
  dsimp [centeredFullOperator, realDiag] at hconst ⊢
  rw [sub_div, hconst]

/-- Under `0 < π_prob` and `∑ x, π_prob x = 1`, `realDiag π_prob (centeredFullOperator π_prob A)`
has zero stationary expectation. -/
theorem stationaryExpectation_realDiag_centeredFullOperator {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ) :
    stationaryExpectation π_prob (realDiag π_prob (centeredFullOperator π_prob A)) = 0 := by
  rw [realDiag_centeredFullOperator hpos A, stationaryExpectation_sub,
    stationaryExpectation_const hnorm, sub_self]

/-- Under `0 < π_prob`, the `kmsDiagInner` norm squared of `centeredFullOperator π_prob A`
equals `stationaryVariance π_prob (realDiag π_prob A)`. -/
theorem kmsDiagInner_centeredFullOperator_self {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 < π_prob x) (A : Matrix Ω Ω ℂ) :
    kmsDiagInner π_prob (centeredFullOperator π_prob A) (centeredFullOperator π_prob A) =
      stationaryVariance π_prob (realDiag π_prob A) := by
  unfold kmsDiagInner
  rw [realDiag_centeredFullOperator hpos A,
    ← stationaryVariance_eq_stationaryInner_centered]

/-- Under `0 < π_prob`, the `fullKMSCoherenceNormSq` of `centeredFullOperator π_prob A`
equals `totalCenteredQuantumEnergy π_prob A`. -/
theorem fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy
    {π_prob : Ω → ℝ} (hpos : ∀ x : Ω, 0 < π_prob x) (A : Matrix Ω Ω ℂ) :
    fullKMSCoherenceNormSq π_prob (centeredFullOperator π_prob A) =
      totalCenteredQuantumEnergy π_prob A := by
  rw [fullKMSCoherenceNormSq_eq, kmsDiagInner_centeredFullOperator_self hpos A,
    offDiagPart_centeredFullOperator]
  rfl

/-- Under `0 < π_prob` and `∑ x, π_prob x = 1`, `totalCenteredQuantumEnergy` is invariant
under `centeredFullOperator`. -/
theorem totalCenteredQuantumEnergy_centeredFullOperator
    {π_prob : Ω → ℝ} (hpos : ∀ x : Ω, 0 < π_prob x)
    (hnorm : ∑ x : Ω, π_prob x = 1) (A : Matrix Ω Ω ℂ) :
    totalCenteredQuantumEnergy π_prob (centeredFullOperator π_prob A) =
      totalCenteredQuantumEnergy π_prob A := by
  rw [totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq hnorm,
    fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy hpos A,
    stationaryExpectation_realDiag_centeredFullOperator hpos hnorm A]
  ring

/-! ## 2. Full-Operator Quantum Rayleigh Covariance Functional & Spectral Gap Equivalence -/

/-- The $t$-step full-operator quantum Rayleigh covariance functional:
`fullQuantumRayleighCovariance S π t A = fullKMSCoherenceInner π.prob (((diagWeightedLift S π)^[t]) A) A - (stationaryExpectation π.prob (realDiag π.prob A)) ^ 2`. -/
noncomputable def fullQuantumRayleighCovariance
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  fullKMSCoherenceInner π.prob (((diagWeightedLift S π)^[t]) A) A -
    (stationaryExpectation π.prob (realDiag π.prob A)) ^ 2

/-- Complementary conservation law:
`fullQuantumRayleighCovariance S π t A + fullQuantumDirichletEnergy S π t A = totalCenteredQuantumEnergy π.prob A`. -/
theorem fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance S π t A +
      fullQuantumDirichletEnergy S π t A =
      totalCenteredQuantumEnergy π.prob A := by
  unfold fullQuantumRayleighCovariance fullQuantumDirichletEnergy
  rw [totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq π.normalized A,
    fullKMSCoherenceNormSq]
  ring

/-- `fullQuantumDirichletEnergy` equals `totalCenteredQuantumEnergy` minus
`fullQuantumRayleighCovariance`. -/
theorem fullQuantumDirichletEnergy_eq_totalCenteredQuantumEnergy_sub_rayleighCovariance
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π t A =
      totalCenteredQuantumEnergy π.prob A -
        fullQuantumRayleighCovariance S π t A := by
  linarith [fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t A]

/-- Shift invariance of `fullQuantumDirichletEnergy` under `centeredFullOperator`. -/
@[simp] theorem fullQuantumDirichletEnergy_centeredFullOperator
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π t (centeredFullOperator π.prob A) =
      fullQuantumDirichletEnergy S π t A := by
  rw [fullQuantumDirichletEnergy_orthogonal_decomp,
    fullQuantumDirichletEnergy_orthogonal_decomp]
  have hdiag :
      quantumDiagDirichletEnergy S π.prob t (centeredFullOperator π.prob A) =
        quantumDiagDirichletEnergy S π.prob t A := by
    unfold quantumDiagDirichletEnergy
    rw [realDiag_centeredFullOperator π.positive A,
      iterDirichletEnergy_shift_const S π t (realDiag π.prob A)]
  have hoff :
      offDiagCoherenceDirichlet S π t (centeredFullOperator π.prob A) =
        offDiagCoherenceDirichlet S π t A := by
    rw [offDiagCoherenceDirichlet_eq, offDiagCoherenceDirichlet_eq,
      offDiagPart_centeredFullOperator]
  rw [hdiag, hoff]

/-- Shift invariance of `fullQuantumRayleighCovariance` under `centeredFullOperator`. -/
@[simp] theorem fullQuantumRayleighCovariance_centeredFullOperator
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance S π t (centeredFullOperator π.prob A) =
      fullQuantumRayleighCovariance S π t A := by
  have h1 :=
    fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t
      (centeredFullOperator π.prob A)
  have h2 := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t A
  rw [fullQuantumDirichletEnergy_centeredFullOperator S π t A,
    totalCenteredQuantumEnergy_centeredFullOperator π.positive π.normalized A] at h1
  linarith

/-- Pointwise equivalence between the $t$-step full-operator quantum Poincaré inequality
and the $t$-step Rayleigh covariance upper bound. -/
theorem fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ)
    (A : Matrix Ω Ω ℂ) :
    γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t A ↔
      fullQuantumRayleighCovariance S π t A ≤
        (1 - γ) * totalCenteredQuantumEnergy π.prob A := by
  have hsum := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t A
  constructor <;> intro h <;> linarith

/-- Universal equivalence between the $t$-step full-operator quantum Poincaré inequality
and the $t$-step Rayleigh covariance upper bound over all operators `A : Matrix Ω Ω ℂ`. -/
theorem fullQuantumPoincare_iff_rayleigh_upper_bound
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) :
    (∀ A : Matrix Ω Ω ℂ,
      γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t A) ↔
    (∀ A : Matrix Ω Ω ℂ,
      fullQuantumRayleighCovariance S π t A ≤
        (1 - γ) * totalCenteredQuantumEnergy π.prob A) := by
  constructor <;> intro h A
  · exact (fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise S π γ t A).mp (h A)
  · exact (fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise S π γ t A).mpr (h A)

/-! ## 3. Reversible Even-Power Full-Operator Quantum Rayleigh Positivity & $2t$-Step Variance Identity -/

/-- Under `S.DetailedBalanced π.prob`, the $2t$-step full-operator quantum Rayleigh covariance
equals the $t$-step `totalCenteredQuantumEnergy` along `diagWeightedLift S π`:
`fullQuantumRayleighCovariance S π (2 * t) A = totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A)`. -/
theorem fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance S π (2 * t) A =
      totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A) := by
  have hsum := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π (2 * t) A
  have hdiff := fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff S π hDB t A
  linarith

/-- Non-negativity of `fullQuantumRayleighCovariance S π (2 * t) A` under `S.DetailedBalanced π.prob`. -/
theorem fullQuantumRayleighCovariance_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ fullQuantumRayleighCovariance S π (2 * t) A := by
  rw [fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter S π hDB t A]
  exact totalCenteredQuantumEnergy_nonneg (fun x => le_of_lt (π.positive x)) _

/-- Upper bound `fullQuantumRayleighCovariance S π (2 * t) A ≤ totalCenteredQuantumEnergy π.prob A`
under `S.DetailedBalanced π.prob`. -/
theorem fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance S π (2 * t) A ≤
      totalCenteredQuantumEnergy π.prob A := by
  have hsum := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π (2 * t) A
  have hnonneg := fullQuantumDirichletEnergy_two_mul_nonneg S π hDB t A
  linarith

/-- Antitonicity of `fullQuantumRayleighCovariance S π (2 * t) A` in $t$ under `S.DetailedBalanced π.prob`:
for `t₁ ≤ t₂`, `fullQuantumRayleighCovariance S π (2 * t₂) A ≤ fullQuantumRayleighCovariance S π (2 * t₁) A`. -/
theorem fullQuantumRayleighCovariance_two_mul_anti
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance S π (2 * t₂) A ≤
      fullQuantumRayleighCovariance S π (2 * t₁) A := by
  have h1 := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π (2 * t₁) A
  have h2 := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π (2 * t₂) A
  have hmono := fullQuantumDirichletEnergy_two_mul_mono S π hDB ht A
  linarith

/-! ## 4. $\gamma$-Damped Decoupled Full-Operator Quantum Rayleigh Covariance & Refresh/Lazy-Refresh Bounds -/

/-- The $t$-step full-operator quantum Rayleigh covariance along `dampedDecoupledLift S π γ`. -/
noncomputable def decoupledFullQuantumRayleighCovariance
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  fullKMSCoherenceInner π.prob (((dampedDecoupledLift S π γ)^[t]) A) A -
    (stationaryExpectation π.prob (realDiag π.prob A)) ^ 2

/-- Complementary conservation law for `decoupledFullQuantumRayleighCovariance` and
`decoupledFullQuantumDirichlet`. -/
theorem decoupledFullQuantumRayleighCovariance_add_decoupledDirichlet
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    decoupledFullQuantumRayleighCovariance S π γ t A +
      decoupledFullQuantumDirichlet S π γ t A =
      totalCenteredQuantumEnergy π.prob A := by
  unfold decoupledFullQuantumRayleighCovariance decoupledFullQuantumDirichlet
  rw [totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq π.normalized A,
    fullKMSCoherenceNormSq]
  ring

/-- At $\gamma = 0$, `decoupledFullQuantumRayleighCovariance` coincides with
`fullQuantumRayleighCovariance`. -/
@[simp] theorem decoupledFullQuantumRayleighCovariance_zero_gamma
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    decoupledFullQuantumRayleighCovariance S π 0 t A =
      fullQuantumRayleighCovariance S π t A := rfl

/-- Unconditional 1-step full-operator quantum Rayleigh upper bound for `refreshSource`:
`fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) 1 A ≤ (1 - α) * totalCenteredQuantumEnergy π.prob A`. -/
theorem fullQuantumRayleighCovariance_one_RefreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) 1 A ≤
      (1 - α) * totalCenteredQuantumEnergy π.prob A :=
  (fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise
    (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) α 1 A).mp
    (fullQuantumDirichletEnergy_one_RefreshSource_ge S π α hα0 hα1 A)

/-- Multi-step ($2t$-step) full-operator quantum Rayleigh upper bound for `refreshSource`
under `S.DetailedBalanced π.prob`:
`fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) (2 * t) A ≤ (1 - α) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A`. -/
theorem fullQuantumRayleighCovariance_two_mul_RefreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) (2 * t) A ≤
      (1 - α) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A := by
  have hsum :=
    fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy
      (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) (2 * t) A
  have hpoinc :=
    fullQuantumDirichletEnergy_two_mul_RefreshSource_ge S π α hα0 hα1 hDB t A
  have hprob :
      totalCenteredQuantumEnergy (refreshLaw S π α hα0 hα1).prob A =
        totalCenteredQuantumEnergy π.prob A := rfl
  rw [hprob] at hsum
  linarith

/-- Unconditional 1-step full-operator quantum Rayleigh upper bound for `lazyRefreshSource`. -/
theorem fullQuantumRayleighCovariance_one_LazyRefreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) 1 A ≤
      (1 - α_ref) * totalCenteredQuantumEnergy π.prob A :=
  (fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise
    (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
    (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) α_ref 1 A).mp
    (fullQuantumDirichletEnergy_one_LazyRefreshSource_ge
      S π α_lazy α_ref hl0 hl1 hr0 hr1 A)

/-- Multi-step ($2t$-step) full-operator quantum Rayleigh upper bound for `lazyRefreshSource`
under `S.DetailedBalanced π.prob`. -/
theorem fullQuantumRayleighCovariance_two_mul_LazyRefreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumRayleighCovariance
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) (2 * t) A ≤
      (1 - α_ref) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A :=
  fullQuantumRayleighCovariance_two_mul_RefreshSource_le
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1
    (detailedBalanced_lazySource (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hDB)
    t A

/-! ## 5. Master Synthesis Theorem -/

/-- Master synthesis theorem bundling `centeredFullOperator` norm-to-total-energy identity,
complementary Rayleigh/Dirichlet conservation, Rayleigh–Poincaré spectral gap equivalence,
reversible even-power Rayleigh positivity and antitonicity, and 1-step / $2t$-step
full-operator Rayleigh upper bounds for `refreshSource`. -/
theorem general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (α γ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix Ω Ω ℂ) :
    (fullKMSCoherenceNormSq π.prob (centeredFullOperator π.prob A) =
       totalCenteredQuantumEnergy π.prob A ∧
     totalCenteredQuantumEnergy π.prob (centeredFullOperator π.prob A) =
       totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumRayleighCovariance S π t₂ A +
       fullQuantumDirichletEnergy S π t₂ A =
       totalCenteredQuantumEnergy π.prob A ∧
     (γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t₂ A ↔
       fullQuantumRayleighCovariance S π t₂ A ≤
         (1 - γ) * totalCenteredQuantumEnergy π.prob A)) ∧
    (fullQuantumRayleighCovariance S π (2 * t₂) A =
       totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t₂]) A) ∧
     0 ≤ fullQuantumRayleighCovariance S π (2 * t₂) A ∧
     fullQuantumRayleighCovariance S π (2 * t₂) A ≤
       totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumRayleighCovariance S π (2 * t₂) A ≤
       fullQuantumRayleighCovariance S π (2 * t₁) A) ∧
    (fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) 1 A ≤
       (1 - α) * totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) (2 * t₂) A ≤
       (1 - α) ^ (2 * t₂) * totalCenteredQuantumEnergy π.prob A) :=
  ⟨⟨fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy π.positive A,
    totalCenteredQuantumEnergy_centeredFullOperator π.positive π.normalized A,
    fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t₂ A,
    fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise S π γ t₂ A⟩,
   ⟨fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter S π hDB t₂ A,
    fullQuantumRayleighCovariance_two_mul_nonneg S π hDB t₂ A,
    fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy S π hDB t₂ A,
    fullQuantumRayleighCovariance_two_mul_anti S π hDB ht A⟩,
   ⟨fullQuantumRayleighCovariance_one_RefreshSource_le S π α hα0 hα1 A,
    fullQuantumRayleighCovariance_two_mul_RefreshSource_le S π α hα0 hα1 hDB t₂ A⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumRayleighQuotientAndSpectralGap

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (centeredFullOperator
   offDiagPart_centeredFullOperator
   realDiag_centeredFullOperator
   stationaryExpectation_realDiag_centeredFullOperator
   kmsDiagInner_centeredFullOperator_self
   fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy
   totalCenteredQuantumEnergy_centeredFullOperator
   fullQuantumRayleighCovariance
   fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy
   fullQuantumDirichletEnergy_eq_totalCenteredQuantumEnergy_sub_rayleighCovariance
   fullQuantumDirichletEnergy_centeredFullOperator
   fullQuantumRayleighCovariance_centeredFullOperator
   fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise
   fullQuantumPoincare_iff_rayleigh_upper_bound
   fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter
   fullQuantumRayleighCovariance_two_mul_nonneg
   fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy
   fullQuantumRayleighCovariance_two_mul_anti
   decoupledFullQuantumRayleighCovariance
   decoupledFullQuantumRayleighCovariance_add_decoupledDirichlet
   decoupledFullQuantumRayleighCovariance_zero_gamma
   fullQuantumRayleighCovariance_one_RefreshSource_le
   fullQuantumRayleighCovariance_two_mul_RefreshSource_le
   fullQuantumRayleighCovariance_one_LazyRefreshSource_le
   fullQuantumRayleighCovariance_two_mul_LazyRefreshSource_le
   general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumRayleighQuotientAndSpectralGap

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (centeredFullOperator
   offDiagPart_centeredFullOperator
   realDiag_centeredFullOperator
   stationaryExpectation_realDiag_centeredFullOperator
   kmsDiagInner_centeredFullOperator_self
   fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy
   totalCenteredQuantumEnergy_centeredFullOperator
   fullQuantumRayleighCovariance
   fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy
   fullQuantumDirichletEnergy_eq_totalCenteredQuantumEnergy_sub_rayleighCovariance
   fullQuantumDirichletEnergy_centeredFullOperator
   fullQuantumRayleighCovariance_centeredFullOperator
   fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise
   fullQuantumPoincare_iff_rayleigh_upper_bound
   fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter
   fullQuantumRayleighCovariance_two_mul_nonneg
   fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy
   fullQuantumRayleighCovariance_two_mul_anti
   decoupledFullQuantumRayleighCovariance
   decoupledFullQuantumRayleighCovariance_add_decoupledDirichlet
   decoupledFullQuantumRayleighCovariance_zero_gamma
   fullQuantumRayleighCovariance_one_RefreshSource_le
   fullQuantumRayleighCovariance_two_mul_RefreshSource_le
   fullQuantumRayleighCovariance_one_LazyRefreshSource_le
   fullQuantumRayleighCovariance_two_mul_LazyRefreshSource_le
   general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
