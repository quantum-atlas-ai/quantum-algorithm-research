import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
set_option backward.isDefEq.respectTransparency false
/-!
# Stationary weighted Hilbert inner product, reversible self-adjointness, polarized Dirichlet form, and Rayleigh quotient spectral-gap calculus

This module develops the $L^2(\pi)$ Hilbert-space operator calculus for classical Markov
kernels `kernelAct S`, `iterKernelAct S t`, and `cesaroKernelAct S t`, connecting reversible
self-adjointness and the polarized Dirichlet form to Poincaré inequalities and Rayleigh quotients:
1. **Stationary Weighted Hilbert Inner Product (`stationaryInner`)**:
   - Defines `stationaryInner π_prob f g = ∑ x, π_prob x * f x * g x`.
   - Proves symmetry (`stationaryInner_comm`), non-negativity (`stationaryInner_self_nonneg`),
     bilinearity (`stationaryInner_add_left`, `stationaryInner_add_right`,
     `stationaryInner_smul_left`, `stationaryInner_smul_right`, `stationaryInner_sub_left`,
     `stationaryInner_sub_right`), constant evaluation (`stationaryInner_const_left`,
     `stationaryInner_const_right`), and the $L^2(\pi)$ variance representations
     `stationaryVariance_eq_stationaryInner_centered` and
     `stationaryVariance_eq_stationaryInner_sub_sq`.
2. **Reversible Self-Adjointness of `kernelAct`, `iterKernelAct`, and `cesaroKernelAct`**:
   - Under `S.DetailedBalanced π_prob`, proves self-adjointness of `kernelAct S`
     (`stationaryInner_kernelAct_selfAdjoint`), `iterKernelAct S t`
     (`stationaryInner_iterKernelAct_selfAdjoint`), and `cesaroKernelAct S t`
     (`stationaryInner_cesaroKernelAct_selfAdjoint`), together with the reversible
     $2t$-step norm-square identity `stationaryInner_iterKernelAct_self_eq_two_mul`.
3. **Polarized Dirichlet Form (`dirichletBilinear`), Operator Identity $\mathcal{E}_S(f) = \langle f, (I - P)f\rangle_\pi$, and Rayleigh Quotient Equivalence**:
   - Defines `dirichletBilinear S π_prob f g` and proves symmetry (`dirichletBilinear_comm`),
     diagonal specialization (`dirichletBilinear_self_eq_dirichletForm`), and the reversible
     bilinear operator identity `dirichletBilinear_eq_stationaryInner_sub_kernelAct`.
   - For any stationary law `π : StationaryLaw S` (without requiring reversibility), proves
     `dirichletForm_eq_stationaryInner_sub_kernelAct`, `dirichletForm_eq_stationaryVariance_sub_cov`,
     and the exact Rayleigh-quotient characterization of the Poincaré inequality
     `poincare_iff_rayleigh_upper_bound`.
4. **Master Synthesis (`general_reversible_rayleigh_quotient_and_spectral_gap_synthesis`)**:
   - Packages the $L^2(\pi)$ inner-product calculus, reversible self-adjointness,
     Dirichlet operator identities, and Rayleigh-quotient Poincaré equivalence.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω]

/-! ## 1. Stationary Weighted Hilbert Inner Product (`stationaryInner`) on Real Observables -/

/-- Stationary weighted $L^2(\pi)$ inner product `⟨f, g⟩_π = ∑ x, π_prob x * f x * g x`
on real observables `f, g : Ω → ℝ`. -/
noncomputable def stationaryInner (π_prob : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  ∑ x : Ω, π_prob x * f x * g x

/-- Symmetry of `stationaryInner`. -/
theorem stationaryInner_comm (π_prob : Ω → ℝ) (f g : Ω → ℝ) :
    stationaryInner π_prob f g = stationaryInner π_prob g f := by
  unfold stationaryInner
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Non-negativity of the self-inner product `stationaryInner π_prob f f` when `0 ≤ π_prob`. -/
theorem stationaryInner_self_nonneg {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (f : Ω → ℝ) :
    0 ≤ stationaryInner π_prob f f := by
  unfold stationaryInner
  apply Finset.sum_nonneg
  intro x _
  have hsq : 0 ≤ f x * f x := mul_self_nonneg (f x)
  have hmul : π_prob x * f x * f x = π_prob x * (f x * f x) := by ring
  rw [hmul]
  exact mul_nonneg (hpos x) hsq

/-- Left additivity of `stationaryInner`. -/
theorem stationaryInner_add_left (π_prob : Ω → ℝ) (f₁ f₂ g : Ω → ℝ) :
    stationaryInner π_prob (fun x => f₁ x + f₂ x) g =
      stationaryInner π_prob f₁ g + stationaryInner π_prob f₂ g := by
  unfold stationaryInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Right additivity of `stationaryInner`. -/
theorem stationaryInner_add_right (π_prob : Ω → ℝ) (f g₁ g₂ : Ω → ℝ) :
    stationaryInner π_prob f (fun x => g₁ x + g₂ x) =
      stationaryInner π_prob f g₁ + stationaryInner π_prob f g₂ := by
  unfold stationaryInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Left scalar linearity of `stationaryInner`. -/
theorem stationaryInner_smul_left (π_prob : Ω → ℝ) (c : ℝ) (f g : Ω → ℝ) :
    stationaryInner π_prob (fun x => c * f x) g =
      c * stationaryInner π_prob f g := by
  unfold stationaryInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Right scalar linearity of `stationaryInner`. -/
theorem stationaryInner_smul_right (π_prob : Ω → ℝ) (c : ℝ) (f g : Ω → ℝ) :
    stationaryInner π_prob f (fun x => c * g x) =
      c * stationaryInner π_prob f g := by
  unfold stationaryInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Left subtraction linearity of `stationaryInner`. -/
theorem stationaryInner_sub_left (π_prob : Ω → ℝ) (f₁ f₂ g : Ω → ℝ) :
    stationaryInner π_prob (fun x => f₁ x - f₂ x) g =
      stationaryInner π_prob f₁ g - stationaryInner π_prob f₂ g := by
  unfold stationaryInner
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Right subtraction linearity of `stationaryInner`. -/
theorem stationaryInner_sub_right (π_prob : Ω → ℝ) (f g₁ g₂ : Ω → ℝ) :
    stationaryInner π_prob f (fun x => g₁ x - g₂ x) =
      stationaryInner π_prob f g₁ - stationaryInner π_prob f g₂ := by
  unfold stationaryInner
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Inner product with a constant function on the left equals `c * stationaryExpectation π_prob g`. -/
@[simp] theorem stationaryInner_const_left (π_prob : Ω → ℝ) (c : ℝ) (g : Ω → ℝ) :
    stationaryInner π_prob (fun _ => c) g = c * stationaryExpectation π_prob g := by
  unfold stationaryInner stationaryExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Inner product with a constant function on the right equals `c * stationaryExpectation π_prob f`. -/
@[simp] theorem stationaryInner_const_right (π_prob : Ω → ℝ) (f : Ω → ℝ) (c : ℝ) :
    stationaryInner π_prob f (fun _ => c) = c * stationaryExpectation π_prob f := by
  rw [stationaryInner_comm, stationaryInner_const_left]

/-- `stationaryVariance π_prob f` equals the self-inner product of the centered observable
`x ↦ f x - stationaryExpectation π_prob f`. -/
theorem stationaryVariance_eq_stationaryInner_centered (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    stationaryVariance π_prob f =
      stationaryInner π_prob
        (fun x => f x - stationaryExpectation π_prob f)
        (fun x => f x - stationaryExpectation π_prob f) := by
  unfold stationaryVariance stationaryInner
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- For a normalized distribution `∑ x, π_prob x = 1`,
`stationaryVariance π_prob f = stationaryInner π_prob f f - (stationaryExpectation π_prob f) ^ 2`. -/
theorem stationaryVariance_eq_stationaryInner_sub_sq
    {π_prob : Ω → ℝ} (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) :
    stationaryVariance π_prob f =
      stationaryInner π_prob f f - (stationaryExpectation π_prob f) ^ 2 := by
  rw [stationaryVariance_eq_expectation_sq_sub_sq_expectation hnorm f]
  congr 1
  unfold stationaryExpectation stationaryInner
  apply Finset.sum_congr rfl
  intro x _
  ring

/-! ## 2. Reversible Self-Adjointness of `kernelAct`, `iterKernelAct`, and `cesaroKernelAct` -/

variable [DecidableEq Ω]

/-- Under `S.DetailedBalanced π_prob`, the one-step Markov operator `kernelAct S` is
self-adjoint with respect to `stationaryInner π_prob`:
`⟨f, P g⟩_π = ⟨P f, g⟩_π`. -/
theorem stationaryInner_kernelAct_selfAdjoint
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (f g : Ω → ℝ) :
    stationaryInner π_prob f (kernelAct S g) =
      stationaryInner π_prob (kernelAct S f) g := by
  unfold stationaryInner kernelAct
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  have hax := hDB a x
  calc
    π_prob x * f x * (S.kernel a x * g a) =
        (π_prob x * S.kernel a x) * f x * g a := by ring
    _ = (π_prob a * S.kernel x a) * f x * g a := by rw [hax]
    _ = π_prob a * (S.kernel x a * f x) * g a := by ring

/-- Under `S.DetailedBalanced π_prob`, every iterate `iterKernelAct S t` is self-adjoint
with respect to `stationaryInner π_prob`. -/
theorem stationaryInner_iterKernelAct_selfAdjoint
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (t : ℕ) (f g : Ω → ℝ) :
    stationaryInner π_prob f (iterKernelAct S t g) =
      stationaryInner π_prob (iterKernelAct S t f) g := by
  unfold stationaryInner iterKernelAct
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  have hax := detailedBalanced_iterKernel S π_prob hDB t a x
  calc
    π_prob x * f x * (iterKernel S t a x * g a) =
        (π_prob x * iterKernel S t a x) * f x * g a := by ring
    _ = (π_prob a * iterKernel S t x a) * f x * g a := by rw [hax]
    _ = π_prob a * (iterKernel S t x a * f x) * g a := by ring

/-- Semigroup composition law for `iterKernelAct`:
`iterKernelAct S (s + t) f x = iterKernelAct S s (iterKernelAct S t f) x`. -/
theorem iterKernelAct_add_steps
    (S : CouplingSource Ω) (s t : ℕ) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct S (s + t) f x = iterKernelAct S s (iterKernelAct S t f) x := by
  induction s generalizing x with
  | zero =>
    rw [Nat.zero_add, iterKernelAct_zero]
  | succ s ih =>
    have hfun : iterKernelAct S (s + t) f = iterKernelAct S s (iterKernelAct S t f) := by
      ext y
      exact ih y
    rw [Nat.succ_add, iterKernelAct_succ_apply, iterKernelAct_succ_apply, hfun]

/-- Under `S.DetailedBalanced π_prob`, the $t$-step self-inner product
`⟨P^t f, P^t f⟩_π` equals the $2t$-step inner product `⟨f, P^{2t} f⟩_π`. -/
theorem stationaryInner_iterKernelAct_self_eq_two_mul
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (t : ℕ) (f : Ω → ℝ) :
    stationaryInner π_prob (iterKernelAct S t f) (iterKernelAct S t f) =
      stationaryInner π_prob f (iterKernelAct S (2 * t) f) := by
  rw [← stationaryInner_iterKernelAct_selfAdjoint S π_prob hDB t f (iterKernelAct S t f)]
  congr 1
  ext x
  rw [two_mul, iterKernelAct_add_steps]

/-- Under `S.DetailedBalanced π_prob`, the Cesàro time-average operator `cesaroKernelAct S t`
is self-adjoint with respect to `stationaryInner π_prob`. -/
theorem stationaryInner_cesaroKernelAct_selfAdjoint
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (t : ℕ) (f g : Ω → ℝ) :
    stationaryInner π_prob f (cesaroKernelAct S t g) =
      stationaryInner π_prob (cesaroKernelAct S t f) g := by
  have hright (u v : Ω → ℝ) :
      stationaryInner π_prob u (cesaroKernelAct S t v) =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), stationaryInner π_prob u (iterKernelAct S s v) := by
    unfold stationaryInner cesaroKernelAct
    simp_rw [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hright f g, stationaryInner_comm π_prob (cesaroKernelAct S t f) g, hright g f]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [stationaryInner_iterKernelAct_selfAdjoint S π_prob hDB s f g, stationaryInner_comm]

/-! ## 3. Polarized Dirichlet Form, Operator Identity $\mathcal{E}_S(f) = \langle f, (I - P)f\rangle_\pi$, and Rayleigh Quotient Calculus -/

/-- Polarized Dirichlet bilinear form on real observables `f, g : Ω → ℝ`:
`dirichletBilinear S π_prob f g = (1 / 2) ∑ a, ∑ x, π_prob x * S.kernel a x * (f a - f x) * (g a - g x)`. -/
noncomputable def dirichletBilinear
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f a - f x) * (g a - g x)

/-- Symmetry of `dirichletBilinear`. -/
theorem dirichletBilinear_comm
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f g : Ω → ℝ) :
    dirichletBilinear S π_prob f g = dirichletBilinear S π_prob g f := by
  unfold dirichletBilinear
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- At `g = f`, `dirichletBilinear S π_prob f f` equals `dirichletForm S π_prob f`. -/
@[simp] theorem dirichletBilinear_self_eq_dirichletForm
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletBilinear S π_prob f f = dirichletForm S π_prob f := by
  unfold dirichletBilinear dirichletForm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Operator representation of `dirichletForm` for any stationary law `π : StationaryLaw S`
(valid even without detailed balance):
`dirichletForm S π.prob f = stationaryInner π.prob f f - stationaryInner π.prob f (kernelAct S f)`. -/
theorem dirichletForm_eq_stationaryInner_sub_kernelAct
    (S : CouplingSource Ω) (π : StationaryLaw S) (f : Ω → ℝ) :
    dirichletForm S π.prob f =
      stationaryInner π.prob f f - stationaryInner π.prob f (kernelAct S f) := by
  have h1 :
      (∑ a : Ω, ∑ x : Ω, π.prob x * S.kernel a x * (f a) ^ 2) =
        stationaryInner π.prob f f := by
    unfold stationaryInner
    apply Finset.sum_congr rfl
    intro a _
    have hinner :
        (∑ x : Ω, π.prob x * S.kernel a x * (f a) ^ 2) =
          (∑ x : Ω, S.kernel a x * π.prob x) * (f a) ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hinner, π.stationary a]
    ring
  have h2 :
      (∑ a : Ω, ∑ x : Ω, π.prob x * S.kernel a x * (f x) ^ 2) =
        stationaryInner π.prob f f := by
    rw [Finset.sum_comm]
    unfold stationaryInner
    apply Finset.sum_congr rfl
    intro x _
    have hinner :
        (∑ a : Ω, π.prob x * S.kernel a x * (f x) ^ 2) =
          π.prob x * (∑ a : Ω, S.kernel a x) * (f x) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hinner, S.stochastic x]
    ring
  have h3 :
      (∑ a : Ω, ∑ x : Ω, π.prob x * S.kernel a x * (2 * f a * f x)) =
        2 * stationaryInner π.prob f (kernelAct S f) := by
    rw [Finset.sum_comm]
    unfold stationaryInner kernelAct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hterm (a x : Ω) :
      π.prob x * S.kernel a x * (f a - f x) ^ 2 =
        (π.prob x * S.kernel a x * (f a) ^ 2 + π.prob x * S.kernel a x * (f x) ^ 2) -
          π.prob x * S.kernel a x * (2 * f a * f x) := by ring
  unfold dirichletForm
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

/-- Inner-product form of `dirichletForm`:
`dirichletForm S π.prob f = stationaryInner π.prob f (fun x => f x - kernelAct S f x)`. -/
theorem dirichletForm_eq_stationaryInner_sub_kernelAct_right
    (S : CouplingSource Ω) (π : StationaryLaw S) (f : Ω → ℝ) :
    dirichletForm S π.prob f =
      stationaryInner π.prob f (fun x => f x - kernelAct S f x) := by
  rw [dirichletForm_eq_stationaryInner_sub_kernelAct, stationaryInner_sub_right]

/-- Under `S.DetailedBalanced π_prob`, the polarized Dirichlet form equals
`⟨f, g⟩_π - ⟨f, P g⟩_π`. -/
theorem dirichletBilinear_eq_stationaryInner_sub_kernelAct
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (f g : Ω → ℝ) :
    dirichletBilinear S π_prob f g =
      stationaryInner π_prob f g - stationaryInner π_prob f (kernelAct S g) := by
  have hstat := stationary_of_detailedBalanced S π_prob hDB
  have h1 :
      (∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f a * g a)) =
        stationaryInner π_prob f g := by
    unfold stationaryInner
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, hstat a]
    ring
  have h2 :
      (∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f x * g x)) =
        stationaryInner π_prob f g := by
    rw [Finset.sum_comm]
    unfold stationaryInner
    apply Finset.sum_congr rfl
    intro x _
    have hinner :
        (∑ a : Ω, π_prob x * S.kernel a x * (f x * g x)) =
          π_prob x * (∑ a : Ω, S.kernel a x) * (f x * g x) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hinner, S.stochastic x]
    ring
  have h3 :
      (∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f x * g a)) =
        stationaryInner π_prob f (kernelAct S g) := by
    rw [Finset.sum_comm]
    unfold stationaryInner kernelAct
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h4 :
      (∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f a * g x)) =
        stationaryInner π_prob f (kernelAct S g) := by
    rw [stationaryInner_kernelAct_selfAdjoint S π_prob hDB f g, Finset.sum_comm]
    unfold stationaryInner kernelAct
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hterm (a x : Ω) :
      π_prob x * S.kernel a x * (f a - f x) * (g a - g x) =
        (π_prob x * S.kernel a x * (f a * g a) + π_prob x * S.kernel a x * (f x * g x)) -
          (π_prob x * S.kernel a x * (f x * g a) + π_prob x * S.kernel a x * (f a * g x)) := by
    ring
  unfold dirichletBilinear
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- Inner-product form of `dirichletBilinear` under `S.DetailedBalanced π_prob`:
`dirichletBilinear S π_prob f g = stationaryInner π_prob f (fun x => g x - kernelAct S g x)`. -/
theorem dirichletBilinear_eq_stationaryInner_sub_kernelAct_right
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (f g : Ω → ℝ) :
    dirichletBilinear S π_prob f g =
      stationaryInner π_prob f (fun x => g x - kernelAct S g x) := by
  rw [dirichletBilinear_eq_stationaryInner_sub_kernelAct S π_prob hDB,
    stationaryInner_sub_right]

/-- Shift invariance of `dirichletForm` under subtracting a constant `c`. -/
theorem dirichletForm_shift_const
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f : Ω → ℝ) (c : ℝ) :
    dirichletForm S π_prob (fun x => f x - c) = dirichletForm S π_prob f := by
  unfold dirichletForm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact covariance decomposition of `dirichletForm`:
`dirichletForm S π.prob f = stationaryVariance π.prob f - (stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2)`. -/
theorem dirichletForm_eq_stationaryVariance_sub_cov
    (S : CouplingSource Ω) (π : StationaryLaw S) (f : Ω → ℝ) :
    dirichletForm S π.prob f =
      stationaryVariance π.prob f -
        (stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2) := by
  rw [dirichletForm_eq_stationaryInner_sub_kernelAct S π f,
    stationaryVariance_eq_stationaryInner_sub_sq π.normalized f]
  ring

/-- Exact equivalence between the Poincaré inequality with spectral gap `γ` and the
Rayleigh covariance upper bound with constant `1 - γ`:
`γ * stationaryVariance π.prob f ≤ dirichletForm S π.prob f ↔ stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2 ≤ (1 - γ) * stationaryVariance π.prob f`. -/
theorem poincare_iff_rayleigh_upper_bound
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (f : Ω → ℝ) :
    γ * stationaryVariance π.prob f ≤ dirichletForm S π.prob f ↔
      stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2 ≤
        (1 - γ) * stationaryVariance π.prob f := by
  rw [dirichletForm_eq_stationaryVariance_sub_cov S π f]
  constructor <;> intro h <;> linarith

/-- Under `coalescingSource`, `stationaryInner π_prob f (kernelAct (coalescingSource ...) g)`
factors as `stationaryExpectation π_prob f * stationaryExpectation π_prob g`. -/
@[simp] theorem stationaryInner_kernelAct_coalescingSource
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (f g : Ω → ℝ) :
    stationaryInner π_prob f (kernelAct (coalescingSource π_prob hpos hsum) g) =
      stationaryExpectation π_prob f * stationaryExpectation π_prob g := by
  have hfun :
      kernelAct (coalescingSource π_prob hpos hsum) g =
        fun _ => stationaryExpectation π_prob g := by
    ext x
    rfl
  rw [hfun, stationaryInner_const_right, mul_comm]

/-- Convex linearity of `stationaryInner π_prob f (kernelAct ... g)` under `twoWaySource`. -/
theorem stationaryInner_kernelAct_twoWaySource
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π_prob : Ω → ℝ) (f g : Ω → ℝ) :
    stationaryInner π_prob f (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) g) =
      (1 - α) * stationaryInner π_prob f (kernelAct S₀ g) +
        α * stationaryInner π_prob f (kernelAct S₁ g) := by
  have hfun :
      kernelAct (twoWaySource S₀ S₁ α hα0 hα1) g =
        fun x => (1 - α) * kernelAct S₀ g x + α * kernelAct S₁ g x := by
    ext x
    exact kernelAct_twoWaySource S₀ S₁ α hα0 hα1 g x
  rw [hfun, stationaryInner_add_right, stationaryInner_smul_right, stationaryInner_smul_right]

/-! ## 4. Master Synthesis Theorem -/

/-- Master synthesis theorem for `stationaryInner`, reversible self-adjointness of
`kernelAct`/`iterKernelAct`/`cesaroKernelAct`, `dirichletBilinear` operator representation,
and Rayleigh-quotient Poincaré equivalence. -/
theorem general_reversible_rayleigh_quotient_and_spectral_gap_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (γ : ℝ) (t : ℕ) (f g : Ω → ℝ) :
    (stationaryVariance π.prob f =
       stationaryInner π.prob
         (fun x => f x - stationaryExpectation π.prob f)
         (fun x => f x - stationaryExpectation π.prob f) ∧
     stationaryVariance π.prob f =
       stationaryInner π.prob f f - (stationaryExpectation π.prob f) ^ 2) ∧
    (S.DetailedBalanced π.prob →
      stationaryInner π.prob f (kernelAct S g) = stationaryInner π.prob (kernelAct S f) g ∧
      stationaryInner π.prob f (iterKernelAct S t g) =
        stationaryInner π.prob (iterKernelAct S t f) g ∧
      stationaryInner π.prob (iterKernelAct S t f) (iterKernelAct S t f) =
        stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
      stationaryInner π.prob f (cesaroKernelAct S t g) =
        stationaryInner π.prob (cesaroKernelAct S t f) g ∧
      dirichletBilinear S π.prob f g =
        stationaryInner π.prob f g - stationaryInner π.prob f (kernelAct S g)) ∧
    (dirichletBilinear S π.prob f f = dirichletForm S π.prob f ∧
     dirichletForm S π.prob f =
       stationaryInner π.prob f f - stationaryInner π.prob f (kernelAct S f) ∧
     dirichletForm S π.prob f =
       stationaryInner π.prob f (fun x => f x - kernelAct S f x) ∧
     (γ * stationaryVariance π.prob f ≤ dirichletForm S π.prob f ↔
       stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2 ≤
         (1 - γ) * stationaryVariance π.prob f)) :=
  ⟨⟨stationaryVariance_eq_stationaryInner_centered π.prob f,
    stationaryVariance_eq_stationaryInner_sub_sq π.normalized f⟩,
   fun hDB =>
     ⟨stationaryInner_kernelAct_selfAdjoint S π.prob hDB f g,
      stationaryInner_iterKernelAct_selfAdjoint S π.prob hDB t f g,
      stationaryInner_iterKernelAct_self_eq_two_mul S π.prob hDB t f,
      stationaryInner_cesaroKernelAct_selfAdjoint S π.prob hDB t f g,
      dirichletBilinear_eq_stationaryInner_sub_kernelAct S π.prob hDB f g⟩,
   ⟨dirichletBilinear_self_eq_dirichletForm S π.prob f,
    dirichletForm_eq_stationaryInner_sub_kernelAct S π f,
    dirichletForm_eq_stationaryInner_sub_kernelAct_right S π f,
    poincare_iff_rayleigh_upper_bound S π γ f⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (stationaryInner
   stationaryInner_comm
   stationaryInner_self_nonneg
   stationaryInner_add_left
   stationaryInner_add_right
   stationaryInner_smul_left
   stationaryInner_smul_right
   stationaryInner_sub_left
   stationaryInner_sub_right
   stationaryInner_const_left
   stationaryInner_const_right
   stationaryVariance_eq_stationaryInner_centered
   stationaryVariance_eq_stationaryInner_sub_sq
   stationaryInner_kernelAct_selfAdjoint
   stationaryInner_iterKernelAct_selfAdjoint
   iterKernelAct_add_steps
   stationaryInner_iterKernelAct_self_eq_two_mul
   stationaryInner_cesaroKernelAct_selfAdjoint
   dirichletBilinear
   dirichletBilinear_comm
   dirichletBilinear_self_eq_dirichletForm
   dirichletForm_eq_stationaryInner_sub_kernelAct
   dirichletForm_eq_stationaryInner_sub_kernelAct_right
   dirichletBilinear_eq_stationaryInner_sub_kernelAct
   dirichletBilinear_eq_stationaryInner_sub_kernelAct_right
   dirichletForm_shift_const
   dirichletForm_eq_stationaryVariance_sub_cov
   poincare_iff_rayleigh_upper_bound
   stationaryInner_kernelAct_coalescingSource
   stationaryInner_kernelAct_twoWaySource
   general_reversible_rayleigh_quotient_and_spectral_gap_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (stationaryInner
   stationaryInner_comm
   stationaryInner_self_nonneg
   stationaryInner_add_left
   stationaryInner_add_right
   stationaryInner_smul_left
   stationaryInner_smul_right
   stationaryInner_sub_left
   stationaryInner_sub_right
   stationaryInner_const_left
   stationaryInner_const_right
   stationaryVariance_eq_stationaryInner_centered
   stationaryVariance_eq_stationaryInner_sub_sq
   stationaryInner_kernelAct_selfAdjoint
   stationaryInner_iterKernelAct_selfAdjoint
   iterKernelAct_add_steps
   stationaryInner_iterKernelAct_self_eq_two_mul
   stationaryInner_cesaroKernelAct_selfAdjoint
   dirichletBilinear
   dirichletBilinear_comm
   dirichletBilinear_self_eq_dirichletForm
   dirichletForm_eq_stationaryInner_sub_kernelAct
   dirichletForm_eq_stationaryInner_sub_kernelAct_right
   dirichletBilinear_eq_stationaryInner_sub_kernelAct
   dirichletBilinear_eq_stationaryInner_sub_kernelAct_right
   dirichletForm_shift_const
   dirichletForm_eq_stationaryVariance_sub_cov
   poincare_iff_rayleigh_upper_bound
   stationaryInner_kernelAct_coalescingSource
   stationaryInner_kernelAct_twoWaySource
   general_reversible_rayleigh_quotient_and_spectral_gap_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
