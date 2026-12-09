import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEParameters
set_option backward.isDefEq.respectTransparency false
/-!
Finite sparse-route parameters and numerical error induction only. The actual
precision reads rational input arrays/time/tolerance, never a real exponential
or a solver-success certificate. The local sequence theorem takes explicit
ordinary numerical recurrences; it does not assert that an unconnected
SparseStep implementation satisfies them. No actual solver or final original-
input accuracy endpoint is defined here.

The exact triangular accumulation is kept as a real j*(j-1)/2 expression,
avoiding Nat truncated-subtraction endpoints. At M=2^k the signed physical
time relation tau*M=T and its absolute-value version close the desired
M*(1+|T|)*sigma budget. The small-step operator bound uses the existing
actual original-array finite B/k consumer. Zero dimension and precision
zero remain valid; tolerance positivity is required only for the automatic
budget claims. No CPU/bit-cost theorem is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseBootstrap

open Matrix
open BoundaryMajoranaSparseGenerator (Input n)
open scoped Classical Matrix.Norms.L2Operator

/-- Actual number of equal small-time steps, always at least one. -/
def steps (x : Input) (T : ℚ) : ℕ := 2^(BoundaryMajoranaODEParameters.k x T)

theorem steps_pos (x : Input) (T : ℚ) : 0 < steps x T := by
  unfold steps
  positivity

theorem steps_one_le (x : Input) (T : ℚ) : 1 ≤ steps x T := steps_pos x T

def sparsePrecision (x : Input) (T eps : ℚ) : ℕ :=
  FilteredEvolution.Clock.dyadicBits
    (16*(steps x T : ℚ)*(1+|T|)*((2*n x+2 : ℕ) : ℚ)/min eps 1)

/-- Stable finite producer API for the actual sparse-data adapter. -/
abbrev precision (x : Input) (T eps : ℚ) : ℕ := sparsePrecision x T eps

def sigmaRat (d p : ℕ) : ℚ := ((d+2 : ℕ) : ℚ)/(2 : ℚ)^p

noncomputable def sigma (d p : ℕ) : ℝ := ((d : ℝ)+2)/(2 : ℝ)^p

noncomputable def sigmaReal (x : Input) (T eps : ℚ) : ℝ :=
  sigma (2*n x) (precision x T eps)

theorem sigmaReal_formula (x : Input) (T eps : ℚ) :
    sigmaReal x T eps=((2*n x+2 : ℕ) : ℝ)/(2 : ℝ)^(precision x T eps) := by
  simp only [sigmaReal,sigma,Nat.cast_add,Nat.cast_ofNat]

theorem sigma_cast (d p : ℕ) : (sigmaRat d p : ℝ)=sigma d p := by
  unfold sigmaRat sigma
  push_cast
  rfl

theorem sigmaRat_nonneg (d p : ℕ) : 0 ≤ sigmaRat d p := by unfold sigmaRat; positivity
theorem sigma_nonneg (d p : ℕ) : 0 ≤ sigma d p := by unfold sigma; positivity

theorem inverseScale_le_sigma (d p : ℕ) : 1/(2 : ℝ)^p ≤ sigma d p := by
  unfold sigma
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem rho_le_sigma (d p : ℕ) : BoundaryMajoranaDoublingStability.rho d p ≤ sigma d p := by
  unfold BoundaryMajoranaDoublingStability.rho sigma
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The stronger rational budget retains min(eps,1). -/
theorem combined_budget_rat (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    (steps x T : ℚ)*(1+|T|)*sigmaRat (2*n x) (sparsePrecision x T eps) ≤ min eps 1/16 := by
  have hu : (0 : ℚ) < min eps 1 := lt_min heps (by norm_num)
  have hb := FilteredEvolution.Clock.dyadicBits_bound
    (16*(steps x T : ℚ)*(1+|T|)*((2*n x+2 : ℕ) : ℚ)/min eps 1)
  change _ ≤ (2 : ℚ)^(sparsePrecision x T eps) at hb
  have hh := (div_le_iff₀ hu).mp hb
  let a : ℚ := (steps x T : ℚ)*(1+|T|)*((2*n x+2 : ℕ) : ℚ)
  calc
    _ = a/(2 : ℚ)^(sparsePrecision x T eps) := by dsimp [a,sigmaRat]; ring
    _ ≤ min eps 1/16 := by
      apply (div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ)^(sparsePrecision x T eps))).mpr
      dsimp only [a]
      nlinarith

theorem steps_sigma_budget_rat (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    (steps x T : ℚ)*sigmaRat (2*n x) (sparsePrecision x T eps) ≤ 1/16 := by
  have hs := sigmaRat_nonneg (2*n x) (sparsePrecision x T eps)
  have hm : (0 : ℚ) ≤ (steps x T : ℚ) := Nat.cast_nonneg _
  have hp := mul_nonneg (mul_nonneg hm hs) (abs_nonneg T)
  have hle : (steps x T : ℚ)*sigmaRat (2*n x) (sparsePrecision x T eps) ≤
      (steps x T : ℚ)*(1+|T|)*sigmaRat (2*n x) (sparsePrecision x T eps) := by nlinarith
  exact hle.trans ((combined_budget_rat x T eps heps).trans
    (div_le_div_of_nonneg_right (min_le_right eps 1) (by norm_num)))

theorem combined_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    (steps x T : ℝ)*(1+|(T : ℝ)|)*sigma (2*n x) (sparsePrecision x T eps) ≤ (eps : ℝ)/16 := by
  have hh := (combined_budget_rat x T eps heps).trans
    (div_le_div_of_nonneg_right (min_le_left eps 1) (by norm_num))
  have hr := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hr
  rw [sigma_cast] at hr
  exact hr

theorem steps_sigma_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    (steps x T : ℝ)*sigma (2*n x) (sparsePrecision x T eps) ≤ 1/16 := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (steps_sigma_budget_rat x T eps heps)
  push_cast at hh
  rw [sigma_cast] at hh
  exact hh

theorem sigmaReal_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    (steps x T : ℝ)*sigmaReal x T eps ≤ 1/16 :=
  steps_sigma_budget x T eps heps

theorem endpoint_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    (steps x T : ℝ)*(1+|(T : ℝ)|)*sigmaReal x T eps ≤ (eps : ℝ)/16 :=
  combined_budget x T eps heps

theorem time_steps_rat (x : Input) (T : ℚ) :
    BoundaryMajoranaODEParameters.smallTime x T*(steps x T : ℚ)=T := by
  unfold BoundaryMajoranaODEParameters.smallTime steps
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact div_mul_cancel₀ T (by positivity)

theorem time_steps (x : Input) (T : ℚ) :
    (BoundaryMajoranaODEParameters.smallTime x T : ℝ)*(steps x T : ℝ)=(T : ℝ) := by
  have hh := congrArg (fun q : ℚ => (q : ℝ)) (time_steps_rat x T)
  push_cast at hh
  exact hh

theorem abs_time_steps (x : Input) (T : ℚ) :
    |(BoundaryMajoranaODEParameters.smallTime x T : ℝ)| *(steps x T : ℝ)=|(T : ℝ)| := by
  have hm : (0 : ℝ) < (steps x T : ℝ) := by exact_mod_cast steps_pos x T
  calc
    _ = |(BoundaryMajoranaODEParameters.smallTime x T : ℝ)*(steps x T : ℝ)| := by
      rw [abs_mul,abs_of_pos hm]
    _ = _ := congrArg abs (time_steps x T)

theorem small_step_norm (x : Input) (T : ℚ) :
    ‖(BoundaryMajoranaODEParameters.smallTime x T : ℝ) •
      BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ 1/2 :=
  BoundaryMajoranaODEParameters.actual_smallStep_norm x T

section NumericalRecurrences

/-- A local numerical lemma, not an assumed successful solver. The initial
errors and two one-step inequalities must be proved for an actual consumer. -/
theorem recurrence_bounds (σ θ q ρ : ℝ) (hθ : 0 ≤ θ)
    (eu ev : ℕ → ℝ) (hu0 : eu 0=0) (hv0 : ev 0=0)
    (hu : ∀ j, eu (j+1) ≤ eu j+σ)
    (hv : ∀ j, ev (j+1) ≤ ev j+θ*eu j+θ*q+ρ) :
    ∀ j, eu j ≤ (j : ℝ)*σ ∧
      ev j ≤ (j : ℝ)*ρ+(j : ℝ)*θ*q+θ*σ*(j : ℝ)*((j : ℝ)-1)/2 := by
  intro j
  induction j with
  | zero => simp only [hu0,hv0,Nat.cast_zero,zero_mul,mul_zero,zero_div,zero_add,le_refl,and_self]
  | succ j ih =>
    constructor
    · calc
        _ ≤ eu j+σ := hu j
        _ ≤ (j : ℝ)*σ+σ := add_le_add ih.1 le_rfl
        _ = ((j+1 : ℕ) : ℝ)*σ := by push_cast; ring
    · calc
        _ ≤ ev j+θ*eu j+θ*q+ρ := hv j
        _ ≤ ((j : ℝ)*ρ+(j : ℝ)*θ*q+θ*σ*(j : ℝ)*((j : ℝ)-1)/2)+
            θ*((j : ℝ)*σ)+θ*q+ρ := by
          exact add_le_add (add_le_add
            (add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 hθ)) le_rfl) le_rfl
        _ = ((j+1 : ℕ) : ℝ)*ρ+((j+1 : ℕ) : ℝ)*θ*q+
            θ*σ*((j+1 : ℕ) : ℝ)*(((j+1 : ℕ) : ℝ)-1)/2 := by push_cast; ring

/-- Finite-horizon version for an actual solver. No one-step estimate is
required outside j<M, where its own old-state norm invariant is available. -/
theorem recurrence_bounds_upto (M : ℕ) (σ θ q ρ : ℝ) (hθ : 0 ≤ θ)
    (eu ev : ℕ → ℝ) (hu0 : eu 0=0) (hv0 : ev 0=0)
    (hu : ∀ j, j < M → eu (j+1) ≤ eu j+σ)
    (hv : ∀ j, j < M → ev (j+1) ≤ ev j+θ*eu j+θ*q+ρ) :
    ∀ j, j ≤ M → eu j ≤ (j : ℝ)*σ ∧
      ev j ≤ (j : ℝ)*ρ+(j : ℝ)*θ*q+θ*σ*(j : ℝ)*((j : ℝ)-1)/2 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [hu0,hv0,Nat.cast_zero,zero_mul,mul_zero,zero_div,zero_add,le_refl,and_self]
  | succ j ih =>
    intro hj
    have hjM : j < M := by omega
    have hold := ih (by omega : j ≤ M)
    constructor
    · calc
        _ ≤ eu j+σ := hu j hjM
        _ ≤ (j : ℝ)*σ+σ := add_le_add hold.1 le_rfl
        _ = ((j+1 : ℕ) : ℝ)*σ := by push_cast; ring
    · calc
        _ ≤ ev j+θ*eu j+θ*q+ρ := hv j hjM
        _ ≤ ((j : ℝ)*ρ+(j : ℝ)*θ*q+θ*σ*(j : ℝ)*((j : ℝ)-1)/2)+
            θ*((j : ℝ)*σ)+θ*q+ρ := by
          exact add_le_add (add_le_add
            (add_le_add hold.2 (mul_le_mul_of_nonneg_left hold.1 hθ)) le_rfl) le_rfl
        _ = ((j+1 : ℕ) : ℝ)*ρ+((j+1 : ℕ) : ℝ)*θ*q+
            θ*σ*((j+1 : ℕ) : ℝ)*(((j+1 : ℕ) : ℝ)-1)/2 := by push_cast; ring

/-- At an integer endpoint M>=1, q<=sigma and rho<=sigma absorb the exact
triangular term into M*(1+theta*M)*sigma. -/
theorem endpoint_bound (M : ℕ) (hM : 1 ≤ M) (σ θ q ρ : ℝ)
    (hσ : 0 ≤ σ) (hθ : 0 ≤ θ) (hq : q ≤ σ) (hρ : ρ ≤ σ)
    (ev : ℕ → ℝ)
    (hev : ev M ≤ (M : ℝ)*ρ+(M : ℝ)*θ*q+
      θ*σ*(M : ℝ)*((M : ℝ)-1)/2) :
    ev M ≤ (M : ℝ)*(1+θ*(M : ℝ))*σ := by
  have hm0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hm1 : (0 : ℝ) ≤ (M : ℝ)-1 := by linarith
  have ht : 0 ≤ θ*σ*(M : ℝ)*((M : ℝ)-1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hθ hσ) hm0) hm1
  have hhalf : θ*σ*(M : ℝ)*((M : ℝ)-1)/2 ≤ θ*σ*(M : ℝ)*((M : ℝ)-1) := by linarith
  calc
    _ ≤ (M : ℝ)*ρ+(M : ℝ)*θ*q+θ*σ*(M : ℝ)*((M : ℝ)-1)/2 := hev
    _ ≤ (M : ℝ)*σ+(M : ℝ)*θ*σ+θ*σ*(M : ℝ)*((M : ℝ)-1) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hρ hm0)
        (mul_le_mul_of_nonneg_left hq (mul_nonneg hm0 hθ))) hhalf
    _ = (M : ℝ)*(1+θ*(M : ℝ))*σ := by ring

end NumericalRecurrences

/-- The actual finite parameter schedule closes any PROVED recurrences of
this shape. Establishing them for the forthcoming SparseStep remains a
separate actual-consumer obligation, not a supplied original-input law. -/
theorem parameter_recurrence_budget (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (eu ev : ℕ → ℝ) (hu0 : eu 0=0) (hv0 : ev 0=0)
    (hu : ∀ j, j < steps x T → eu (j+1) ≤ eu j+sigma (2*n x) (sparsePrecision x T eps))
    (hv : ∀ j, j < steps x T → ev (j+1) ≤ ev j+
      |(BoundaryMajoranaODEParameters.smallTime x T : ℝ)| *eu j+
      |(BoundaryMajoranaODEParameters.smallTime x T : ℝ)|/(2 : ℝ)^(sparsePrecision x T eps)+
      BoundaryMajoranaDoublingStability.rho (2*n x) (sparsePrecision x T eps)) :
    eu (steps x T) ≤ 1/16 ∧ ev (steps x T) ≤ (eps : ℝ)/16 := by
  have hh := recurrence_bounds_upto (steps x T) (sigma (2*n x) (sparsePrecision x T eps))
    |(BoundaryMajoranaODEParameters.smallTime x T : ℝ)|
    (1/(2 : ℝ)^(sparsePrecision x T eps))
    (BoundaryMajoranaDoublingStability.rho (2*n x) (sparsePrecision x T eps))
    (abs_nonneg _) eu ev hu0 hv0 hu (by
      intro j hj
      simpa only [div_eq_mul_inv,one_mul] using hv j hj) (steps x T) le_rfl
  constructor
  · exact hh.1.trans (steps_sigma_budget x T eps heps)
  · have he := endpoint_bound (steps x T) (steps_one_le x T)
      (sigma (2*n x) (sparsePrecision x T eps))
      |(BoundaryMajoranaODEParameters.smallTime x T : ℝ)|
      (1/(2 : ℝ)^(sparsePrecision x T eps))
      (BoundaryMajoranaDoublingStability.rho (2*n x) (sparsePrecision x T eps))
      (sigma_nonneg _ _) (abs_nonneg _) (inverseScale_le_sigma _ _) (rho_le_sigma _ _) ev hh.2
    rw [abs_time_steps] at he
    exact he.trans (combined_budget x T eps heps)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseBootstrap
