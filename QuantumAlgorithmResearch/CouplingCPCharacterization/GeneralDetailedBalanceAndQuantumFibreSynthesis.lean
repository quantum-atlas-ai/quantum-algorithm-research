import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Involution symmetry, classical detailed balance, KMS diagonal duality, and two-copy amplitude reversibility

This module establishes the adjoint, detailed-balance, and Hilbert–Schmidt symmetry
structure of the stationary-ratio quantum lift `weightedLift S π`:
1. **Unconditional involution & Hermitian symmetry**:
   - Using pair-exchange symmetry `S.symmetric a b x y : S.coupling b a y x = S.coupling a b x y`
     and real positivity of `sourceAmplitude π`, `weightedLift S π` commutes with both
     matrix transpose (`weightedLift_transpose`) and conjugate transpose
     (`weightedLift_conjTranspose`), and preserves Hermitian matrices (`weightedLift_isHermitian`)
     for **every** `S : CouplingSource Ω` and `π : StationaryLaw S`, even when `S` is
     non-reversible.
2. **Classical one-copy detailed balance (`CouplingSource.DetailedBalanced`)**:
   - Defines `S.DetailedBalanced π_prob : ∀ a x, π_prob x * S.kernel a x = π_prob a * S.kernel x a`.
   - Proves that detailed balance implies stationarity (`stationary_of_detailedBalanced`)
     and packages `stationaryLawOfDetailedBalance`.
   - Proves closure of `DetailedBalanced` under `identitySource`, `coalescingSource`,
     `independentSource`, `swapSource3`, `convexSource`, `twoWaySource`, `lazySource`,
     and `refreshSource`.
   - Proves KMS diagonal basis symmetry (`weightedLift_diagonal_kms_symmetry`).
3. **Two-copy amplitude reversibility (`CouplingSource.AmplitudeReversible`) & Hilbert–Schmidt self-adjointness**:
   - Defines two-copy product reversibility
     `S.AmplitudeReversible π_prob : ∀ a b x y, (π_prob x * π_prob y) * S.coupling a b x y = (π_prob a * π_prob b) * S.coupling x y a b`.
   - Proves closure under `identitySource`, `swapSource3`, `twoWaySource`, and `lazySource`.
   - Proves symmetry of the `weightedLift` superoperator kernel
     (`weightedLift_kernel_symm_of_amplitudeReversible`), matrix-unit symmetry
     (`weightedLift_single_entry_symm_of_amplitudeReversible`), and Hilbert–Schmidt
     self-adjointness (`trace_conjTranspose_weightedLift_mul_eq`).
   - Synthesizes detailed-balance preservation, Hermitian preservation, KMS diagonal
     symmetry, complete positivity, and quantitative step complexity for `refreshSource`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Unconditional involution & Hermitian symmetry of `weightedLift` -/

/-- Every entry of `S.coupling` cast to `ℂ` is invariant under `star`. -/
@[simp] theorem star_ofReal_coupling (S : CouplingSource Ω) (a b x y : Ω) :
    star (S.coupling a b x y : ℂ) = (S.coupling a b x y : ℂ) := by
  simp

/-- The real-valued superoperator weight of `weightedLift S π` from `(a, b)` to `(x, y)`
is invariant under Complex `star`. -/
@[simp] theorem weightedLift_weight_star {S : CouplingSource Ω} (π : StationaryLaw S)
    (a b x y : Ω) :
    star (((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ)) =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) := by
  simp [sourceAmplitude]

/-- Unconditional transpose equivariance of `weightedLift S π`: holds for every
coupling `S` and stationary law `π` by two-copy exchange symmetry `S.symmetric`. -/
theorem weightedLift_transpose (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    (weightedLift S π A).transpose = weightedLift S π A.transpose := by
  ext x y
  simp only [Matrix.transpose_apply, weightedLift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [S.symmetric a b x y]
  ring

/-- Unconditional conjugate-transpose (`†`) equivariance of `weightedLift S π`:
holds for every coupling `S` and stationary law `π`. -/
theorem weightedLift_conjTranspose (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    (weightedLift S π A).conjTranspose = weightedLift S π A.conjTranspose := by
  ext x y
  simp only [Matrix.conjTranspose_apply, weightedLift, star_sum, star_mul,
    star_div₀, sourceAmplitude_star, star_ofReal_coupling]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [S.symmetric a b x y]
  ring

/-- `weightedLift S π` preserves Hermitian matrices unconditionally. -/
theorem weightedLift_isHermitian (S : CouplingSource Ω) (π : StationaryLaw S)
    {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (weightedLift S π A).IsHermitian := by
  rw [Matrix.IsHermitian, weightedLift_conjTranspose, hA.eq]

/-- Every iterate `(weightedLift S π)^[t]` preserves Hermitian matrices unconditionally. -/
theorem weightedLift_iter_isHermitian (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (((weightedLift S π)^[t]) A).IsHermitian := by
  induction t with
  | zero => exact hA
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact weightedLift_isHermitian S π ih

/-! ## 2. Classical one-copy detailed balance, combinator closure, and KMS diagonal symmetry -/

/-- Classical one-copy detailed balance of `S.kernel` with respect to `π_prob`. -/
def CouplingSource.DetailedBalanced (S : CouplingSource Ω) (π_prob : Ω → ℝ) : Prop :=
  ∀ a x : Ω, π_prob x * S.kernel a x = π_prob a * S.kernel x a

/-- Namespace alias `SourcePair.DetailedBalanced` for `CouplingSource.DetailedBalanced`. -/
abbrev SourcePair.DetailedBalanced (S : CouplingSource Ω) (π_prob : Ω → ℝ) : Prop :=
  S.DetailedBalanced π_prob

/-- Top-level alias `DetailedBalanced` in `QuantumAlgorithmResearch.CouplingCPCharacterization.General`. -/
abbrev DetailedBalanced (S : CouplingSource Ω) (π_prob : Ω → ℝ) : Prop :=
  S.DetailedBalanced π_prob

/-- Detailed balance implies one-copy stationarity `∑ x, π_prob x * S.kernel a x = π_prob a`. -/
theorem stationary_of_detailedBalanced (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (a : Ω) :
    ∑ x : Ω, π_prob x * S.kernel a x = π_prob a := by
  calc
    ∑ x : Ω, π_prob x * S.kernel a x = ∑ x : Ω, π_prob a * S.kernel x a :=
      Finset.sum_congr rfl (fun x _ => hDB a x)
    _ = π_prob a * ∑ x : Ω, S.kernel x a := by rw [← Finset.mul_sum]
    _ = π_prob a := by rw [S.stochastic a, mul_one]

/-- Detailed balance implies `StationaryLaw.stationary` (`∑ x, S.kernel a x * π_prob x = π_prob a`). -/
theorem stationary_mul_comm_of_detailedBalanced (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (a : Ω) :
    ∑ x : Ω, S.kernel a x * π_prob x = π_prob a := by
  simpa only [mul_comm] using stationary_of_detailedBalanced S π_prob hDB a

/-- Canonical `StationaryLaw S` constructed from a positive normalized distribution
satisfying detailed balance. -/
def stationaryLawOfDetailedBalance (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1)
    (hDB : S.DetailedBalanced π_prob) : StationaryLaw S where
  prob := π_prob
  positive := hpos
  normalized := hnorm
  stationary := stationary_mul_comm_of_detailedBalanced S π_prob hDB

/-- `identitySource` satisfies detailed balance with respect to every distribution `π_prob`. -/
theorem detailedBalanced_identitySource (π_prob : Ω → ℝ) :
    (identitySource (Ω := Ω)).DetailedBalanced π_prob := by
  intro a x
  dsimp [identitySource]
  by_cases hax : a = x
  · subst hax; rfl
  · have hxa : x ≠ a := Ne.symm hax
    simp [hax, hxa]

/-- `coalescingSource` satisfies detailed balance with respect to its refresh law `π_prob`. -/
theorem detailedBalanced_coalescingSource (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1) :
    (coalescingSource π_prob hpos hnorm).DetailedBalanced π_prob := by
  intro a x
  dsimp [coalescingSource]
  exact mul_comm (π_prob x) (π_prob a)

/-- `independentSource` satisfies detailed balance with respect to its refresh law `π_prob`. -/
theorem detailedBalanced_independentSource (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1) :
    (independentSource π_prob hpos hnorm).DetailedBalanced π_prob := by
  intro a x
  dsimp [independentSource]
  exact mul_comm (π_prob x) (π_prob a)

/-- `swapSource3` satisfies detailed balance with respect to the uniform law on `Fin 3`. -/
theorem detailedBalanced_swapSource3 :
    swapSource3.DetailedBalanced (fun _ : Fin 3 => (1 : ℝ) / 3) := by
  intro a x
  rfl

/-- Same-kernel convex combinations `convexSource` preserve `DetailedBalanced`. -/
theorem detailedBalanced_convexSource {S₀ S₁ : CouplingSource Ω} {π_prob : Ω → ℝ}
    (hkernel : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hDB : S₀.DetailedBalanced π_prob) :
    (convexSource S₀ S₁ hkernel ε hε0 hε1).DetailedBalanced π_prob :=
  hDB

/-- General two-way convex combinations `twoWaySource` preserve `DetailedBalanced`. -/
theorem detailedBalanced_twoWaySource {S₀ S₁ : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB₀ : S₀.DetailedBalanced π_prob) (hDB₁ : S₁.DetailedBalanced π_prob) :
    (twoWaySource S₀ S₁ α hα0 hα1).DetailedBalanced π_prob := by
  intro a x
  dsimp [twoWaySource]
  have h0 := hDB₀ a x
  have h1 := hDB₁ a x
  linear_combination (1 - α) * h0 + α * h1

/-- Lazy couplings `lazySource` preserve `DetailedBalanced`. -/
theorem detailedBalanced_lazySource {S : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π_prob) :
    (lazySource S α hα0 hα1).DetailedBalanced π_prob :=
  detailedBalanced_twoWaySource α hα0 hα1 (detailedBalanced_identitySource π_prob) hDB

/-- Coalescing-refresh perturbations `refreshSource` preserve `DetailedBalanced`. -/
theorem detailedBalanced_refreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π.prob) :
    (refreshSource S π α hα0 hα1).DetailedBalanced π.prob :=
  detailedBalanced_twoWaySource α hα0 hα1 hDB
    (detailedBalanced_coalescingSource π.prob π.positive π.normalized)

/-- Diagonal KMS / GNS symmetry of `weightedLift S π` on stationary-weighted diagonal
matrix units `Matrix.single x x (π.prob x : ℂ)`. -/
theorem weightedLift_diagonal_kms_symmetry (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (a x : Ω) :
    weightedLift S π (Matrix.single x x (π.prob x : ℂ)) a a =
      weightedLift S π (Matrix.single a a (π.prob a : ℂ)) x x := by
  rw [weightedLift_diagonal, weightedLift_diagonal]
  simp only [Matrix.single_apply, and_self, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hx : (π.prob x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive x)
  have ha : (π.prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive a)
  have h_db : (π.prob x : ℂ) * (S.kernel a x : ℂ) = (π.prob a : ℂ) * (S.kernel x a : ℂ) := by
    exact_mod_cast hDB a x
  calc
    (π.prob a : ℂ) / (π.prob x : ℂ) * (S.kernel x a : ℂ) * (π.prob x : ℂ) =
        ((π.prob a : ℂ) / (π.prob x : ℂ) * (π.prob x : ℂ)) * (S.kernel x a : ℂ) := by ring
    _ = (π.prob a : ℂ) * (S.kernel x a : ℂ) := by rw [div_mul_cancel₀ _ hx]
    _ = (π.prob x : ℂ) * (S.kernel a x : ℂ) := h_db.symm
    _ = ((π.prob x : ℂ) / (π.prob a : ℂ) * (π.prob a : ℂ)) * (S.kernel a x : ℂ) := by
        rw [div_mul_cancel₀ _ ha]
    _ = (π.prob x : ℂ) / (π.prob a : ℂ) * (S.kernel a x : ℂ) * (π.prob a : ℂ) := by ring

/-- Multiplicative form of diagonal KMS symmetry on unweighted diagonal basis units
`Matrix.single x x 1`. -/
theorem weightedLift_diagonal_kms_symmetry_mul (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (a x : Ω) :
    (π.prob x : ℂ) * weightedLift S π (Matrix.single x x (1 : ℂ)) a a =
      (π.prob a : ℂ) * weightedLift S π (Matrix.single a a (1 : ℂ)) x x := by
  have hscale (u v : Ω) :
      (π.prob u : ℂ) * weightedLift S π (Matrix.single u u (1 : ℂ)) v v =
        weightedLift S π (Matrix.single u u (π.prob u : ℂ)) v v := by
    rw [weightedLift_diagonal, weightedLift_diagonal]
    simp only [Matrix.single_apply, and_self, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [hscale x a, hscale a x]
  exact weightedLift_diagonal_kms_symmetry S π hDB a x

/-! ## 3. Two-copy amplitude reversibility, Hilbert–Schmidt self-adjointness, and synthesis -/

/-- Two-copy product detailed balance (amplitude reversibility) of `S.coupling` with
respect to `π_prob × π_prob`, making the stationary-ratio quantum lift `weightedLift S π`
a symmetric superoperator on `Matrix Ω Ω ℂ`. -/
def CouplingSource.AmplitudeReversible (S : CouplingSource Ω) (π_prob : Ω → ℝ) : Prop :=
  ∀ a b x y : Ω,
    (π_prob x * π_prob y) * S.coupling a b x y =
      (π_prob a * π_prob b) * S.coupling x y a b

/-- Namespace alias `SourcePair.AmplitudeReversible` for `CouplingSource.AmplitudeReversible`. -/
abbrev SourcePair.AmplitudeReversible (S : CouplingSource Ω) (π_prob : Ω → ℝ) : Prop :=
  S.AmplitudeReversible π_prob

/-- Top-level alias `AmplitudeReversible` in `QuantumAlgorithmResearch.CouplingCPCharacterization.General`. -/
abbrev AmplitudeReversible (S : CouplingSource Ω) (π_prob : Ω → ℝ) : Prop :=
  S.AmplitudeReversible π_prob

/-- `identitySource` is two-copy amplitude reversible with respect to every `π_prob`. -/
theorem amplitudeReversible_identitySource (π_prob : Ω → ℝ) :
    (identitySource (Ω := Ω)).AmplitudeReversible π_prob := by
  intro a b x y
  dsimp [identitySource]
  by_cases h : a = x ∧ b = y
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(x = a ∧ y = b) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨rfl, rfl⟩
    simp [h, h']

/-- `swapSource3` is two-copy amplitude reversible with respect to the uniform law on `Fin 3`. -/
theorem amplitudeReversible_swapSource3 :
    swapSource3.AmplitudeReversible (fun _ : Fin 3 => (1 : ℝ) / 3) := by
  intro a b x y
  dsimp [swapSource3]
  have hiff : (a + x = b + y) ↔ (x + a = y + b) := by
    rw [add_comm a x, add_comm b y]
  simp only [hiff]

/-- Two-way convex combinations `twoWaySource` preserve `AmplitudeReversible`. -/
theorem amplitudeReversible_twoWaySource {S₀ S₁ : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h₀ : S₀.AmplitudeReversible π_prob) (h₁ : S₁.AmplitudeReversible π_prob) :
    (twoWaySource S₀ S₁ α hα0 hα1).AmplitudeReversible π_prob := by
  intro a b x y
  dsimp [twoWaySource]
  have h0 := h₀ a b x y
  have h1 := h₁ a b x y
  linear_combination (1 - α) * h0 + α * h1

/-- Lazy couplings `lazySource` preserve `AmplitudeReversible`. -/
theorem amplitudeReversible_lazySource {S : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hS : S.AmplitudeReversible π_prob) :
    (lazySource S α hα0 hα1).AmplitudeReversible π_prob :=
  amplitudeReversible_twoWaySource α hα0 hα1 (amplitudeReversible_identitySource π_prob) hS

/-- Under `AmplitudeReversible`, the superoperator kernel of `weightedLift S π` is
symmetric under exchanging input pair `(a, b)` and output pair `(x, y)`. -/
theorem weightedLift_kernel_symm_of_amplitudeReversible
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (a b x y : Ω) :
    ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) =
      ((sourceAmplitude π a * sourceAmplitude π b) /
        (sourceAmplitude π x * sourceAmplitude π y)) * (S.coupling x y a b : ℂ) := by
  have ha : sourceAmplitude π a ≠ 0 := sourceAmplitude_ne_zero π a
  have hb : sourceAmplitude π b ≠ 0 := sourceAmplitude_ne_zero π b
  have hx : sourceAmplitude π x ≠ 0 := sourceAmplitude_ne_zero π x
  have hy : sourceAmplitude π y ≠ 0 := sourceAmplitude_ne_zero π y
  have h_ar :
      ((π.prob x : ℂ) * (π.prob y : ℂ)) * (S.coupling a b x y : ℂ) =
        ((π.prob a : ℂ) * (π.prob b : ℂ)) * (S.coupling x y a b : ℂ) := by
    exact_mod_cast hAR a b x y
  rw [← sourceAmplitude_sq π x, ← sourceAmplitude_sq π y,
    ← sourceAmplitude_sq π a, ← sourceAmplitude_sq π b] at h_ar
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero hx hy)]
  linear_combination h_ar

/-- Action of `weightedLift S π` on a single matrix unit `Matrix.single a b c`. -/
theorem weightedLift_single_apply (S : CouplingSource Ω) (π : StationaryLaw S)
    (a b x y : Ω) (c : ℂ) :
    weightedLift S π (Matrix.single a b c) x y =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) * c := by
  simp [weightedLift, Matrix.single_apply, mul_ite, ite_and]

/-- Matrix-unit entry symmetry of `weightedLift S π` under `AmplitudeReversible`. -/
theorem weightedLift_single_entry_symm_of_amplitudeReversible
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (a b x y : Ω) :
    weightedLift S π (Matrix.single x y (1 : ℂ)) a b =
      weightedLift S π (Matrix.single a b (1 : ℂ)) x y := by
  rw [weightedLift_single_apply, weightedLift_single_apply, mul_one, mul_one]
  exact (weightedLift_kernel_symm_of_amplitudeReversible S π hAR a b x y).symm

omit [DecidableEq Ω] in
private theorem sum_four_comm (f : Ω → Ω → Ω → Ω → ℂ) :
    (∑ x : Ω, ∑ y : Ω, ∑ a : Ω, ∑ b : Ω, f x y a b) =
      ∑ a : Ω, ∑ b : Ω, ∑ x : Ω, ∑ y : Ω, f x y a b := by
  trans ∑ x : Ω, ∑ a : Ω, ∑ y : Ω, ∑ b : Ω, f x y a b
  · exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
  trans ∑ a : Ω, ∑ x : Ω, ∑ y : Ω, ∑ b : Ω, f x y a b
  · exact Finset.sum_comm
  trans ∑ a : Ω, ∑ x : Ω, ∑ b : Ω, ∑ y : Ω, f x y a b
  · exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
  · exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

/-- Hilbert–Schmidt self-adjointness of `weightedLift S π` under `AmplitudeReversible`. -/
theorem trace_conjTranspose_weightedLift_mul_eq
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (A B : Matrix Ω Ω ℂ) :
    Matrix.trace (A.conjTranspose * weightedLift S π B) =
      Matrix.trace ((weightedLift S π A).conjTranspose * B) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, weightedLift, star_sum, star_mul,
    star_div₀, sourceAmplitude_star, star_ofReal_coupling,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [sum_four_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [weightedLift_kernel_symm_of_amplitudeReversible S π hAR a b x y]
  ring

/-- Master synthesis for detailed-balanced coalescing-refresh couplings `refreshSource`:
combines preservation of classical detailed balance, unconditional Hermitian preservation,
diagonal KMS basis symmetry, complete positivity, and quantitative `(1 / 2)^K` trace-distance
mixing from arbitrary initial quantum density operators. -/
theorem detailedBalanced_refreshSource_quantitative_synthesis {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (hCP : CompletelyPositive (weightedMap S π))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ) :
    (refreshSource S π γ hγ0 hγ1).DetailedBalanced π.prob ∧
    (∀ A : Operator n, A.IsHermitian →
      (weightedLift (refreshSource S π γ hγ0 hγ1)
        (refreshLaw S π γ hγ0 hγ1) A).IsHermitian) ∧
    (∀ a x : Fin n,
      weightedLift (refreshSource S π γ hγ0 hγ1) (refreshLaw S π γ hγ0 hγ1)
          (Matrix.single x x (π.prob x : ℂ)) a a =
        weightedLift (refreshSource S π γ hγ0 hγ1) (refreshLaw S π γ hγ0 hγ1)
          (Matrix.single a a (π.prob a : ℂ)) x x) ∧
    CompletelyPositive
      (weightedMap (refreshSource S π γ hγ0 hγ1) (refreshLaw S π γ hγ0 hγ1)) ∧
    (∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift (refreshSource S π γ hγ0 hγ1)
              (refreshLaw S π γ hγ0 hγ1))^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget (refreshLaw S π γ hγ0 hγ1)) / 2 ≤
        (1 / 2 : ℝ) ^ K) := by
  have hDB_ref := detailedBalanced_refreshSource S π γ hγ0 hγ1 hDB
  have hquant := refreshSource_quantitative_step_complexity S π hCP γ hγ0 hγ1 hN hC0 hCB hmass
  refine ⟨hDB_ref,
    fun A hA => weightedLift_isHermitian (refreshSource S π γ hγ0 hγ1)
      (refreshLaw S π γ hγ0 hγ1) hA,
    fun a x => weightedLift_diagonal_kms_symmetry (refreshSource S π γ hγ0 hγ1)
      (refreshLaw S π γ hγ0 hγ1) hDB_ref a x,
    hquant.1,
    fun A hA htr => (hquant.2.2 K A hA htr).1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDetailedBalanceAndQuantumFibreSynthesis

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (weightedLift_weight_star
   weightedLift_transpose
   weightedLift_conjTranspose
   weightedLift_isHermitian
   weightedLift_iter_isHermitian
   DetailedBalanced
   stationary_of_detailedBalanced
   stationary_mul_comm_of_detailedBalanced
   stationaryLawOfDetailedBalance
   detailedBalanced_identitySource
   detailedBalanced_coalescingSource
   detailedBalanced_independentSource
   detailedBalanced_swapSource3
   detailedBalanced_convexSource
   detailedBalanced_twoWaySource
   detailedBalanced_lazySource
   detailedBalanced_refreshSource
   weightedLift_diagonal_kms_symmetry
   weightedLift_diagonal_kms_symmetry_mul
   AmplitudeReversible
   amplitudeReversible_identitySource
   amplitudeReversible_swapSource3
   amplitudeReversible_twoWaySource
   amplitudeReversible_lazySource
   weightedLift_kernel_symm_of_amplitudeReversible
   weightedLift_single_apply
   weightedLift_single_entry_symm_of_amplitudeReversible
   trace_conjTranspose_weightedLift_mul_eq
   detailedBalanced_refreshSource_quantitative_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDetailedBalanceAndQuantumFibreSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (weightedLift_weight_star
   weightedLift_transpose
   weightedLift_conjTranspose
   weightedLift_isHermitian
   weightedLift_iter_isHermitian
   DetailedBalanced
   stationary_of_detailedBalanced
   stationary_mul_comm_of_detailedBalanced
   stationaryLawOfDetailedBalance
   detailedBalanced_identitySource
   detailedBalanced_coalescingSource
   detailedBalanced_independentSource
   detailedBalanced_swapSource3
   detailedBalanced_convexSource
   detailedBalanced_twoWaySource
   detailedBalanced_lazySource
   detailedBalanced_refreshSource
   weightedLift_diagonal_kms_symmetry
   weightedLift_diagonal_kms_symmetry_mul
   AmplitudeReversible
   amplitudeReversible_identitySource
   amplitudeReversible_swapSource3
   amplitudeReversible_twoWaySource
   amplitudeReversible_lazySource
   weightedLift_kernel_symm_of_amplitudeReversible
   weightedLift_single_apply
   weightedLift_single_entry_symm_of_amplitudeReversible
   trace_conjTranspose_weightedLift_mul_eq
   detailedBalanced_refreshSource_quantitative_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
