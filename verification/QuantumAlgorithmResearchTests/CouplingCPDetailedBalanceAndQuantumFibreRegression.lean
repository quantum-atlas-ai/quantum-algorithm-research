import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDetailedBalanceAndQuantumFibreSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Regression suite for detailed balance, involution symmetry, and two-copy amplitude reversibility

Verifies literal declaration signatures, concrete `Fin 3` checks, and `#print axioms`
for `GeneralDetailedBalanceAndQuantumFibreSynthesis`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPDetailedBalanceAndQuantumFibreRegression

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators ComplexOrder

open QuantumAlgorithmResearch.CouplingCPCharacterization.General

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Unconditional involution & Hermitian symmetry of `weightedLift` -/

example (S : CouplingSource Ω) (a b x y : Ω) :
    star (S.coupling a b x y : ℂ) = (S.coupling a b x y : ℂ) :=
  star_ofReal_coupling S a b x y

example (S : CouplingSource Ω) (π : StationaryLaw S) (a b x y : Ω) :
    star (((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ)) =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) :=
  weightedLift_weight_star π a b x y

example (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    (weightedLift S π A).transpose = weightedLift S π A.transpose :=
  weightedLift_transpose S π A

example (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    (weightedLift S π A).conjTranspose = weightedLift S π A.conjTranspose :=
  weightedLift_conjTranspose S π A

example (S : CouplingSource Ω) (π : StationaryLaw S)
    {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (weightedLift S π A).IsHermitian :=
  weightedLift_isHermitian S π hA

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ)
    {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (((weightedLift S π)^[t]) A).IsHermitian :=
  weightedLift_iter_isHermitian S π t hA

/-! ## 2. Classical one-copy detailed balance & combinator closure -/

example (S : CouplingSource Ω) (π_prob : Ω → ℝ) :
    S.DetailedBalanced π_prob =
      (∀ a x : Ω, π_prob x * S.kernel a x = π_prob a * S.kernel x a) :=
  rfl

example (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (a : Ω) :
    ∑ x : Ω, π_prob x * S.kernel a x = π_prob a :=
  stationary_of_detailedBalanced S π_prob hDB a

example (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (a : Ω) :
    ∑ x : Ω, S.kernel a x * π_prob x = π_prob a :=
  stationary_mul_comm_of_detailedBalanced S π_prob hDB a

noncomputable example (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1)
    (hDB : S.DetailedBalanced π_prob) : StationaryLaw S :=
  stationaryLawOfDetailedBalance S π_prob hpos hnorm hDB

example (π_prob : Ω → ℝ) :
    (identitySource (Ω := Ω)).DetailedBalanced π_prob :=
  detailedBalanced_identitySource π_prob

example (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1) :
    (coalescingSource π_prob hpos hnorm).DetailedBalanced π_prob :=
  detailedBalanced_coalescingSource π_prob hpos hnorm

example (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1) :
    (independentSource π_prob hpos hnorm).DetailedBalanced π_prob :=
  detailedBalanced_independentSource π_prob hpos hnorm

example : swapSource3.DetailedBalanced (fun _ : Fin 3 => (1 : ℝ) / 3) :=
  detailedBalanced_swapSource3

example {S₀ S₁ : CouplingSource Ω} {π_prob : Ω → ℝ}
    (hkernel : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hDB : S₀.DetailedBalanced π_prob) :
    (convexSource S₀ S₁ hkernel ε hε0 hε1).DetailedBalanced π_prob :=
  detailedBalanced_convexSource hkernel ε hε0 hε1 hDB

example {S₀ S₁ : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB₀ : S₀.DetailedBalanced π_prob) (hDB₁ : S₁.DetailedBalanced π_prob) :
    (twoWaySource S₀ S₁ α hα0 hα1).DetailedBalanced π_prob :=
  detailedBalanced_twoWaySource α hα0 hα1 hDB₀ hDB₁

example {S : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π_prob) :
    (lazySource S α hα0 hα1).DetailedBalanced π_prob :=
  detailedBalanced_lazySource α hα0 hα1 hDB

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π.prob) :
    (refreshSource S π α hα0 hα1).DetailedBalanced π.prob :=
  detailedBalanced_refreshSource S π α hα0 hα1 hDB

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (a x : Ω) :
    weightedLift S π (Matrix.single x x (π.prob x : ℂ)) a a =
      weightedLift S π (Matrix.single a a (π.prob a : ℂ)) x x :=
  weightedLift_diagonal_kms_symmetry S π hDB a x

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (a x : Ω) :
    (π.prob x : ℂ) * weightedLift S π (Matrix.single x x (1 : ℂ)) a a =
      (π.prob a : ℂ) * weightedLift S π (Matrix.single a a (1 : ℂ)) x x :=
  weightedLift_diagonal_kms_symmetry_mul S π hDB a x

/-! ## 3. Two-copy amplitude reversibility, Hilbert–Schmidt self-adjointness, and synthesis -/

example (S : CouplingSource Ω) (π_prob : Ω → ℝ) :
    S.AmplitudeReversible π_prob =
      (∀ a b x y : Ω,
        (π_prob x * π_prob y) * S.coupling a b x y =
          (π_prob a * π_prob b) * S.coupling x y a b) :=
  rfl

example (π_prob : Ω → ℝ) :
    (identitySource (Ω := Ω)).AmplitudeReversible π_prob :=
  amplitudeReversible_identitySource π_prob

example : swapSource3.AmplitudeReversible (fun _ : Fin 3 => (1 : ℝ) / 3) :=
  amplitudeReversible_swapSource3

example {S₀ S₁ : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h₀ : S₀.AmplitudeReversible π_prob) (h₁ : S₁.AmplitudeReversible π_prob) :
    (twoWaySource S₀ S₁ α hα0 hα1).AmplitudeReversible π_prob :=
  amplitudeReversible_twoWaySource α hα0 hα1 h₀ h₁

example {S : CouplingSource Ω} {π_prob : Ω → ℝ}
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hS : S.AmplitudeReversible π_prob) :
    (lazySource S α hα0 hα1).AmplitudeReversible π_prob :=
  amplitudeReversible_lazySource α hα0 hα1 hS

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (a b x y : Ω) :
    ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) =
      ((sourceAmplitude π a * sourceAmplitude π b) /
        (sourceAmplitude π x * sourceAmplitude π y)) * (S.coupling x y a b : ℂ) :=
  weightedLift_kernel_symm_of_amplitudeReversible S π hAR a b x y

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (a b x y : Ω) (c : ℂ) :
    weightedLift S π (Matrix.single a b c) x y =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) * c :=
  weightedLift_single_apply S π a b x y c

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (a b x y : Ω) :
    weightedLift S π (Matrix.single x y (1 : ℂ)) a b =
      weightedLift S π (Matrix.single a b (1 : ℂ)) x y :=
  weightedLift_single_entry_symm_of_amplitudeReversible S π hAR a b x y

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (A B : Matrix Ω Ω ℂ) :
    Matrix.trace (A.conjTranspose * weightedLift S π B) =
      Matrix.trace ((weightedLift S π A).conjTranspose * B) :=
  trace_conjTranspose_weightedLift_mul_eq S π hAR A B

example {n : ℕ}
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
        (1 / 2 : ℝ) ^ K) :=
  detailedBalanced_refreshSource_quantitative_synthesis
    S π hDB hCP hγ0 hγ1 hN hC0 hCB hmass K

/-! ## 4. Concrete `Fin 3` checks for `swapSource3` and lazy/refresh combinators -/

example (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (A.conjTranspose * weightedLift swapSource3 swapLaw3 B) =
      Matrix.trace ((weightedLift swapSource3 swapLaw3 A).conjTranspose * B) :=
  trace_conjTranspose_weightedLift_mul_eq
    swapSource3 swapLaw3 amplitudeReversible_swapSource3 A B

example :
    (lazySource swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num)).AmplitudeReversible
      swapLaw3.prob :=
  amplitudeReversible_lazySource (1 / 2 : ℝ) (by norm_num) (by norm_num)
    amplitudeReversible_swapSource3

example :
    (refreshSource swapSource3 swapLaw3 (1 / 2 : ℝ) (by norm_num) (by norm_num)).DetailedBalanced
      swapLaw3.prob :=
  detailedBalanced_refreshSource swapSource3 swapLaw3 (1 / 2 : ℝ) (by norm_num) (by norm_num)
    detailedBalanced_swapSource3

/-! ## 5. Axiom audit (`#print axioms`) -/

#print axioms star_ofReal_coupling
#print axioms weightedLift_weight_star
#print axioms weightedLift_transpose
#print axioms weightedLift_conjTranspose
#print axioms weightedLift_isHermitian
#print axioms weightedLift_iter_isHermitian
#print axioms CouplingSource.DetailedBalanced
#print axioms stationary_of_detailedBalanced
#print axioms stationary_mul_comm_of_detailedBalanced
#print axioms stationaryLawOfDetailedBalance
#print axioms detailedBalanced_identitySource
#print axioms detailedBalanced_coalescingSource
#print axioms detailedBalanced_independentSource
#print axioms detailedBalanced_swapSource3
#print axioms detailedBalanced_convexSource
#print axioms detailedBalanced_twoWaySource
#print axioms detailedBalanced_lazySource
#print axioms detailedBalanced_refreshSource
#print axioms weightedLift_diagonal_kms_symmetry
#print axioms weightedLift_diagonal_kms_symmetry_mul
#print axioms CouplingSource.AmplitudeReversible
#print axioms amplitudeReversible_identitySource
#print axioms amplitudeReversible_swapSource3
#print axioms amplitudeReversible_twoWaySource
#print axioms amplitudeReversible_lazySource
#print axioms weightedLift_kernel_symm_of_amplitudeReversible
#print axioms weightedLift_single_apply
#print axioms weightedLift_single_entry_symm_of_amplitudeReversible
#print axioms trace_conjTranspose_weightedLift_mul_eq
#print axioms detailedBalanced_refreshSource_quantitative_synthesis

end QuantumAlgorithmResearchTests.CouplingCPDetailedBalanceAndQuantumFibreRegression
