import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralErgodicAndSpectralSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Regression suite for multi-step ergodic-spectral synthesis, iterated KMS duality, and Dirichlet forms

Verifies literal declaration signatures, concrete `Fin 3` checks, and `#print axioms`
for `GeneralErgodicAndSpectralSynthesis`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPErgodicAndSpectralSynthesisRegression

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators ComplexOrder

open QuantumAlgorithmResearch.CouplingCPCharacterization.General

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Multi-step Hilbert–Schmidt self-adjointness and trace orthogonality -/

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    Matrix.trace (A.conjTranspose * ((weightedLift S π)^[t]) B) =
      Matrix.trace ((((weightedLift S π)^[t]) A).conjTranspose * B) :=
  trace_conjTranspose_weightedLift_iter_mul_eq S π hAR t A B

example (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (weightedLift S π A) = Matrix.trace A :=
  trace_weightedLift_eq_trace S π A

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (((weightedLift S π)^[t]) A) = Matrix.trace A :=
  trace_weightedLift_iter_eq_trace S π t A

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (A - B) =
      ((weightedLift S π)^[t]) A - ((weightedLift S π)^[t]) B :=
  weightedLift_iter_sub S π t A B

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (c : ℂ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (c • A) = c • ((weightedLift S π)^[t]) A :=
  weightedLift_iter_smul S π t c A

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) :
    ((weightedLift S π)^[t]) (sourceTarget π) = sourceTarget π :=
  weightedLift_iter_sourceTarget S π t

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (A - (Matrix.trace A) • sourceTarget π) =
      ((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π :=
  weightedLift_iter_sub_sourceTarget S π t A

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π) = 0 :=
  trace_weightedLift_iter_sub_sourceTarget_eq_zero S π t A

/-! ## 2. Multi-step classical kernel (`iterKernel`), $t$-step KMS symmetry, and Dirichlet form -/

example (S : CouplingSource Ω) (a x : Ω) :
    iterKernel S 0 a x = if a = x then 1 else 0 :=
  iterKernel_zero S a x

example (S : CouplingSource Ω) (t : ℕ) (a x : Ω) :
    iterKernel S (t + 1) a x = ∑ y : Ω, S.kernel a y * iterKernel S t y x :=
  iterKernel_succ S t a x

example (S : CouplingSource Ω) (a x : Ω) :
    iterKernel S 1 a x = S.kernel a x :=
  iterKernel_one S a x

example (S : CouplingSource Ω) (t : ℕ) (a x : Ω) :
    iterKernel S (t + 1) a x = ∑ y : Ω, iterKernel S t a y * S.kernel y x :=
  iterKernel_succ_right S t a x

example (S : CouplingSource Ω) (t : ℕ) (a x : Ω) :
    0 ≤ iterKernel S t a x :=
  iterKernel_nonneg S t a x

example (S : CouplingSource Ω) (t : ℕ) (x : Ω) :
    ∑ a : Ω, iterKernel S t a x = 1 :=
  iterKernel_stochastic S t x

example (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (a : Ω) :
    ∑ x : Ω, iterKernel S t a x * π.prob x = π.prob a :=
  iterKernel_stationary S π t a

example (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (t : ℕ) (a x : Ω) :
    π_prob x * iterKernel S t a x = π_prob a * iterKernel S t x a :=
  detailedBalanced_iterKernel S π_prob hDB t a x

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) (x : Ω) :
    ((weightedLift S π)^[t]) A x x =
      ∑ a : Ω, ((π.prob x : ℂ) / (π.prob a : ℂ)) * (iterKernel S t a x : ℂ) * A a a :=
  weightedLift_iter_diagonal S π t A x

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (a x : Ω) :
    ((weightedLift S π)^[t]) (Matrix.single x x (π.prob x : ℂ)) a a =
      ((weightedLift S π)^[t]) (Matrix.single a a (π.prob a : ℂ)) x x :=
  weightedLift_iter_diagonal_kms_symmetry S π hDB t a x

example (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm S π_prob f =
      (1 / 2 : ℝ) * ∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f a - f x) ^ 2 :=
  rfl

example (S : CouplingSource Ω) {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (f : Ω → ℝ) :
    0 ≤ dirichletForm S π_prob f :=
  dirichletForm_nonneg S hpos f

example (S : CouplingSource Ω) (π_prob : Ω → ℝ) (c : ℝ) :
    dirichletForm S π_prob (fun _ => c) = 0 :=
  dirichletForm_const_eq_zero S π_prob c

example (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f =
      (1 - α) * dirichletForm S₀ π_prob f + α * dirichletForm S₁ π_prob f :=
  dirichletForm_twoWaySource S₀ S₁ α hα0 hα1 π_prob f

example (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm (identitySource (Ω := Ω)) π_prob f = 0 :=
  dirichletForm_identitySource_eq_zero π_prob f

example (S : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm (lazySource S α hα0 hα1) π_prob f =
      α * dirichletForm S π_prob f :=
  dirichletForm_lazySource S α hα0 hα1 π_prob f

example (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x)
    (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) :
    dirichletForm (coalescingSource π_prob hpos hnorm) π_prob f =
      ∑ x : Ω, π_prob x * (f x - ∑ y : Ω, π_prob y * f y) ^ 2 :=
  dirichletForm_coalescingSource_eq_variance π_prob hpos hnorm f

/-! ## 3. Master Ergodic-Spectral Synthesis & concrete `Fin 3` checks -/

example {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((∀ A : Operator n, A.IsHermitian → (((weightedLift S π)^[t]) A).IsHermitian) ∧
      (∀ A : Operator n,
        Matrix.trace (((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π) = 0)) ∧
    (S.DetailedBalanced π.prob →
      (∀ a x : Fin n, π.prob x * iterKernel S t a x = π.prob a * iterKernel S t x a) ∧
      (∀ a x : Fin n,
        ((weightedLift S π)^[t]) (Matrix.single x x (π.prob x : ℂ)) a a =
          ((weightedLift S π)^[t]) (Matrix.single a a (π.prob a : ℂ)) x x) ∧
      (∀ f : Fin n → ℝ,
        dirichletForm (lazySource S α hα0 hα1) π.prob f =
          α * dirichletForm S π.prob f)) ∧
    (S.AmplitudeReversible π.prob →
      ∀ A B : Operator n,
        Matrix.trace (A.conjTranspose * ((weightedLift S π)^[t]) B) =
          Matrix.trace ((((weightedLift S π)^[t]) A).conjTranspose * B)) ∧
    (∀ (_hDB : S.DetailedBalanced π.prob)
       (_hCP : CompletelyPositive (weightedMap S π))
       {C_dom : ℝ} {N_ε B_c : ℕ}
       (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * α)
       (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
       (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ),
       (refreshSource S π α hα0 hα1).DetailedBalanced π.prob ∧
       (∀ a x : Fin n,
         ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
             (Matrix.single x x (π.prob x : ℂ)) a a =
           ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
             (Matrix.single a a (π.prob a : ℂ)) x x) ∧
       CompletelyPositive
         (weightedMap (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)) ∧
       (∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
         Matrix.traceNorm
             (((weightedLift (refreshSource S π α hα0 hα1)
                 (refreshLaw S π α hα0 hα1))^[quantitativeMixingSteps N_ε B_c K]) A -
               sourceTarget (refreshLaw S π α hα0 hα1)) / 2 ≤
           (1 / 2 : ℝ) ^ K)) :=
  general_ergodic_and_spectral_master_synthesis S π t α hα0 hα1

example (t : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (A.conjTranspose * ((weightedLift swapSource3 swapLaw3)^[t]) B) =
      Matrix.trace ((((weightedLift swapSource3 swapLaw3)^[t]) A).conjTranspose * B) :=
  trace_conjTranspose_weightedLift_iter_mul_eq
    swapSource3 swapLaw3 amplitudeReversible_swapSource3 t A B

example (f : Fin 3 → ℝ) :
    dirichletForm (lazySource swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num))
        swapLaw3.prob f =
      (1 / 2 : ℝ) * dirichletForm swapSource3 swapLaw3.prob f :=
  dirichletForm_lazySource swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num) swapLaw3.prob f

/-! ## 4. Axiom audit (`#print axioms`) -/

#print axioms trace_conjTranspose_weightedLift_iter_mul_eq
#print axioms trace_weightedLift_eq_trace
#print axioms trace_weightedLift_iter_eq_trace
#print axioms weightedLift_iter_sub
#print axioms weightedLift_iter_smul
#print axioms weightedLift_iter_sourceTarget
#print axioms weightedLift_iter_sub_sourceTarget
#print axioms trace_weightedLift_iter_sub_sourceTarget_eq_zero
#print axioms iterKernel
#print axioms iterKernel_zero
#print axioms iterKernel_succ
#print axioms iterKernel_one
#print axioms iterKernel_succ_right
#print axioms iterKernel_nonneg
#print axioms iterKernel_stochastic
#print axioms iterKernel_stationary
#print axioms detailedBalanced_iterKernel
#print axioms weightedLift_iter_diagonal
#print axioms weightedLift_iter_diagonal_kms_symmetry
#print axioms dirichletForm
#print axioms dirichletForm_nonneg
#print axioms dirichletForm_const_eq_zero
#print axioms dirichletForm_twoWaySource
#print axioms dirichletForm_identitySource_eq_zero
#print axioms dirichletForm_lazySource
#print axioms dirichletForm_coalescingSource_eq_variance
#print axioms general_ergodic_and_spectral_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPErgodicAndSpectralSynthesisRegression
