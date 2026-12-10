import QuantumAlgorithmResearch.DenseHistory.ZeroModeCanonical
import QuantumAlgorithmResearch.DenseHistory.ZeroModeNorm
import QuantumAlgorithmResearch.DenseHistory.ZeroModePropagationNorm
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
set_option backward.isDefEq.respectTransparency false
/-! The corrected lift and normal form are consumed on actual Hamiltonians.
The positive-energy fixture retains a nonzero stationary readout. -/

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.DenseHistory

namespace QuantumAlgorithmResearchTests.DenseHistoryZeroModeRepairRegression

example {I : Type*} [Fintype I] [DecidableEq I] (H X : Matrix I I ℂ) (hH : H.IsHermitian) :
    ((-Complex.I) • Matrix.kronecker H (1 : Matrix I I ℂ) +
      Complex.I • Matrix.kronecker (1 : Matrix I I ℂ) (H.map star)) *ᵥ (fun p => X p.1 p.2) =
        (fun p => ((-Complex.I) • (H*X-X*H)) p.1 p.2) := density_lift_mulVec H X hH

example {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (energy : I → ℝ) (P : Matrix K (I × I) ℂ) :
    let ω := fun p : I × I => energy p.1-energy p.2
    let Q := densityLiftMatrix (Matrix.diagonal (fun i => (energy i:ℂ)))
    zeroAwareShear (P*spectralComplementInverse ω) * zeroAwareAugment Q P *
      zeroAwareShearInv (P*spectralComplementInverse ω) = zeroAwareAugment Q (P*spectralZeroProjector ω) :=
  diagonal_density_zero_aware_normal_form energy P

noncomputable def energy : Fin 2 → ℝ := ![1,2]
noncomputable def frequencies : Fin 2 × Fin 2 → ℝ := fun p => energy p.1-energy p.2
noncomputable def traceReadout : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ :=
  fun _ p => if p.1=p.2 then 1 else 0

-- Raising every physical energy above zero does not remove density zero modes.
private theorem fixture : (∀ i, 1 ≤ energy i) ∧
    traceReadout*spectralZeroProjector frequencies = traceReadout ∧
    traceReadout*spectralComplementInverse frequencies = 0 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [energy]
  constructor
  · ext i ⟨a,b⟩
    fin_cases a <;> fin_cases b <;>
      norm_num [traceReadout,spectralZeroProjector,Matrix.mul_diagonal,frequencies,energy]
  · ext i ⟨a,b⟩
    fin_cases a <;> fin_cases b <;>
      norm_num [traceReadout,spectralComplementInverse,Matrix.mul_diagonal,frequencies,energy]

example : zeroAwareStationary traceReadout (spectralZeroProjector frequencies) ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix ((Fin 1) ⊕ (Fin 2 × Fin 2)) ((Fin 1) ⊕ (Fin 2 × Fin 2)) ℂ =>
    A (Sum.inl 0) (Sum.inr (0,0))) h
  norm_num [zeroAwareStationary,traceReadout,spectralZeroProjector,Matrix.mul_diagonal,frequencies,energy] at he

example : zeroAwareStationary traceReadout (spectralZeroProjector frequencies) *
    zeroAwareStationary traceReadout (spectralZeroProjector frequencies) = 0 :=
  zero_aware_stationary_square _ _

-- The same positive-energy Hamiltonian has an exactly linear integrated block.
private theorem positive_fixture_exp (t : ℝ) :
    let Q := densityLiftMatrix (Matrix.diagonal (fun i => (energy i:ℂ)))
    NormedSpace.exp (t • zeroAwareAugment Q traceReadout) =
      Matrix.fromBlocks 1 (t • traceReadout) 0 (NormedSpace.exp (t • Q)) := by
  dsimp only
  rw [diagonal_density_zero_aware_exponential energy traceReadout t]
  change Matrix.fromBlocks 1
    (t • (traceReadout*spectralZeroProjector frequencies)+
      (traceReadout*spectralComplementInverse frequencies)*_) 0 _ = _
  rw [fixture.2.1,fixture.2.2,Matrix.zero_mul,add_zero]

-- Arbitrary physical H: spectral data, inverse laws and kernel identification
-- are conclusions of the construction, rather than assumptions of this caller.
example {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityComplementInverse H hH * densityLiftMatrix H =
        1-densityKernelProjection H hH ∧
      IsStarProjection (densityKernelProjection H hH) ∧
      (∀ x : I × I → ℂ,
        densityKernelProjection H hH *ᵥ x = x ↔ densityLiftMatrix H *ᵥ x = 0) :=
  ⟨density_complement_inverse H hH, density_kernel_isStarProjection H hH,
    density_kernel_fixed_iff H hH⟩

example {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ) (t : ℝ) :
    NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P) =
      Matrix.fromBlocks 1
        (t • (P*densityKernelProjection H hH)+
          (P*densityComplementInverse H hH)*(NormedSpace.exp (t • densityLiftMatrix H)-1))
        0 (NormedSpace.exp (t • densityLiftMatrix H)) :=
  density_canonical_zero_aware_exponential H hH P t

-- A genuinely nondiagonal Hamiltonian still preserves the identity zero mode.
noncomputable def offDiagonalH : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

private theorem offDiagonalH_hermitian : offDiagonalH.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [offDiagonalH, Matrix.conjTranspose_apply]

example : densityKernelProjection offDiagonalH offDiagonalH_hermitian *ᵥ
    densityRowVec (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      densityRowVec (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  density_kernel_identity offDiagonalH offDiagonalH_hermitian

section SharpNorm

open scoped Matrix.Norms.L2Operator

example {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Nonempty (K ⊕ (I × I))] (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) (t : ℝ) :
    ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ =
      let F := t • (P*densityKernelProjection H hH)+
        (P*densityComplementInverse H hH)*(NormedSpace.exp (t • densityLiftMatrix H)-1)
      (Real.sqrt (4+‖F‖^2)+‖F‖)/2 :=
  density_canonical_propagator_norm H hH P t

example (t : ℝ) :
    let H := Matrix.diagonal (fun i => (energy i:ℂ))
    ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) traceReadout)‖ =
      (Real.sqrt (4+‖t • traceReadout‖^2)+‖t • traceReadout‖)/2 := by
  dsimp only
  rw [positive_fixture_exp]
  apply block_unitary_shear_norm
  apply density_lift_evolution_unitary
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [energy, Matrix.conjTranspose_apply]

example {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Nonempty (K ⊕ I)] (F : Matrix K I ℂ) :
    ‖Matrix.fromBlocks (1 : Matrix K K ℂ) F 0 (1 : Matrix I I ℂ)‖ =
      (Real.sqrt (4+‖F‖^2)+‖F‖)/2 := block_shear_norm F

-- Either side may be empty. Only the full direct sum must be nonempty.
example (F : Matrix PEmpty (Fin 1) ℂ) :
    ‖Matrix.fromBlocks (1 : Matrix PEmpty PEmpty ℂ) F 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ =
      (Real.sqrt (4+‖F‖^2)+‖F‖)/2 := block_shear_norm F

-- With both sides empty the norm is zero, so omitting the nonempty premise
-- from the sharp formula would incorrectly return phi(0)=1.
example : ‖Matrix.fromBlocks (1 : Matrix PEmpty PEmpty ℂ)
    (0 : Matrix PEmpty PEmpty ℂ) 0 (1 : Matrix PEmpty PEmpty ℂ)‖ = 0 := by
  have he : Matrix.fromBlocks (1 : Matrix PEmpty PEmpty ℂ)
      (0 : Matrix PEmpty PEmpty ℂ) 0 (1 : Matrix PEmpty PEmpty ℂ) = 0 := Subsingleton.elim _ _
  rw [he, norm_zero]

end SharpNorm

end QuantumAlgorithmResearchTests.DenseHistoryZeroModeRepairRegression
