import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalResetModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSourceReflection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalMeasurement
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! The existing wire measurement/feedback program initializes the same physical
register used by the local LCHS word. Coordinate relabeling is followed by the
actual paid source-flip circuit, and arbitrary input trace is retained. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

private theorem reset_trace_relabel {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Matrix I I ℂ) :
    Matrix.trace (relabelGate e A) = Matrix.trace A := by
  change (∑ j : J, A (e.symm j) (e.symm j)) = ∑ i : I, A i i
  exact e.symm.sum_comp (fun i => A i i)

private theorem reset_relabel_zero (m : ℕ) (ρ : Matrix (Reg m) (Reg m) ℂ) :
    relabelGate (bitVecEquiv m).symm
        (wireResetMap m (relabelGate (bitVecEquiv m) ρ)) =
      Matrix.trace ρ • outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) := by
  rw [wire_reset_map_eq, reset_map_eq, reset_trace_relabel]
  ext x y
  simp [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, wireResetZero, (bitVecEquiv m).injective.eq_iff]

/-- The actual observed reset, transported only in coordinates, clears every
physical wire and preserves the entire unnormalized branch weight. -/
theorem localPhysicalZeroReset_eq (n : ℕ)
    (ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ) :
    localPhysicalZeroReset n ρ = Matrix.trace ρ •
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr ((2 + n) + ((2 + n) - 1)))) :=
  reset_relabel_zero _ ρ

private theorem reset_reflection_zero (m : ℕ) :
    reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) = Qatlib.Foundations.PureStateMath.Ket (ZeroStr (m + (m - 1))) := by
  rw [reflectionEmbed_ket]
  congr 1
  apply (reflectionSplit m).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> funext i <;> rfl

/-- The actual source-flip list sends the reset register to its full source code. -/
theorem localPhysicalInitializationFlips_ket (n : ℕ) (i₀ : Reg n) :
    reflectionProgramMatrix (localPhysicalInitializationFlips n i₀) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (ZeroStr ((2 + n) + ((2 + n) - 1))) =
      localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀)) := by
  have h := local_source_flips_basis (2 + n)
    (localDataJoin n (explicitThreeLabelCode none, i₀)) (ZeroStr (2 + n))
  rw [run_reflectionCompile, reset_reflection_zero] at h
  simpa [localPhysicalInitializationFlips, ApplyGate, ZeroStr,
    localPhysicalEmbed_ket, localPhysicalCode] using h

private theorem reset_conjugate_outerProduct {I : Type} [Fintype I]
    (U : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    U * outerProduct ψ * Uᴴ = outerProduct (U *ᵥ ψ) := by
  change U * Matrix.vecMulVec ψ (fun i => star (ψ i)) * Uᴴ =
    Matrix.vecMulVec (U *ᵥ ψ) (fun i => star ((U *ᵥ ψ) i))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- Initialization is the verified reset followed by the actual local flip word. -/
theorem localPhysicalInitialization_eq (n : ℕ) (i₀ : Reg n)
    (ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ) :
    localPhysicalInitialization n i₀ ρ = Matrix.trace ρ •
      outerProduct (localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀))) := by
  dsimp only [localPhysicalInitialization]
  rw [localPhysicalZeroReset_eq, Matrix.mul_smul, Matrix.smul_mul,
    reset_conjugate_outerProduct, localPhysicalInitializationFlips_ket]

/-- G50: the existing observed reset and the paid known-source flips prepare
the physical input, with actual local operation bounds and no trace-one premise. -/
theorem local_physical_initialization_actual (n : ℕ) (i₀ : Reg n) :
    let m := (2 + n) + ((2 + n) - 1)
    let program := QuantumAlgorithmResearch.DenseHistory.wireResetProgram m
    let flips := localPhysicalInitializationFlips n i₀
    observedWellFormed program ∧
    (∀ i : Fin (observedLeafCount program),
      let l := observedLeaf (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) program i
      l.accepted = true ∧ l.queries = 0 ∧ l.measurements = m ∧ l.gates ≤ m) ∧
    reflectionLegal flips ∧ flips.length ≤ 2 + n ∧
    (∀ ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
      localPhysicalZeroReset n ρ = Matrix.trace ρ •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) ∧
      localPhysicalInitialization n i₀ ρ = Matrix.trace ρ •
        outerProduct (localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀))) ∧
      Matrix.trace (localPhysicalInitialization n i₀ ρ) = Matrix.trace ρ ∧
      (Matrix.trace ρ = 1 → localPhysicalInitialization n i₀ ρ =
        outerProduct (localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀))))) := by
  dsimp only
  refine ⟨wire_reset_wellFormed _, fun i => wire_reset_leaf_counts _ i,
    local_source_flips_legal _ _, local_source_flips_length _ _, ?_⟩
  intro ρ
  have hinit := localPhysicalInitialization_eq n i₀ ρ
  have ht : Matrix.trace
      (outerProduct (localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀)))) = 1 := by
    rw [localPhysicalEmbed_ket]
    exact (outerProduct_density (normalized_ket _)).2
  refine ⟨localPhysicalZeroReset_eq n ρ, hinit, ?_, ?_⟩
  · rw [hinit, Matrix.trace_smul, ht]
    simp
  · intro hρ
    rw [hinit, hρ, one_smul]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
