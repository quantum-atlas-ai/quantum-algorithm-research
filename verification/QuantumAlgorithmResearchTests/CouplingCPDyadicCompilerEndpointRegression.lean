import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict actual-word, full physical/reference reverse-row consumers. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicCompilerEndpoint
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

-- All output rows remain Reg(N); reference type has no nonempty premise.
example {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    ‖(finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision - denseReverseRowMatrix P π precision) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) :=
  denseCompiler_reverse_error P π hP hπ hstationary precision

-- Literal complete joint endpoint: the same finite word pays the bill and
-- approximates the source-derived V; no layout/output certificate input.
example {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    let s := rowAddressBits n
    let q := rowSelectorBits n precision
    finiteWordLegal (denseCompilerWidth n precision) (denseCompilerCode P π precision) = true ∧
    finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) ∈
      Matrix.unitaryGroup (Reg (denseCompilerWidth n precision)) ℂ ∧
    QueryCount (finiteCodeCircuit (denseCompilerWidth n precision) (denseCompilerCode P π precision)) = 0 ∧
    GateCount (finiteCodeCircuit (denseCompilerWidth n precision) (denseCompilerCode P π precision)) =
      denseCompilerCost P π precision ∧
    denseCompilerCost P π precision ≤ rowRotationSlots n *
      (2*(32*(2*s)+1)+17*(36*q*(32*q+1)+134*q+186)) ∧
    (denseReverseRowMatrix P π precision)ᴴ * denseReverseRowMatrix P π precision = 1 ∧
    (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision)ᴴ *
      (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
        denseCompilerInput n precision) = 1 ∧
    ‖(finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision - denseReverseRowMatrix P π precision) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) :=
  denseCompiler_reverse_endpoint P π hP hπ hstationary precision

-- D is arbitrary, so neither an intermediate nor a final clean output is
-- hidden in this transport identity.
example (n precision : ℕ)
    (D : Matrix (Reg (denseCompilerWidth n precision)) (Reg (denseCompilerWidth n precision)) ℂ) :
    (workColumns (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
      (compilerWork (rowAddressBits n) (rowSelectorBits n precision)) D *
      workZeroProjector (compilerLabel (rowAddressBits n) (rowSelectorBits n precision))
        (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
        (compilerWork (rowAddressBits n) (rowSelectorBits n precision)) *
      workExtraProjector (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
        (compilerWork (rowAddressBits n) (rowSelectorBits n precision))
        (compilerExtra (rowAddressBits n) (rowSelectorBits n precision))) *
      denseCompilerFrameInput n precision = D * denseCompilerInput n precision :=
  compiler_error_input_factor n precision D

example (n precision : ℕ) :
    (denseCompilerFrameInput n precision)ᴴ * denseCompilerFrameInput n precision = 1 :=
  denseCompilerFrameInput_isometry n precision

example {R : Type*} [Fintype R] [DecidableEq R] (n precision : ℕ) :
    ‖denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 :=
  denseCompilerFrameInput_reference_norm n precision

-- Empty logical/reference spaces are valid consumers of the same theorem.
example (precision : ℕ) :
    ‖denseCompilerFrameInput 0 precision ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 :=
  denseCompilerFrameInput_reference_norm 0 precision
example (n precision : ℕ) :
    ‖denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix (Fin 0) (Fin 0) ℂ)‖ ≤ 1 :=
  denseCompilerFrameInput_reference_norm n precision

private def identityKernel : Fin 2 → Fin 2 → ℚ := fun a x => if a = x then 1 else 0
private def law : Fin 2 → ℚ := fun _ => 1/2
-- No hidden replacement by only the nontrivial-rotation sublist: there are
-- twelve paid letters even though both live row probabilities are endpoints.
example : denseCompilerCost identityKernel law 1 = 12 ∧
    (denseCompilerCode identityKernel law 1).length = 12 ∧ denseCompilerWidth 2 1 = 19 := by
  decide +kernel

private def dirtyExtra : WorkBasis (compilerFlag 0 1) (compilerWork 0 1) :=
  ⟨Function.update (compilerRegister 0 1 0 0) (compilerExtra 0 1) true, by
    constructor
    · rw [Function.update_of_ne (show compilerFlag 0 1 ≠ compilerExtra 0 1 by
        intro h; have hv := congrArg Fin.val h
        norm_num [compilerFlag,compilerExtra,compilerWidth] at hv)]
      exact compilerRegister_aux _ _ _ _ _ (by dsimp [compilerFlag]; omega)
    · intro w hw
      have hne : w ≠ compilerExtra 0 1 := by
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        intro h
        have hv := congrArg Fin.val h
        dsimp [compilerExtra] at hv
        omega
      rw [Function.update_of_ne hne]
      exact compilerRegister_work _ _ _ _ w hw⟩
-- Work-frame membership alone is insufficient: an extra=1 column is killed
-- by Pextra. The actual input embedding derives extra=0, rather than omitting it.
example : workExtraProjector (compilerFlag 0 1) (compilerWork 0 1) (compilerExtra 0 1)
    dirtyExtra dirtyExtra = 0 := by
  simp [workExtraProjector, dirtyExtra]

end Tests.CouplingCPDyadicCompilerEndpoint
