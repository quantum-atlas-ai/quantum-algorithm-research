import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompiler
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict default allocation consumers: no supplied wire/work/output certificate. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicCompiler
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped Classical Matrix.Norms.L2Operator Kronecker

example {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (precision : ℕ) :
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
    ‖(workColumns (compilerFlag s q) (compilerWork s q)
      (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) -
        denseCompilerIdeal P π precision) * workZeroProjector (compilerLabel s q) (compilerFlag s q)
        (compilerWork s q) * workExtraProjector (compilerFlag s q) (compilerWork s q) (compilerExtra s q)) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) :=
  denseCompiler_endpoint P π hP hπ precision

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ)
    (r : RowRotationRequest (compilerWidth (rowAddressBits n) q)) (hr : r ∈ compilerRequests P π q) :
    (compilerControl (rowAddressBits n) q :: compilerExtra (rowAddressBits n) q :: r.target ::
      compilerFlag (rowAddressBits n) q ::
      ((List.finRange q).map (compilerLabel (rowAddressBits n) q) ++ compilerWork (rowAddressBits n) q)).Nodup ∧
    (compilerControl (rowAddressBits n) q ::
      (r.controls ++ compilerWork (rowAddressBits n) q)).Nodup ∧
    r.controls.length-1 ≤ (compilerWork (rowAddressBits n) q).length :=
  compilerRequests_layout P π q r hr

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ)
    (r : RowRotationRequest (compilerWidth (rowAddressBits n) q)) (hr : r ∈ compilerRequests P π q) :
    ∃ bit < rowAddressBits n, r.target.val = rowAddressBits n+bit ∧ r.target ∉ r.controls :=
  compilerRequests_target P π q r hr

example (n precision : ℕ) :
    denseCompilerWidth n precision = 2*rowAddressBits n+rowSelectorBits n precision+3+
      max (rowSelectorBits n precision) (2*rowAddressBits n) ∧
    denseCompilerWidth n precision ≤ 4*rowAddressBits n+2*rowSelectorBits n precision+3 :=
  ⟨rfl,denseCompilerWidth_bound n precision⟩

private def identityKernel : Fin 2 → Fin 2 → ℚ := fun a x => if a = x then 1 else 0
private def law : Fin 2 → ℚ := fun _ => 1/2
example : denseCompilerWidth 2 1 = 19 ∧ (denseCompilerCode identityKernel law 1).length = 12 := by decide +kernel
example : denseCompilerCost identityKernel law 1 = 12 := by decide +kernel
example : denseCompilerWidth 1 1 = 15 := by decide +kernel
example : denseCompilerCode (fun _ _ : Fin 1 => (1 : ℚ)) (fun _ => (1 : ℚ)) 1 = [] := by decide +kernel
-- Every actual target is bounded. A totalized out-of-range address can wrap,
-- so the schedule membership premise in compilerRequests_target is essential.
example : (compilerOutput 1 0 7).val = 1 ∧ (compilerOutput 1 0 7).val ≠ 8 := by decide +kernel
example : (compilerOld 3 2).map Fin.val = [0,1,2] ∧
    ((List.finRange 2).map (compilerLabel 3 2)).map Fin.val = [6,7] ∧
    (compilerWork 3 2).map Fin.val = [11,12,13,14,15,16] := by decide +kernel
example : (compilerHigh 3 2 0).map Fin.val = [4,5] ∧
    (compilerHigh 3 2 1).map Fin.val = [5] ∧ compilerHigh 3 2 2 = [] := by decide +kernel
example : (compilerControl 3 2).val = 9 ∧ (compilerExtra 3 2).val = 10 ∧
    (compilerFlag 3 2).val = 8 := by decide +kernel

end Tests.CouplingCPDyadicCompiler
