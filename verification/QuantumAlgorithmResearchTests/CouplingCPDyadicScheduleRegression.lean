import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicReverseWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict all-output ordered-word hybrid and actual-source consumers.
The comparison is the explicit ideal product, not a row-isometry certificate. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicSchedule
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped Classical Matrix.Norms.L2Operator Kronecker

-- No support or clean-output condition on the actual prefix A.
example {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (flag : Fin N) (ws : List (Fin N)) (Q : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ)
    (A B V U : Matrix (Reg N) (Reg N) ℂ) (hB : PreservesWork flag ws B)
    (hQ : workMatrix flag ws B * Q = Q * workMatrix flag ws B)
    (hV : V ∈ Matrix.unitaryGroup (Reg N) ℂ)
    (hBF : workMatrix flag ws B ∈ Matrix.unitaryGroup (WorkBasis flag ws) ℂ) :
    ‖(workColumns flag ws (V*A-U*B)*Q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖(workColumns flag ws (A-B)*Q) ⊗ₖ (1 : Matrix R R ℂ)‖ +
      ‖(workColumns flag ws (V-U)*Q) ⊗ₖ (1 : Matrix R R ℂ)‖ :=
  physical_hybrid_step_reference flag ws Q A B V U hB hQ hV hBF

example {R : Type*} [Fintype R] [DecidableEq R] {q N : ℕ}
    (hq : 2 ≤ q) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag : Fin N) (ws : List (Fin N)) (rs : List (RowRotationRequest N))
    (maxControls : ℕ) (hw : q-1 ≤ ws.length)
    (hv : ∀ r ∈ rs, 0 ≤ r.probability ∧ r.probability ≤ 1 ∧
      (c :: extra :: r.target :: flag :: ((List.finRange q).map label ++ ws)).Nodup ∧
      (c :: (r.controls ++ ws)).Nodup ∧ r.controls.length-1 ≤ ws.length)
    (hc : ∀ r ∈ rs, r.controls.length ≤ maxControls) :
    finiteWordLegal N (rowScheduleCode label c extra flag ws rs) = true ∧
    finiteCodeWordMatrix N (rowScheduleCode label c extra flag ws rs) ∈ Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (rowScheduleCode label c extra flag ws rs)) = 0 ∧
    GateCount (finiteCodeCircuit N (rowScheduleCode label c extra flag ws rs)) =
      (rs.map (rowRequestCost label flag ws)).sum ∧
    (rs.map (rowRequestCost label flag ws)).sum ≤ rs.length *
      (2*(32*maxControls+1)+17*(36*q*(32*q+1)+134*q+186)) ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N (rowScheduleCode label c extra flag ws rs) -
      rowScheduleIdeal c ws rs) * workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ (rs.length : ℝ) * (12 / ((2^q : ℕ) : ℝ)) :=
  rowSchedule_endpoint hq label hinj c extra flag ws rs maxControls hw hv hc

example {R : Type*} [Fintype R] [DecidableEq R] {n N : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (precision : ℕ) (label : Fin (rowSelectorBits n precision) → Fin N)
    (hinj : Function.Injective label) (old : List (Fin N)) (output : ℕ → Fin N)
    (c extra flag : Fin N) (ws : List (Fin N)) (hw : rowSelectorBits n precision-1 ≤ ws.length)
    (hl : ∀ r ∈ reverseRowRequests P π old output, RowRequestLayout label c extra flag ws r) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N (reverseRowCode P π old output label c extra flag ws) -
      rowScheduleIdeal c ws (reverseRowRequests P π old output)) * workZeroProjector label flag ws *
      workExtraProjector flag ws extra) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) :=
  reverseRow_physical_reference_error P π hP hπ precision label hinj old output c extra flag ws hw hl

example {n q N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (old : List (Fin N)) (output : ℕ → Fin N) (label : Fin q → Fin N)
    (c extra flag : Fin N) (ws : List (Fin N)) (ho : old.length ≤ rowAddressBits n)
    (hw : q-1 ≤ ws.length)
    (ht : ∀ r ∈ reverseRowRequests P π old output, r.controls.length-2 ≤ ws.length) :
    GateCount (finiteCodeCircuit N (reverseRowCode P π old output label c extra flag ws)) =
      rowScheduleCost label flag ws (reverseRowRequests P π old output) ∧
    rowScheduleCost label flag ws (reverseRowRequests P π old output) ≤ rowRotationSlots n *
      (2*(32*(2*rowAddressBits n)+1)+17*(36*q*(32*q+1)+134*q+186)) :=
  reverseRowCode_gate_bound P π old output label c extra flag ws ho hw ht

private def identityKernel : Fin 2 → Fin 2 → ℚ := fun a x => if a = x then 1 else 0
private def law : Fin 2 → ℚ := fun _ => 1/2
private def labels : Fin 7 → Fin 32 := fun i => ⟨2+i.val, by omega⟩
private def output (i : ℕ) : Fin 32 := Fin.ofNat 32 (1+i)
private def work : List (Fin 32) := (List.range 7).map (fun i => Fin.ofNat 32 (12+i))
-- No nontrivial p in (0,1), yet both live tests are charged for both rows.
example : (reverseRowRequests identityKernel law [0] output).length = 2 := by decide +kernel
example : (reverseRowCode identityKernel law [0] output labels 10 11 9 work).length = 12 := by decide +kernel
example : ((reverseRowRequests identityKernel law [0] output).filter
    (fun r => 0 < r.probability && r.probability < 1)).length = 0 := by decide +kernel
example : rowScheduleCode labels 10 11 9 work [] = [] := by rfl
example : reverseRowRequests (fun _ _ : Fin 1 => (1 : ℚ)) (fun _ => (1 : ℚ))
    ([] : List (Fin 32)) output = [] := by decide +kernel
example (c : Fin 32) : rowScheduleIdeal c work [] = 1 := by rfl

end Tests.CouplingCPDyadicSchedule
