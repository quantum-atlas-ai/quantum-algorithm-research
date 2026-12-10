import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicSelectWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers of the ACTUAL dyadic ladder and prefix comparator. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicControl
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

example {N : ℕ} (target : Fin N) (controls work : List (Fin N))
    (hd : (target :: (controls ++ work)).Nodup) (hw : controls.length - 2 ≤ work.length) :
    finiteWordLegal N (mcxCode target controls work) = true ∧
      QueryCount (finiteCodeCircuit N (mcxCode target controls work)) = 0 ∧
      GateCount (finiteCodeCircuit N (mcxCode target controls work)) =
        (if controls.length < 2 then 1 else 30 * (controls.length - 2) + 15) ∧
      ∀ x : Reg N, (∀ w ∈ work, x w = false) →
        Run 1 (finiteCodeCircuit N (mcxCode target controls work)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x target (x target ^^ controls.all x)) :=
  mcx_endpoint target controls work hd hw

-- Three controls and ONLY one clean work bit separates this word from rawMultiX.
example (x : Reg 5) (hc : x 4 = false) :
    Run 1 (finiteCodeCircuit 5 (mcxCode (0 : Fin 5) [1, 2, 3] [4])) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x 0 (x 0 ^^ (x 1 && x 2 && x 3))) := by
  have h := (mcx_endpoint (0 : Fin 5) [1, 2, 3] [4] (by decide) (by decide)).2.2.2 x
    (by simpa using hc)
  simpa [Bool.and_assoc] using h

example : (mcxCode (0 : Fin 5) [1, 2, 3] [4]).length = 45 := by decide +kernel
example : (mcxCode (0 : Fin 3) [1, 2] []).length = 15 := by decide +kernel

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) :
    finiteWordLegal N (comparatorCode label flag work n) = true ∧
      QueryCount (finiteCodeCircuit N (comparatorCode label flag work n)) = 0 ∧
      GateCount (finiteCodeCircuit N (comparatorCode label flag work n)) = comparatorCost label n ∧
      ∀ x : Reg N, (∀ w ∈ work, x w = false) →
        Run 1 (finiteCodeCircuit N (comparatorCode label flag work n)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ decide (labelValue label x < n))) :=
  comparator_endpoint label hinj flag work hd hw n hn

-- Full range is a real X even with no selector wires. No high-bit branch is lost.
example : comparatorCode (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Fin 1) 0 [] 1 = [.x 0] :=
  by decide +kernel
example : comparatorCode (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Fin 1) 0 [] 0 = [] :=
  by decide +kernel
example : comparatorCode (fun i : Fin 3 => (⟨i.val + 1, by omega⟩ : Fin 7)) 0 [4, 5, 6] 8 = [.x 0] :=
  by decide +kernel

example {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) :
    finiteCodeWordMatrix N (inverseComparatorCode label flag work n) =
      (finiteCodeWordMatrix N (comparatorCode label flag work n)).conjTranspose :=
  inverseComparatorCode_matrix label flag work hd hw n

-- The final OAA minus is physical X/Z/X/Z, retaining its full coherent phase.
example {N : ℕ} (target : Fin N) (x : Reg N) :
    Run 1 (finiteCodeCircuit N (minusCode target)) (Qatlib.Foundations.PureStateMath.Ket x) = (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [finite_phase_word_run]
  exact minusCode_action target x
example : (minusCode (0 : Fin 1)).length = 10 := rfl

-- Independent full statement of the four-interval physical SELECT consumer.
example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    finiteWordLegal N (selectCode label flag target work e₀ e₁ e₂ (2 ^ q)) = true ∧
      QueryCount (finiteCodeCircuit N (selectCode label flag target work e₀ e₁ e₂ (2 ^ q))) = 0 ∧
      GateCount (finiteCodeCircuit N (selectCode label flag target work e₀ e₁ e₂ (2 ^ q))) =
        selectCost label e₀ e₁ e₂ (2 ^ q) ∧
      selectCost label e₀ e₁ e₂ (2 ^ q) ≤ 12 * (1 + q * (32 * q + 1)) + 24 ∧
      ∀ x : Reg N, x flag = false → (∀ w ∈ work, x w = false) →
        ApplyGate (finiteCodeWordMatrix N (selectCode label flag target work e₀ e₁ e₂ (2 ^ q))) (Qatlib.Foundations.PureStateMath.Ket x) =
          phaseSign (selectKind e₀ e₁ e₂ (labelValue label x)) true (x target) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update x target
              (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ (labelValue label x)).val))) :=
  select_endpoint label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x : Reg N) (hf : x flag = false) (hc : ∀ w ∈ work, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (selectCode label flag target work e₀ e₁ e₂ (2 ^ q))) (Qatlib.Foundations.PureStateMath.Ket x) =
      phaseSign (selectKind e₀ e₁ e₂ (labelValue label x)) true (x target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target
          (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ (labelValue label x)).val))) :=
  selectCode_action label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2 x hf hc

private def sparseLabel (i : Fin 2) : Fin 8 := if i = 0 then 1 else 3

-- q=2,p=1/2 actual signed-floor counts give endpoints (2,3,4,4).
-- The empty final interval really emits nothing, and lowering costs 96 letters.
example : (selectCode sparseLabel 0 2 [4, 5] 2 3 4 4).length = 96 := by decide +kernel

-- Four one-point bins exercise every sign. This is a word fixture, not a
-- claim that these four counts arise from one normalized rotation request.
private def inputBothOne : Reg 8 := fun w => decide (w = 1 ∨ w = 2 ∨ w = 3)
example :
    ApplyGate (finiteCodeWordMatrix 8 (selectCode sparseLabel 0 2 [4, 5] 1 2 3 4))
      (Qatlib.Foundations.PureStateMath.Ket inputBothOne) = Qatlib.Foundations.PureStateMath.Ket (Function.update inputBothOne 2 false) := by
  have hi : Function.Injective sparseLabel := by decide +kernel
  have hd : ((2 : Fin 8) :: 0 :: ((List.finRange 2).map sparseLabel ++ [4, 5])).Nodup := by decide +kernel
  have hv : labelValue sparseLabel inputBothOne = 3 := by decide +kernel
  have h := selectCode_action sparseLabel hi 0 2 [4, 5] hd (by decide) 1 2 3
    (by decide) (by decide) (by decide) inputBothOne (by decide) (by decide)
  simpa [hv, selectKind, phaseSign, inputBothOne] using h

private def inputTargetZero : Reg 8 := fun w => decide (w = 1 ∨ w = 3)
example :
    ApplyGate (finiteCodeWordMatrix 8 (selectCode sparseLabel 0 2 [4, 5] 1 2 3 4))
      (Qatlib.Foundations.PureStateMath.Ket inputTargetZero) = (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update inputTargetZero 2 true) := by
  have hi : Function.Injective sparseLabel := by decide +kernel
  have hd : ((2 : Fin 8) :: 0 :: ((List.finRange 2).map sparseLabel ++ [4, 5])).Nodup := by decide +kernel
  have hv : labelValue sparseLabel inputTargetZero = 3 := by decide +kernel
  have h := selectCode_action sparseLabel hi 0 2 [4, 5] hd (by decide) 1 2 3
    (by decide) (by decide) (by decide) inputTargetZero (by decide) (by decide)
  simpa [hv, selectKind, phaseSign, inputTargetZero] using h

#print axioms mcx_endpoint
#print axioms comparator_endpoint
#print axioms toffoliCode_selfadjoint
#print axioms inverseComparatorCode_matrix
#print axioms signedIntervalCode_action
#print axioms selectCode_action
#print axioms select_endpoint
#print axioms minusCode_action
end Tests.CouplingCPDyadicControl
