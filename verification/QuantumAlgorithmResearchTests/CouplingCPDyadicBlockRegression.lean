import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicBlock
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers of the actual H/SELECT/H block and arbitrary-selector frame. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicBlock
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    finiteWordLegal N (blockCode label flag target work e₀ e₁ e₂) = true ∧
      finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂) ∈
        Matrix.unitaryGroup (Reg N) ℂ ∧
      QueryCount (finiteCodeCircuit N (blockCode label flag target work e₀ e₁ e₂)) = 0 ∧
      GateCount (finiteCodeCircuit N (blockCode label flag target work e₀ e₁ e₂)) =
        2 * q + selectCost label e₀ e₁ e₂ (2 ^ q) ∧
      GateCount (finiteCodeCircuit N (blockCode label flag target work e₀ e₁ e₂)) ≤
        2 * q + 12 * (1 + q * (32 * q + 1)) + 24 ∧
      ∀ x : Reg N, (∀ i, x (label i) = false) → x flag = false →
        (∀ w ∈ work, x w = false) → ∀ output : Bool,
        ApplyGate (finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂))
          (Qatlib.Foundations.PureStateMath.Ket x) (Function.update x target output) =
            blockTargetMatrix q e₀ e₁ e₂ output (x target) :=
  block_endpoint label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2

-- The full output identity retains H applied to every selected numeric fiber.
example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x : Reg N) (hl : ∀ i, x (label i) = false) (hf : x flag = false)
    (hc : ∀ w ∈ work, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ q • ∑ j : Fin (2 ^ q),
        phaseSign (selectKind e₀ e₁ e₂ j.val) true (x target) •
          ApplyGate (finiteCodeWordMatrix N (labelFairWord label))
            (Qatlib.Foundations.PureStateMath.Ket (Function.update (labelFill label x j) target
              (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ j.val).val)))) :=
  blockCode_vector label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2 x hl hf hc

-- Crucially, there is NO clean-selector premise in this full frame invariant.
example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x y : Reg N) (hx : x flag = false ∧ ∀ w ∈ work, x w = false)
    (hy : ¬(y flag = false ∧ ∀ w ∈ work, y w = false)) :
    finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂) y x = 0 :=
  blockCode_preserves_frame label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2 x y hx hy

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label) :
    (finiteCodeWordMatrix N (labelFairWord label)).conjTranspose =
      finiteCodeWordMatrix N (labelFairWord label) := fairWord_selfadjoint label hinj

-- Negative signed differences must survive the cast, rather than Nat subtraction.
example : blockTargetMatrix 2 0 1 1 false false = -(1 / 4 : ℂ) := by
  norm_num [blockTargetMatrix, Matrix.mul_apply, PauliX, PauliZ, permMatrix]
example : blockTargetMatrix 2 0 1 1 false true = (3 / 4 : ℂ) := by
  norm_num [blockTargetMatrix, Matrix.mul_apply, PauliX, PauliZ, permMatrix]

-- Width zero still has one selector value. These are word fixtures, not claims
-- about all four counts being produced by a normalized rotation request.
example : blockTargetMatrix 0 1 1 1 = (1 : Matrix Bool Bool ℂ) := by
  simp [blockTargetMatrix]
example : blockTargetMatrix 0 0 1 1 = -(1 : Matrix Bool Bool ℂ) := by
  simp [blockTargetMatrix]
example : blockTargetMatrix 0 0 0 1 = PauliX * PauliZ := by
  simp [blockTargetMatrix]
example : blockTargetMatrix 0 0 0 0 = -(PauliX * PauliZ) := by
  simp [blockTargetMatrix]

private def noLabel : Fin 0 → Fin 2 := Fin.elim0
example : (blockCode noLabel 0 1 [] 1 1 1).length = 0 := by decide +kernel
example : (blockCode noLabel 0 1 [] 0 1 1).length = 6 := by decide +kernel
example : (blockCode noLabel 0 1 [] 0 0 1).length = 6 := by decide +kernel
example : (blockCode noLabel 0 1 [] 0 0 0).length = 10 := by decide +kernel
example (x : Reg 2) (hx : x 0 = false) :
    ApplyGate (finiteCodeWordMatrix 2 (blockCode noLabel 0 1 [] 0 0 0)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x 1 then (1 : ℂ) else -1) • Qatlib.Foundations.PureStateMath.Ket (Function.update x 1 (!(x 1))) := by
  have hi : Function.Injective noLabel := by intro i; exact Fin.elim0 i
  have h := selectCode_action noLabel hi (0 : Fin 2) 1 [] (by decide +kernel)
    (by decide) 0 0 0 (by decide) (by decide) (by decide) x hx (by simp)
  simpa [blockCode, labelFairWord, selectKind, phaseSign] using h

private def sparseLabel (i : Fin 2) : Fin 8 := if i = 0 then 1 else 3
private def sparseInput (t : Bool) : Reg 8 := fun w => if w = 2 then t else decide (w = 6)

-- This IS the actual q=2,p=1/2 count fixture, with a nonzero spectator.
example : (blockCode sparseLabel 0 2 [4, 5] 2 3 4).length = 100 := by decide +kernel
example (input output : Bool) :
    ApplyGate (finiteCodeWordMatrix 8 (blockCode sparseLabel 0 2 [4, 5] 2 3 4))
      (Qatlib.Foundations.PureStateMath.Ket (sparseInput input)) (Function.update (sparseInput input) 2 output) =
        ((1 / 4 : ℂ) • (1 : Matrix Bool Bool ℂ) + (1 / 4 : ℂ) • (PauliX * PauliZ)) output input := by
  have h := blockCode_corner sparseLabel (by decide +kernel) (0 : Fin 8) 2 [4, 5]
    (by decide +kernel) (by decide) 2 3 4 (by decide) (by decide) (by decide)
    (sparseInput input) (by intro i; fin_cases i <;> simp [sparseInput, sparseLabel])
    (by simp [sparseInput]) (by simp [sparseInput]) output
  convert h using 1
  norm_num [blockTargetMatrix, sparseInput]

#print axioms block_endpoint
#print axioms blockCode_vector
#print axioms blockCode_preserves_frame
#print axioms sum_selectKind
end Tests.CouplingCPDyadicBlock
