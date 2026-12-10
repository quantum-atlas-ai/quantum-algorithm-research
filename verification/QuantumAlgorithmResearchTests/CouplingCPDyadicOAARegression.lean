import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicOAA
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CoherentSim.ResetDiscard

/-! Strict same-word consumers: native inverse, actual reflection and full OAA. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicOAA
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

-- Global matrix adjoint, including dirty flag/work. No endpoint ordering needed.
example {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ) :
    finiteCodeWordMatrix N (inverseBlockCode label flag target work e₀ e₁ e₂) =
      (finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂)).conjTranspose :=
  inverseBlockCode_matrix label flag target work hd hw e₀ e₁ e₂

example : inversePhaseCode (0 : Fin 2) 1 1 = zCode (0 : Fin 2) := rfl
example : inversePhaseCode (0 : Fin 2) 1 1 ≠ finiteWordAdjoint (phaseCode (0 : Fin 2) 1 1) := by decide +kernel

-- Selector arbitrary; reflection law is explicitly restricted to zero flag/work.
example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup) (hw : q - 1 ≤ work.length)
    (x : Reg N) (hx : x flag = false ∧ ∀ w ∈ work, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (reflectionCode label flag work)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if labelValue label x = 0 then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x :=
  reflectionCode_action label hinj flag work hd hw x hx

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup) (hw : q - 1 ≤ work.length) :
    workMatrix flag work (finiteCodeWordMatrix N (reflectionCode label flag work)) =
      1 - 2 * workZeroProjector label flag work :=
  reflectionCode_workMatrix label hinj flag work hd hw

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    finiteWordLegal N (oaaCode label flag target work e₀ e₁ e₂) = true ∧
      finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂) ∈
        Matrix.unitaryGroup (Reg N) ℂ ∧
      PreservesWork flag work (finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂)) ∧
      workMatrix flag work (finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂)) ∈
        Matrix.unitaryGroup (WorkBasis flag work) ℂ ∧
      QueryCount (finiteCodeCircuit N (oaaCode label flag target work e₀ e₁ e₂)) = 0 ∧
      GateCount (finiteCodeCircuit N (oaaCode label flag target work e₀ e₁ e₂)) =
        oaaCost label e₀ e₁ e₂ ∧
      oaaCost label e₀ e₁ e₂ ≤ 36 * q * (32 * q + 1) + 134 * q + 186 ∧
      workMatrix flag work (finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂)) =
        ObliviousAmplitudeAmplification (workZeroProjector label flag work)
          (workMatrix flag work (finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂))) :=
  oaa_endpoint label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2

-- Cubic of the actual entire physical corner, with every spectator present.
example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    let P := workZeroProjector label flag work
    let B := workMatrix flag work (finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂))
    let C := P * B * P
    P * workMatrix flag work (finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂)) * P =
      3 * C - 4 * (C * C.conjTranspose * C) :=
  oaaCode_cubic label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x y : WorkBasis flag work) :
    (workZeroProjector label flag work *
      workMatrix flag work (finiteCodeWordMatrix N (blockCode label flag target work e₀ e₁ e₂)) *
        workZeroProjector label flag work) y x =
      if labelValue label x.val = 0 ∧ labelValue label y.val = 0 ∧
          (∀ w, w ≠ target → y.val w = x.val w)
      then blockTargetMatrix q e₀ e₁ e₂ (y.val target) (x.val target) else 0 :=
  blockCode_projected_entry label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2 x y

private def sparseLabel (i : Fin 2) : Fin 8 := if i = 0 then 1 else 3
example : (inverseBlockCode sparseLabel 0 2 [4, 5] 2 3 4).length = 100 := by decide +kernel
example : (reflectionCode sparseLabel 0 [4, 5]).length = 42 := by decide +kernel
example : (oaaCode sparseLabel 0 2 [4, 5] 2 3 4).length = 394 := by decide +kernel
example : oaaCost sparseLabel 2 3 4 = 394 := by decide +kernel

-- The generic q=0 OAA fixture has P=1 and acts as -B, not +B. Actual rational
-- rotation requests require b>=2 and use separate p=0/1 shortcut words.
private def noLabel : Fin 0 → Fin 2 := Fin.elim0
example : (reflectionCode noLabel 0 []).length = 6 := by decide +kernel
example : (oaaCode noLabel 0 1 [] 1 1 1).length = 22 := by decide +kernel
example :
    workMatrix (0 : Fin 2) [] (finiteCodeWordMatrix 2 (oaaCode noLabel 0 1 [] 1 1 1)) = -1 := by
  have hi : Function.Injective noLabel := by intro i; exact Fin.elim0 i
  have h := oaaCode_workMatrix noLabel hi (0 : Fin 2) 1 [] (by decide +kernel)
    (by decide) 1 1 1 (by decide) (by decide) (by decide)
  have hP : workZeroProjector noLabel (0 : Fin 2) [] = 1 := by
    have hz (x : WorkBasis (0 : Fin 2) []) : labelValue noLabel x.val = 0 :=
      (labelValue_zero_iff noLabel x.val).mpr (by intro i; exact Fin.elim0 i)
    ext x y
    simp only [workZeroProjector, Matrix.diagonal_apply, hz, ite_true, Matrix.one_apply]
  have hB : blockCode noLabel (0 : Fin 2) 1 [] 1 1 1 = [] := by decide +kernel
  rw [hP, hB] at h
  rw [show finiteCodeWordMatrix 2 [] = (1 : Matrix (Reg 2) (Reg 2) ℂ) from rfl,
    workMatrix_one] at h
  rw [h]
  unfold ObliviousAmplitudeAmplification
  simp only [star_one]
  noncomm_ring

#print axioms inverseBlockCode_matrix
#print axioms reflectionCode_workMatrix
#print axioms workMatrix_unitary
#print axioms preservesWork_star
#print axioms oaa_endpoint
#print axioms oaaCode_cubic
#print axioms blockCode_projected_entry
end Tests.CouplingCPDyadicOAA
