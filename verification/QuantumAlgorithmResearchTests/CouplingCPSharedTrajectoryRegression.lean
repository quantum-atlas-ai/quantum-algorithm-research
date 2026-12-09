import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedTransport
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLowering
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict full physical ideal trajectory, actual sign suffix and transport.
The numerical approximation bound for the unsigned actual tree is open. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace Tests.CouplingCPSharedTrajectory
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

example (s r q outer pref bit : ℕ) (hb : bit < r) (b : Bool) :
    Function.update (sharedRegister s r q outer (pref <<< (bit+1))) (sharedTarget s r q bit) b =
      sharedRegister s r q outer (Nat.bit b pref <<< bit) :=
  sharedRegister_child s r q outer pref bit hb b

example (s r q outer value bit pref : ℕ) (hv : value < 2^r) (hp : pref < 2^(r-(bit+1))) :
    patternMatches ((sharedSystem s r q).drop (bit+1)) pref
      (sharedRegister s r q outer value) = decide (value >>> (bit+1) = pref) :=
  sharedPattern_matches s r q outer value bit pref hv hp

example (s r q bit pref outer value : ℕ) (hb : bit < r)
    (hv : value < 2^r) (hp : pref < 2^(r-(bit+1))) (A : Matrix Bool Bool ℂ) :
    ApplyGate (sharedNodeIdeal s r q bit pref A) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      if value >>> (bit+1) = pref then
        ApplyGate (wireGate (sharedWidth s r q) (sharedTarget s r q bit) A)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) else Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) :=
  sharedNodeIdeal_action s r q bit pref outer value hb hv hp A

example (v : List ℚ) (s r q outer : ℕ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ApplyGate (sharedScheduleIdeal s r q (rowPrefixSchedule (v.map (fun x => (x*x : ℚ))) r))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer 0)) =
      ∑ j ∈ Finset.range (2^r),
        ((Real.sqrt (((v.map (fun x => (x*x : ℚ)))[j]?.getD 0 : ℚ) : ℝ) /
          Real.sqrt ((v.map (fun x => (x*x : ℚ))).sum : ℝ) : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer j) := by
  exact (sharedTreeIdeal_prepares v s r q outer hs hv).trans (sharedFrontier_leaf v s r q outer)

example (v : List ℚ) (s r q outer : ℕ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ApplyGate (sharedSignedIdeal v s r q) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer 0)) =
      ∑ j ∈ Finset.range (2^r),
        (((v[j]?.getD 0 : ℚ) : ℝ) / Real.sqrt ((v.map (fun x => (x*x : ℚ))).sum : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer j) := sharedSignedIdeal_prepares v s r q outer hs hv

example (v : List ℚ) (s r q outer value : ℕ) (hs : v.length ≤ 2^r) (hv : value < 2^r) :
    ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
      (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q))))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      (if v[value]?.getD 0 < 0 then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) :=
  sharedSigns_action v s r q outer value hs hv

example {J R : Type*} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (s r q : ℕ) (v : List ℚ) (D : Matrix (Reg (sharedWidth s r q)) J ℂ) :
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * D -
        sharedSignedIdeal v s r q * D) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedWord s r q v) -
        sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)) * D) ⊗ₖ
          (1 : Matrix R R ℂ)‖ := sharedSigns_reference_transport s r q v D

example {q N : ℕ} (p : ℚ) (hp : p ≠ 1/2) (target : Fin N) (label : Fin q → Fin N)
    (localFlag c extra : Fin N) (ws cs : List (Fin N)) (value : ℕ) :
    sharedLower (sharedTreeNode p target label localFlag c extra ws cs value) =
      if cs = [] then rationalRotationCode p false false label localFlag target ws else
        patternControlledCode p false false label c extra localFlag target cs value ws :=
  sharedTreeNode_nonhalf p hp target label localFlag c extra ws cs value

-- Singleton negative phase is a state action with clean auxiliaries, even
-- though the six-letter actual sign word is not globally minus identity.
example (s q outer : ℕ) :
    ApplyGate (sharedSignedIdeal [-2] s 0 q) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s 0 q outer 0)) =
      (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s 0 q outer 0) := by
  have h := sharedSignedIdeal_prepares [-2] s 0 q outer (by norm_num)
    (by exact ⟨-2, by simp, by norm_num⟩)
  simpa [directionNormSq, directionMass, Real.sqrt_eq_iff_mul_self_eq] using h

-- An out-of-range leaf is fixed by the actual sign loop.
example (s q outer : ℕ) :
    ApplyGate (finiteCodeWordMatrix (sharedWidth s 2 q) (sharedLower
      (sharedSignsNative [-1,2] (sharedSystem s 2 q) (sharedPrefix s 2 q) (sharedWork s 2 q))))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s 2 q outer 3)) = Qatlib.Foundations.PureStateMath.Ket (sharedRegister s 2 q outer 3) := by
  simpa using sharedSigns_action [-1,2] s 2 q outer 3 (by norm_num) (by norm_num)

end Tests.CouplingCPSharedTrajectory
