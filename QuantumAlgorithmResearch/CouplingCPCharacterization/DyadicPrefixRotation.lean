import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicReverseRows
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicControlledRotation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Same prefix request to actual controlled positive literal rotation

This is one numeric prefix request, including the zero-mass skip. The outer
pattern test, whole tree scheduling and hybrid composition remain separate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

def prefixControlledRotationCode {q N : ℕ} (row : List ℚ) (bit pref : ℕ)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N)) : List FiniteGateCode :=
  match prefixRequest row bit pref with
  | none => []
  | some p => controlledRationalRotationCode p false false label c extra flag target ws

/-- The zero request has literally empty middle code, including when the
compiler skips an entirely zero subtree. No outer test fee is equated. -/
theorem prefixControlledRotationCode_eq {q N : ℕ} (row : List ℚ) (bit pref : ℕ)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N)) :
    prefixControlledRotationCode row bit pref label c extra flag target ws =
      controlledRationalRotationCode (prefixProbability row bit pref) false false
        label c extra flag target ws := by
  by_cases hz : prefixMass row (bit+1) pref = 0
  · simp [prefixControlledRotationCode, prefixRequest, hz, prefixProbability,
      controlledRationalRotationCode, nativeRationalRotation, nativeControl]
  · simp [prefixControlledRotationCode, prefixRequest, hz]

/-- A source-derived rational conditional request consumes the previously
proved actual control endpoint, with no supplied probability/error bound. -/
theorem prefixControlledRotation_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (row : List ℚ) (hn : ∀ p ∈ row, 0 ≤ p) (bit pref : ℕ) (hq : 2 ≤ q)
    (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q-1 ≤ ws.length) :
    finiteWordLegal N (prefixControlledRotationCode row bit pref label c extra flag target ws) = true ∧
    finiteCodeWordMatrix N (prefixControlledRotationCode row bit pref label c extra flag target ws) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (prefixControlledRotationCode row bit pref label c extra flag target ws)) = 0 ∧
    GateCount (finiteCodeCircuit N (prefixControlledRotationCode row bit pref label c extra flag target ws)) =
      controlledRationalRotationCost (prefixProbability row bit pref) false false label flag target ws ∧
    controlledRationalRotationCost (prefixProbability row bit pref) false false label flag target ws ≤
      17*(36*q*(32*q+1)+134*q+186) ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (prefixControlledRotationCode row bit pref label c extra flag target ws) -
      coherentMatrix c (wireGate N target
        (realRotation (signedRoot false (1-prefixProbability row bit pref))
          (signedRoot false (prefixProbability row bit pref))))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) := by
  rw [prefixControlledRotationCode_eq]
  have hp := prefixProbability_bounds row hn bit pref
  exact controlledRationalRotation_endpoint (prefixProbability row bit pref) hp.1 hp.2 hq false false
    label hinj c extra flag target ws hd hw

/-- The same finite physical component, now from actual dense P/π data.
Neither the reverse row nor conditional probability bounds are certificates. -/
theorem rationalReversePrefix_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {n q N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (a : Fin n) (bit pref : ℕ) (hq : 2 ≤ q)
    (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q-1 ≤ ws.length) :
    (rationalReverseRow P π a).sum = 1 ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (prefixControlledRotationCode (rationalReverseRow P π a) bit pref label c extra flag target ws) -
      coherentMatrix c (wireGate N target
        (realRotation (signedRoot false (1-prefixProbability (rationalReverseRow P π a) bit pref))
          (signedRoot false (prefixProbability (rationalReverseRow P π a) bit pref))))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) := by
  exact ⟨rationalReverseRow_sum P π hπ hstationary a,
    (prefixControlledRotation_endpoint (rationalReverseRow P π a)
      (rationalReverseRow_nonneg P π hP hπ a) bit pref hq label hinj c extra flag target ws hd hw).2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
