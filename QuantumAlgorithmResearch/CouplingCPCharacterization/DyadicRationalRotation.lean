import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRationalOAA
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

/-! # The actual rational rotation emitter, including endpoint shortcuts

The negative endpoint J is the native inverse Z/X word, with its full phase.
No angle or real square root is evaluated by the emitted program.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

def endpointZeroCode {N : ℕ} (negative : Bool) (target : Fin N) : List FiniteGateCode :=
  if negative then minusCode target else []

def endpointOneCode {N : ℕ} (negative : Bool) (target : Fin N) : List FiniteGateCode :=
  if negative then [.x target.val] ++ zCode target else zCode target ++ [.x target.val]

def rationalRotationCode {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) : List FiniteGateCode :=
  if p = 0 then endpointZeroCode negativeC target
  else if p = 1 then endpointOneCode negativeS target
  else rationalOAACode p negativeC negativeS label flag target ws

private theorem wire_smul {N : ℕ} (target : Fin N) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    wireGate N target (c • A) = c • wireGate N target A := by
  ext y x
  simp only [wireGate_apply, Matrix.smul_apply, smul_eq_mul]
  split <;> simp

private theorem x_matrix {N : ℕ} (target : Fin N) :
    finiteCodeWordMatrix N [.x target.val] = wireGate N target PauliX := by
  simp [finite_phase_word_cons, finiteCodeMatrix, target.isLt,
    show finiteCodeWordMatrix N [] = 1 from rfl]

theorem endpointZeroCode_matrix {N : ℕ} (negative : Bool) (target : Fin N) :
    finiteCodeWordMatrix N (endpointZeroCode negative target) =
      wireGate N target (realRotation (signedRoot negative 1) 0) := by
  cases negative
  · simp [endpointZeroCode, signedRoot, realRotation, wireGate_one,
      show finiteCodeWordMatrix N [] = 1 from rfl]
  · rw [endpointZeroCode, if_pos rfl, minusCode_matrix]
    simp only [signedRoot, ↓reduceIte, Rat.cast_one, Real.sqrt_one, realRotation_scalar,
      Complex.ofReal_neg, Complex.ofReal_one]
    rw [wire_smul, wireGate_one, neg_one_smul]

theorem endpointOneCode_matrix {N : ℕ} (negative : Bool) (target : Fin N) :
    finiteCodeWordMatrix N (endpointOneCode negative target) =
      wireGate N target (realRotation 0 (signedRoot negative 1)) := by
  have hzx : PauliZ * PauliX = -(PauliX * PauliZ) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, PauliX, PauliZ, permMatrix]
  cases negative
  · simp only [endpointOneCode, Bool.false_eq_true, ↓reduceIte, finiteWordMatrix_append,
      x_matrix, zCode_matrix, wireGate_mul, signedRoot, Rat.cast_one, Real.sqrt_one,
      realRotation, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
  · simp only [endpointOneCode, ↓reduceIte, finiteWordMatrix_append, x_matrix, zCode_matrix,
      wireGate_mul, signedRoot, Rat.cast_one, Real.sqrt_one, realRotation, Complex.ofReal_zero,
      zero_smul, zero_add, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hzx]

/-- Actual rational request, with integer-produced counts in the interior
and exact endpoint shortcuts. No numerical accuracy premise remains. -/
theorem rationalRotation_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (negativeC negativeS : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (rationalRotationCode p negativeC negativeS label flag target ws) -
      wireGate N target (realRotation (signedRoot negativeC (1 - p)) (signedRoot negativeS p))) *
        workZeroProjector label flag ws) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) := by
  by_cases h0 : p = 0
  · subst p
    have hs : signedRoot negativeS 0 = 0 := by cases negativeS <;> simp [signedRoot]
    simp [rationalRotationCode, endpointZeroCode_matrix, hs, workColumns]
    positivity
  · by_cases h1 : p = 1
    · subst p
      have hc : signedRoot negativeC 0 = 0 := by cases negativeC <;> simp [signedRoot]
      simp [rationalRotationCode, endpointOneCode_matrix, hc, workColumns]
      positivity
    · simpa only [rationalRotationCode, if_neg h0, if_neg h1] using
        rationalOAA_physical_reference_error p hp hp1 hq negativeC negativeS label hinj flag target ws hd hw

def rationalRotationCost {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) : ℕ :=
  if p = 0 then if negativeC then 10 else 0
  else if p = 1 then 5
  else oaaCost label (rationalE0 p q negativeC negativeS)
    (rationalE1 p q negativeC negativeS) (rationalE2 p q negativeC negativeS)

theorem rationalRotationCode_length {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) :
    (rationalRotationCode p negativeC negativeS label flag target ws).length =
      rationalRotationCost p negativeC negativeS label := by
  by_cases h0 : p = 0
  · simp only [rationalRotationCode, rationalRotationCost, if_pos h0]
    cases negativeC <;> simp [endpointZeroCode, minusCode_length]
  · by_cases h1 : p = 1
    · simp only [rationalRotationCode, rationalRotationCost, if_neg h0, if_pos h1]
      cases negativeS <;> simp [endpointOneCode, zCode]
    · simpa only [rationalRotationCode, rationalRotationCost, if_neg h0, if_neg h1,
        rationalOAACode] using oaaCode_length label flag target ws hw
          (rationalE0 p q negativeC negativeS) (rationalE1 p q negativeC negativeS)
          (rationalE2 p q negativeC negativeS)

theorem rationalRotationCost_le {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) :
    rationalRotationCost p negativeC negativeS label ≤ 36 * q * (32 * q + 1) + 134 * q + 186 := by
  unfold rationalRotationCost
  split_ifs
  · omega
  · omega
  · omega
  · exact oaaCost_le label _ _ _

theorem rationalRotationCode_legal {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    finiteWordLegal N (rationalRotationCode p negativeC negativeS label flag target ws) = true := by
  unfold rationalRotationCode
  split_ifs
  · cases negativeC <;> simp [endpointZeroCode, minusCode, zCode,
      finiteWordLegal, finiteCodeLegal, target.isLt]
  · cases negativeS <;> simp [endpointOneCode, zCode, finiteWordLegal, finiteCodeLegal, target.isLt]
  · exact oaaCode_legal label flag target ws hd hw _ _ _

/-- The same executable rational word supplies its output error and all
literal quantum fees. Classical integer bit-costs are not asserted here. -/
theorem rationalRotation_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (negativeC negativeS : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    finiteWordLegal N (rationalRotationCode p negativeC negativeS label flag target ws) = true ∧
    finiteCodeWordMatrix N (rationalRotationCode p negativeC negativeS label flag target ws) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (rationalRotationCode p negativeC negativeS label flag target ws)) = 0 ∧
    GateCount (finiteCodeCircuit N (rationalRotationCode p negativeC negativeS label flag target ws)) =
      rationalRotationCost p negativeC negativeS label ∧
    rationalRotationCost p negativeC negativeS label ≤ 36 * q * (32 * q + 1) + 134 * q + 186 ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (rationalRotationCode p negativeC negativeS label flag target ws) -
      wireGate N target (realRotation (signedRoot negativeC (1 - p)) (signedRoot negativeS p))) *
        workZeroProjector label flag ws) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) := by
  have hl := rationalRotationCode_legal p negativeC negativeS label flag target ws hd hw
  refine ⟨hl, (finite_code_word_determinant_invariant N _ hl).1,
    (finiteCodeCircuit_counts N _).1, ?_, rationalRotationCost_le p negativeC negativeS label,
    rationalRotation_physical_reference_error p hp hp1 hq negativeC negativeS label hinj flag target ws hd hw⟩
  rw [(finiteCodeCircuit_counts N _).2, rationalRotationCode_length p negativeC negativeS label flag target ws hw]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
