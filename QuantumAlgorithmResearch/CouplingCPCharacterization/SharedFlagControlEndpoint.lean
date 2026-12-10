import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedFlagReflection
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedOuterControl
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual paid coherent reflection with its ideal reference error

The input frame has arbitrary coherent outer flag, zero extra and fresh
reflection scratch. All prepared internal bits and physical outputs remain.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

def sharedFlagTrue {J : Type*} [Fintype J] [DecidableEq J] : Matrix (J × Bool) (J × Bool) ℂ :=
  Matrix.diagonal (fun x => if x.2 then 1 else 0)

theorem sharedFlagTrue_projection {J : Type*} [Fintype J] [DecidableEq J] :
    IsStarProjection (sharedFlagTrue (J := J)) := by
  rw [isStarProjection_iff']
  constructor
  · rw [sharedFlagTrue,Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    cases x.2 <;> simp
  · ext x y
    by_cases hxy : x = y
    · subst y
      simp [sharedFlagTrue]
    · simp [sharedFlagTrue,hxy,Ne.symm hxy]

noncomputable def sharedFlagControlledReflectionMatrix (s r q : ℕ) (v : List ℚ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  fun y x => if x (sharedOuterFlag s r q) then sharedFlagReflectionMatrix s r q v y x
    else (1 : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) y x

theorem sharedFlagControlledReflection_factor (s r q : ℕ) (v : List ℚ) :
    (finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
      sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q =
    ((finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
      sharedFlagReflectionMatrix s r q v) * sharedFlagFrame s r q) * (sharedFlagTrue (J := WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))) := by
  ext y ⟨a,b⟩
  have hae := a.property.2 (sharedOuterExtra s r q) (by simp [sharedFreshWork])
  have hne : sharedOuterExtra s r q ≠ sharedOuterFlag s r q := by
    intro h
    have he := congrArg Fin.val h
    dsimp [sharedOuterExtra,sharedOuterFlag] at he
    omega
  have hx : Function.update a.val (sharedOuterFlag s r q) b (sharedOuterExtra s r q) = false := by
    rw [Function.update_of_ne hne,hae]
  rw [sharedFlagFrame_mul,sharedFlagTrue,Matrix.mul_diagonal,sharedFlagFrame_mul]
  simp only [Matrix.sub_apply,sharedFlagControlledReflectionMatrix]
  rw [sharedOuterReflection_columns s r q v _ y hx]
  cases b <;> simp

theorem sharedFlagControlledReflection_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
        sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ 4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) := by
  rw [sharedFlagControlledReflection_factor]
  have hk (M : Matrix (Reg (sharedWidth s r q))
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool) ℂ) :
      (M * (sharedFlagTrue (J := WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)))) ⊗ₖ (1 : Matrix R R ℂ) =
        (M ⊗ₖ (1 : Matrix R R ℂ)) * ((sharedFlagTrue (J := WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))) ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hk]
  have hp : IsStarProjection (sharedFlagTrue (J := WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ⊗ₖ
      (1 : Matrix R R ℂ)) := by
    rw [isStarProjection_iff']
    have h := (isStarProjection_iff'.mp (sharedFlagTrue_projection
      (J := WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))))
    constructor
    · rw [← Matrix.mul_kronecker_mul,h.1,Matrix.one_mul]
    · change (sharedFlagTrue (J := WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ = _
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
      exact congrArg (fun A => A ⊗ₖ (1 : Matrix R R ℂ)) h.2
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ hp)).trans
      (sharedFlagReflection_error s r q hq v hs hv))

theorem sharedFlagControlledReflection_unitary (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    sharedFlagControlledReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  let U := sharedFlagReflectionMatrix s r q v
  have hU : Uᴴ*U=1 := Unitary.star_mul_self_of_mem (sharedFlagReflection_unitary s r q v hs hv)
  have hb := sharedFlagReflection_preservesOuter s r q v
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext y x
  by_cases hx : x (sharedOuterFlag s r q) = true <;> by_cases hy : y (sharedOuterFlag s r q) = true
  · change (∑ z, star (if y (sharedOuterFlag s r q) then U z y else (1 : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) z y) *
      (if x (sharedOuterFlag s r q) then U z x else (1 : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) z x)) = _
    simp only [hx,hy,if_true]
    exact congrArg (fun M => M y x) hU
  · have hyf : y (sharedOuterFlag s r q) = false := Bool.eq_false_iff.mpr hy
    have hne : y ≠ x := by
      intro h
      have he := congrArg (fun z : Reg (sharedWidth s r q) => z (sharedOuterFlag s r q)) h
      simp [hyf,hx] at he
    have hz : sharedFlagReflectionMatrix s r q v y x = 0 := hb x y (by simp [hyf,hx])
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedFlagControlledReflectionMatrix,
      hx,hy,Matrix.one_apply,hne,hz]
  · have hxf : x (sharedOuterFlag s r q) = false := Bool.eq_false_iff.mpr hx
    have hne : y ≠ x := by
      intro h
      have he := congrArg (fun z : Reg (sharedWidth s r q) => z (sharedOuterFlag s r q)) h
      simp [hy,hxf] at he
    have hz : sharedFlagReflectionMatrix s r q v x y = 0 := hb y x (by simp [hxf,hy])
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedFlagControlledReflectionMatrix,
      hx,hy,Matrix.one_apply,hne,hz]
  · simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sharedFlagControlledReflectionMatrix,
      hx,hy,Matrix.one_apply,eq_comm]

/-- Same emitted paid control, with the correctly extended ideal target,
full physical/reference error, derived input/direction Gram and exact fees. -/
theorem sharedFlagControlledReflection_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedOuterReflectionWord s r q v)) =
      sharedOuterReflectionBill s r q v ∧
    sharedOuterReflectionBill s r q v ≤ 17 * sharedReflectionBill s r q v ∧
    (sharedFlagFrame s r q)ᴴ * sharedFlagFrame s r q = 1 ∧
    (sharedFlagDirectionMatrix s r q v)ᴴ * sharedFlagDirectionMatrix s r q v = 1 ∧
    sharedFlagControlledReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
        sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ 4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) ∧
    (∀ x y : Reg (sharedWidth s r q), x (sharedOuterExtra s r q) = false →
      y (sharedOuterExtra s r q) ≠ false →
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) y x = 0) := by
  have h := sharedOuterReflection_endpoint s r q v
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,sharedFlagFrame_isometry s r q,
    sharedFlagDirectionMatrix_isometry s r q v hs hv,sharedFlagControlledReflection_unitary s r q v hs hv,
    sharedFlagControlledReflection_error s r q hq v hs hv,h.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
