import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedReflectionProjector
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual shared reflection approximates the normalized direction

The right input frame fixes only the fresh physical suffix. All prepared
bits and every physical output row, including internal failures, remain.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

noncomputable def sharedDirectionReflectionMatrix (s r q : ℕ) (v : List ℚ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  1-(2 : ℂ) • (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ)

theorem sharedDirectionReflection_unitary (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    sharedDirectionReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ :=
  sharedIsometryReflection_unitary _ (sharedDirectionMatrix_isometry s r q v hs hv)

theorem sharedReflection_direction_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) := by
  let F := finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q
  let V := sharedDirectionMatrix s r q v
  let D := F*Fᴴ-V*Vᴴ
  have hact := sharedReflection_actual_projector_columns s r q v
  have he : workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        sharedDirectionReflectionMatrix s r q v) =
      (-2 : ℂ) • workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q) D := by
    ext y x
    have h := congrArg (fun M => M y x) hact
    change finiteCodeWordMatrix _ _ y x.val - (1-(2 : ℂ) • (F*Fᴴ) : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) y x.val = 0 at h
    have hh := sub_eq_zero.mp h
    change finiteCodeWordMatrix _ _ y x.val - (1-(2 : ℂ) • (V*Vᴴ) : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) y x.val = (-2 : ℂ)*D y x.val
    rw [hh]
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he, Matrix.smul_kronecker, norm_smul]
  have hn : ‖(-2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [hn]
  have hk : workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q) D ⊗ₖ (1 : Matrix R R ℂ) =
      (D ⊗ₖ (1 : Matrix R R ℂ)) * (sharedFreshColumns s r q ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← sharedFreshColumns_mul]
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul D (sharedFreshColumns s r q)
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  rw [hk]
  have ha := sharedIsometry_reference_norm (R := R) (sharedFreshColumns s r q) (sharedFreshColumns_isometry s r q)
  have hd := sharedDirection_projector_error (R := R) s r q hq v hs hv
  change ‖D ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ _ at hd
  have hm := (Matrix.l2_opNorm_mul (D ⊗ₖ (1 : Matrix R R ℂ))
    (sharedFreshColumns s r q ⊗ₖ (1 : Matrix R R ℂ))).trans
    (mul_le_of_le_one_right (norm_nonneg _) ha)
  calc
    _ ≤ 2*‖D ⊗ₖ (1 : Matrix R R ℂ)‖ := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ 2*(2*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by ring

/-- Same actual reflection, fresh scratch preservation, full output error
and exact quantum fees. No preparation-cleanup certificate is supplied. -/
theorem sharedReflection_direction_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteWordLegal (sharedWidth s r q) (sharedReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedReflectionWord s r q v)) =
      2*sharedPreparationBill s r q v+4*sharedPreparedCount r q+2*mcxCost (sharedPreparedCount r q)+4 ∧
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v)) ∧
    sharedDirectionReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    ‖workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) := by
  have hr := sharedReflection_resources s r q v
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,sharedReflection_preservesFresh s r q v,
    sharedDirectionReflection_unitary s r q v hs hv,sharedReflection_direction_error s r q hq v hs hv⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
