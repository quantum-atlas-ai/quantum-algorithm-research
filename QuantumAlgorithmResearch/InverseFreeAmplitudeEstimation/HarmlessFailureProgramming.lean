import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
import Mathlib.LinearAlgebra.Dimension.Finite
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! A fixed processor acting only after program preparation. Success applies a
specified target to arbitrary live data; every repaired failure returns that
same data. All target-dependent labels and garbage stay in the two flag sectors.
This is a restricted no-go model, not a general forward-oracle lower bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder
variable {I P S F : Type*} [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [Fintype F] [DecidableEq F]

/-- Complete coherent success/failure output, after fixed known failure repairs. -/
noncomputable def harmlessProgramOutput (A : Matrix I I ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState S) (w : Qatlib.Foundations.PureStateMath.QState F) (x : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.QState (I × (S ⊕ F)) :=
  fun r => match r.2 with
    | .inl s => (ApplyGate A x) r.1 * v s
    | .inr f => x r.1 * w f

/-- Exact action on every live input; the three program/garbage vectors do not
read that input. A processor is one fixed matrix for the whole target family. -/
def HarmlessProgramRealizes (V : Matrix (I × (S ⊕ F)) (I × P) ℂ)
    (A : Matrix I I ℂ) (q : Qatlib.Foundations.PureStateMath.QState P) (v : Qatlib.Foundations.PureStateMath.QState S) (w : Qatlib.Foundations.PureStateMath.QState F) : Prop :=
  ∀ x : Qatlib.Foundations.PureStateMath.QState I, V *ᵥ TensorState x q = harmlessProgramOutput A v w x

private theorem tensor_inner {K : Type*} [Fintype K] [DecidableEq K]
    (x y : Qatlib.Foundations.PureStateMath.QState I) (q r : Qatlib.Foundations.PureStateMath.QState K) :
    Qatlib.Foundations.PureStateMath.Inner (TensorState x q) (TensorState y r) = Qatlib.Foundations.PureStateMath.Inner x y * Qatlib.Foundations.PureStateMath.Inner q r := by
  simp only [inner_apply, TensorState, Fintype.sum_prod_type, map_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem output_inner (A B : Matrix I I ℂ)
    (v₁ v₂ : Qatlib.Foundations.PureStateMath.QState S) (w₁ w₂ : Qatlib.Foundations.PureStateMath.QState F) (x y : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner (harmlessProgramOutput A v₁ w₁ x) (harmlessProgramOutput B v₂ w₂ y) =
      Qatlib.Foundations.PureStateMath.Inner (ApplyGate A x) (ApplyGate B y) * Qatlib.Foundations.PureStateMath.Inner v₁ v₂ +
        Qatlib.Foundations.PureStateMath.Inner x y * Qatlib.Foundations.PureStateMath.Inner w₁ w₂ := by
  simp only [inner_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    harmlessProgramOutput, map_mul, Finset.sum_add_distrib]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1 <;>
    apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem rectangular_inner
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (x y : Qatlib.Foundations.PureStateMath.QState (I × P)) : Qatlib.Foundations.PureStateMath.Inner (V *ᵥ x) (V *ᵥ y) = Qatlib.Foundations.PureStateMath.Inner x y := by
  simp only [Qatlib.Foundations.PureStateMath.Inner]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hV, Matrix.vecMul_one]

/-- The Gram identity follows from the actual one fixed isometric processor. -/
theorem harmless_program_gram (V : Matrix (I × (S ⊕ F)) (I × P) ℂ)
    (hV : Vᴴ * V = 1) (A B : Matrix I I ℂ)
    (q₁ q₂ : Qatlib.Foundations.PureStateMath.QState P) (v₁ v₂ : Qatlib.Foundations.PureStateMath.QState S) (w₁ w₂ : Qatlib.Foundations.PureStateMath.QState F)
    (hleft : HarmlessProgramRealizes V A q₁ v₁ w₁)
    (hright : HarmlessProgramRealizes V B q₂ v₂ w₂) :
    Qatlib.Foundations.PureStateMath.Inner q₁ q₂ • (1 : Matrix I I ℂ) =
      Qatlib.Foundations.PureStateMath.Inner v₁ v₂ • (Aᴴ * B) + Qatlib.Foundations.PureStateMath.Inner w₁ w₂ • (1 : Matrix I I ℂ) := by
  ext r c
  have h := rectangular_inner V hV (TensorState (Qatlib.Foundations.PureStateMath.Ket r) q₁) (TensorState (Qatlib.Foundations.PureStateMath.Ket c) q₂)
  rw [hleft, hright, output_inner, tensor_inner, inner_ket_ket] at h
  have hc : Qatlib.Foundations.PureStateMath.Inner (ApplyGate A (Qatlib.Foundations.PureStateMath.Ket r)) (ApplyGate B (Qatlib.Foundations.PureStateMath.Ket c)) = (Aᴴ * B) r c := by
    simp [inner_apply, ApplyGate, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
    hc, mul_comm] using h.symm

/-- Distinct targets modulo scalar phase require orthogonal success garbage. -/
theorem harmless_program_success_orthogonal (V : Matrix (I × (S ⊕ F)) (I × P) ℂ)
    (hV : Vᴴ * V = 1) (A B : Matrix I I ℂ)
    (q₁ q₂ : Qatlib.Foundations.PureStateMath.QState P) (v₁ v₂ : Qatlib.Foundations.PureStateMath.QState S) (w₁ w₂ : Qatlib.Foundations.PureStateMath.QState F)
    (hleft : HarmlessProgramRealizes V A q₁ v₁ w₁)
    (hright : HarmlessProgramRealizes V B q₂ v₂ w₂)
    (hnonscalar : ¬ ∃ c : ℂ, Aᴴ * B = c • (1 : Matrix I I ℂ)) :
    Qatlib.Foundations.PureStateMath.Inner v₁ v₂ = 0 := by
  have h := harmless_program_gram V hV A B q₁ q₂ v₁ v₂ w₁ w₂ hleft hright
  by_contra hn
  apply hnonscalar
  refine ⟨(Qatlib.Foundations.PureStateMath.Inner q₁ q₂ - Qatlib.Foundations.PureStateMath.Inner w₁ w₂) / Qatlib.Foundations.PureStateMath.Inner v₁ v₂, ?_⟩
  ext r c
  have he := congrFun (congrFun h r) c
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at he ⊢
  field_simp [hn]
  linear_combination -he

/-- A finite success environment bounds the number of pairwise distinct exact
unitary targets, even with arbitrarily small positive success probabilities. -/
theorem harmless_program_target_card_le {J : Type*} [Fintype J]
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (A : J → Matrix I I ℂ) (q : J → Qatlib.Foundations.PureStateMath.QState P)
    (v : J → Qatlib.Foundations.PureStateMath.QState S) (w : J → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ j, HarmlessProgramRealizes V (A j) (q j) (v j) (w j))
    (hpositive : ∀ j, 0 < branchMass (v j))
    (hnonscalar : ∀ i j, i ≠ j →
      ¬ ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix I I ℂ)) :
    Fintype.card J ≤ Fintype.card S := by
  let z : J → EuclideanSpace ℂ S := fun j => toEuclidean_fromVec (v j)
  have hz : ∀ j, z j ≠ 0 := by
    intro j hj
    have hv : v j = 0 := by
      funext s
      have hh := congrArg (fun x : EuclideanSpace ℂ S => x s) hj
      simpa [z] using hh
    have hp := hpositive j
    simp [hv, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb] at hp
  have ho : Pairwise (fun i j => inner ℂ (z i) (z j) = 0) := by
    intro i j hij
    rw [inner_euclidean_fromVec]
    exact harmless_program_success_orthogonal V hV (A i) (A j)
      (q i) (q j) (v i) (v j) (w i) (w j) (hspec i) (hspec j) (hnonscalar i j hij)
  have hi := linearIndependent_of_ne_zero_of_inner_eq_zero hz ho
  simpa only [finrank_euclideanSpace] using hi.fintype_card_le_finrank
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
