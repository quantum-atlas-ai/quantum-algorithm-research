import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProgrammedReflectionObstruction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Stronger capacity obstruction: harmless failures also force the *input*
programs to be linearly independent. Enlarging success garbage does not compensate
for a smaller program register. Nonzero targets are necessary in this raw-vector
model, which deliberately does not assume normalized programs. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder
variable {I P S F : Type*} [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [Fintype F] [DecidableEq F]

/-- Every finite relation among complete input programs is trivial. -/
theorem harmless_program_programs_linearIndependent {J : Type*} [Fintype J]
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (A : J → Matrix I I ℂ) (q : J → Qatlib.Foundations.PureStateMath.QState P)
    (v : J → Qatlib.Foundations.PureStateMath.QState S) (w : J → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ j, HarmlessProgramRealizes V (A j) (q j) (v j) (w j))
    (hpositive : ∀ j, 0 < branchMass (v j))
    (hnonzero : ∀ j, A j ≠ 0)
    (hnonscalar : ∀ i j, i ≠ j →
      ¬ ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix I I ℂ)) :
    LinearIndependent ℂ q := by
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
  have heuc := linearIndependent_of_ne_zero_of_inner_eq_zero hz ho
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (f := (WithLp.linearEquiv 2 ℂ (S → ℂ)).symm.toLinearMap)
    exact heuc
  rw [linearIndependent_iff']
  intro st c hc j hj
  obtain ⟨r, k, hentry⟩ : ∃ r k, A j r k ≠ 0 := by
    by_contra h
    push_neg at h
    apply hnonzero j
    ext r k
    exact h r k
  let M : Matrix S P ℂ := fun s p => V (r, Sum.inl s) (k,p)
  have hs (i : J) : M *ᵥ q i = (A i r k) • v i := by
    have hh := hspec i (Qatlib.Foundations.PureStateMath.Ket k)
    funext s
    have hp := congrFun hh (r,Sum.inl s)
    simpa [M, TensorState, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, harmlessProgramOutput, ApplyGate, ite_mul, mul_ite] using hp
  have hm := congrArg M.mulVecLin hc
  simp only [map_sum, map_smul, map_zero, Matrix.mulVecLin_apply, hs, smul_smul] at hm
  have hcoeff := (linearIndependent_iff'.mp hv) st (fun i => c i * A i r k) hm j hj
  exact (mul_eq_zero.mp hcoeff).resolve_right hentry

/-- Input program storage alone bounds the number of pairwise distinct targets. -/
theorem harmless_program_program_card_le {J : Type*} [Fintype J]
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (A : J → Matrix I I ℂ) (q : J → Qatlib.Foundations.PureStateMath.QState P)
    (v : J → Qatlib.Foundations.PureStateMath.QState S) (w : J → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ j, HarmlessProgramRealizes V (A j) (q j) (v j) (w j))
    (hpositive : ∀ j, 0 < branchMass (v j))
    (hnonzero : ∀ j, A j ≠ 0)
    (hnonscalar : ∀ i j, i ≠ j →
      ¬ ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix I I ℂ)) :
    Fintype.card J ≤ Fintype.card P := by
  have h := harmless_program_programs_linearIndependent V hV A q v w
    hspec hpositive hnonzero hnonscalar
  simpa only [Qatlib.Foundations.PureStateMath.QState, Module.finrank_fintype_fun_eq_card] using h.fintype_card_le_finrank

/-- The actual known-amplitude reflection family consumes the program bound. -/
theorem program_reflection_program_card_le {n : ℕ}
    (V : Matrix (Fin 2 × (S ⊕ F)) (Fin 2 × P) ℂ) (hV : Vᴴ * V = 1)
    (q : Fin n → Qatlib.Foundations.PureStateMath.QState P) (v : Fin n → Qatlib.Foundations.PureStateMath.QState S) (w : Fin n → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ t, HarmlessProgramRealizes V (programReflection t.val) (q t) (v t) (w t))
    (hpositive : ∀ t, 0 < branchMass (v t)) :
    n ≤ Fintype.card P := by
  have hn (t : Fin n) : programReflection t.val ≠ 0 := by
    intro hzero
    have hu := programReflection_unitary t.val
    rw [Matrix.mem_unitaryGroup_iff', hzero, star_zero, zero_mul] at hu
    have hh := congrFun (congrFun hu 0) 0
    norm_num at hh
  have h := harmless_program_program_card_le V hV (fun t : Fin n => programReflection t.val)
    q v w hspec hpositive hn (by
      intro i j hij
      exact programReflections_nonscalar i.val j.val (fun h => hij (Fin.ext h)))
  simpa only [Fintype.card_fin] using h
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
