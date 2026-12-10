module

public import QuantumAlgorithmResearch.MultivarNorm.ResponsePortData
public import QuantumAlgorithmResearch.MultivarNorm.TailGrades
public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponse

@[expose] public section

open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # The response itself supplies reachable-support hypotheses

The coefficient span is the range of the known numerical projector. Its
idempotence and the full word recurrence imply all supported-input and
one-sided transition identities used by the actual feedback consumer.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]

/-- G27: reachability follows from the coefficient span, not from an oracle promise. -/
theorem response_supported (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (hP : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (responseGradeProjector H D))
    (hrange : (responseGradeProjector H D).toEuclideanLin.range = responseTail H 0) :
    let P := responseGradeProjector H D
    (∀ w, P.toEuclideanLin (H w) = H w) ∧
    (∀ j, P * T j * P = T j * P) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ),
      let PS := Matrix.kronecker P (1 : Matrix S S ℂ)
      PS * PS = PS ∧ PS * ncInjection (S := S) H = ncInjection H ∧
      PS * ncTransition T A * PS = ncTransition T A * PS) := by
  let P := responseGradeProjector H D
  have hPP : P * P = P := hP.1
  have hfixed (v : EuclideanSpace ℂ X) (hv : v ∈ responseTail H 0) :
      P.toEuclideanLin v = v := by
    rw [← hrange] at hv
    obtain ⟨u, hu⟩ := hv
    rw [← hu]
    apply WithLp.ofLp_injective
    change P *ᵥ (P *ᵥ u.ofLp) = P *ᵥ u.ofLp
    rw [Matrix.mulVec_mulVec, hPP]
  have hcoeff (w : List J) : P.toEuclideanLin (H w) = H w := by
    apply hfixed
    exact Submodule.subset_span ⟨w, Nat.zero_le _, rfl⟩
  have hletter (j : J) : P * T j * P = T j * P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    let v₂ : EuclideanSpace ℂ X := WithLp.toLp 2 v
    have hPv : P.toEuclideanLin v₂ ∈ responseTail H 0 := by
      rw [← hrange]
      exact ⟨v₂, rfl⟩
    have hTPv : (T j).toEuclideanLin (P.toEuclideanLin v₂) ∈ responseTail H 0 :=
      response_tail_antitone H (Nat.zero_le 1)
        (response_tail_shift (fun j => (T j).toEuclideanLin) H hrec j 0
          (Submodule.mem_map_of_mem hPv))
    have hf := congrArg WithLp.ofLp (hfixed _ hTPv)
    change P *ᵥ ((T j) *ᵥ (P *ᵥ v)) = (T j) *ᵥ (P *ᵥ v) at hf
    simpa only [← Matrix.mulVec_mulVec] using hf
  refine ⟨hcoeff, hletter, ?_⟩
  intro S _ _ A
  let PS := Matrix.kronecker P (1 : Matrix S S ℂ)
  have hPS : PS * PS = PS := by
    simp only [PS, Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPP]
  have hB : PS * ncInjection (S := S) H = ncInjection H := by
    change Matrix.kronecker P (1 : Matrix S S ℂ) *
      ncResponseTensor (H []) (1 : Matrix S S ℂ) = ncResponseTensor (H []) 1
    rw [nc_transition_response_tensor, hcoeff, Matrix.one_mul]
  have hT : PS * ncTransition T A * PS = ncTransition T A * PS := by
    simp only [ncTransition, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    simp only [PS, Matrix.kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hletter]
  exact ⟨hPS, hB, hT⟩

end QuantumAlgorithmResearch.MultivarNorm
