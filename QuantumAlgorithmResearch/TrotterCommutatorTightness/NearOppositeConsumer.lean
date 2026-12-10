import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeDefect
import QuantumAlgorithmResearch.TrotterCommutatorTightness.OrderedBlockBudget
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Foundations.OperatorErrors.OperatorError
/-! Original interleaved execution, budget and visits for the new family. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterIntegralResearch
open Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem near_antiHermitian (ε : ℝ) : (nearA ε)ᴴ = -nearA ε ∧ (nearB ε)ᴴ = -nearB ε := by
  have hX : star axisX = -axisX :=
    TrotterOrderedBlockResearch.pauli_antiHermitian _ (by simp [axisX])
  have hY : star axisY = -axisY :=
    TrotterOrderedBlockResearch.pauli_antiHermitian _ (by simp [axisY])
  constructor
  · change star (nearA ε) = -nearA ε
    rw [nearA_eq]
    simp only [star_smul,star_trivial,star_add,hX,hY,smul_neg]
    module
  · change star (nearB ε) = -nearB ε
    rw [nearB_eq]
    simp only [star_smul,star_trivial,star_add,star_neg,hX,hY,smul_neg]
    module

theorem near_norm_sq (ε : ℝ) :
    ‖nearA ε‖^2=(1+ε^2)/4 ∧ ‖nearB ε‖^2=(1+ε^2)/4 := by
  have hA : nearA ε = (ε/2) • TrotterPauliResearch.iX +
      (1/2 : ℝ) • TrotterPauliResearch.iZ := by
    rw [nearA_eq]
    change (1/2 : ℝ) • (TrotterPauliResearch.iZ + ε • TrotterPauliResearch.iX) = _
    module
  have hB : nearB ε = (ε/2) • TrotterPauliResearch.iX +
      (-1/2 : ℝ) • TrotterPauliResearch.iZ := by
    rw [nearB_eq]
    change (1/2 : ℝ) • (-TrotterPauliResearch.iZ + ε • TrotterPauliResearch.iX) = _
    module
  rw [hA,hB,TrotterPauliResearch.pauli_linear_norm_sq,
    TrotterPauliResearch.pauli_linear_norm_sq]
  constructor <;> ring

theorem near_commutator (ε : ℝ) :
    nearA ε*nearB ε-nearB ε*nearA ε=ε • (axisX*axisY) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [nearA,nearB,tangentEval,tangentA,tangentB,axisX,axisY,
      TrotterPauliResearch.iX,TrotterPauliResearch.iZ,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem near_noncommuting (ε : ℝ) (hε : ε ≠ 0) :
    nearA ε*nearB ε ≠ nearB ε*nearA ε := by
  intro h
  have hc := near_commutator ε
  rw [h,sub_self] at hc
  have he := congrArg (fun M : LocalMatrix => (M 0 1).re) hc
  norm_num [axisX,axisY,TrotterPauliResearch.iX,TrotterPauliResearch.iZ,
    Matrix.mul_apply,Fin.sum_univ_two] at he
  exact hε (by linarith)

def nearInput (N : ℕ) (ε : ℝ) := interleaved N (nearA ε) (nearB ε)

def nearBudget (N k : ℕ) (ε : ℝ) : ℝ :=
  orderedPrefixBudget (recursiveSuzukiGenerators (nearInput N ε) k) (2*(k+1))

theorem nearBudget_tensor (N k : ℕ) (ε : ℝ) :
    nearBudget N k ε = (N : ℝ) *
      orderedPrefixBudget (recursiveSuzukiGenerators [nearA ε,nearB ε] k) (2*(k+1)) :=
  TrotterOrderedBlockResearch.orderedPrefixBudget_interleaved N k (2*(k+1)) _ _

theorem near_actual_tensor (N k r : ℕ) (ε t : ℝ) :
    (recursiveSuzukiWord (nearInput N ε) k t r).prod =
      productMatrix (fun _ : Fin N => (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod) :=
  interleaved_word N _ _ k t r

theorem near_ideal_tensor (N : ℕ) (ε t : ℝ) :
    NormedSpace.exp (t • (nearInput N ε).sum) =
      productMatrix (fun _ : Fin N => NormedSpace.exp (t • (ε • axisY))) := by
  rw [nearInput,interleaved_ideal,near_sum]

private theorem ordered_execution_dictionary {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k r : ℕ) (t : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hr : 0 < r) :
    let w := recursiveSuzukiWord hs k t r
    w.prod ∈ Matrix.unitaryGroup I ℂ ∧ w.length = r*(2*hs.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤
        orderedPrefixBudget (recursiveSuzukiGenerators hs k) (2*(k+1)) *
          |t|^(2*(k+1)+1) / (((2*(k+1)+1 : ℕ) : ℝ)*(r : ℝ)^(2*(k+1))) := by
  have h := recursive_suzuki_ordered_simulation_and_cost hs k r t hhs hr
  -- Normalize while the matrix index and list are abstract. This prevents
  -- equality checking from unfolding the concrete tensor representation.
  have hd : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [hd] at h
  exact h

/-- Same returned word, unitary guarantee, original ordered budget and literal
uncompressed visits. The upper bound allows every real epsilon and time. -/
theorem near_actual_ordered_upper_cost (N k r : ℕ) (ε t : ℝ) (hr : 0 < r) :
    let w := recursiveSuzukiWord (nearInput N ε) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(4*N*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (nearInput N ε).sum)‖ ≤
        nearBudget N k ε * |t|^(2*k+3) /
          ((2*k+3 : ℝ) * (r : ℝ)^(2*(k+1))) := by
  have hs := TrotterOrderedBlockResearch.interleaved_antiHermitian N _ _
    (near_antiHermitian ε).1 (near_antiHermitian ε).2
  obtain ⟨hu,_,he⟩ := ordered_execution_dictionary (nearInput N ε) k r t hs hr
  refine ⟨hu,interleaved_word_length N _ _ k t r,?_⟩
  have hn : 2*(k+1)+1=2*k+3 := by omega
  simpa only [nearBudget,hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using he

#print axioms near_antiHermitian
#print axioms near_norm_sq
#print axioms near_commutator
#print axioms near_noncommuting
#print axioms nearBudget_tensor
#print axioms near_actual_tensor
#print axioms near_ideal_tensor
#print axioms near_actual_ordered_upper_cost
end TrotterNearOppositeResearch
