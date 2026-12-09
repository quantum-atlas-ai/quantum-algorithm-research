import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingProjectionBoundary
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingTraceAlgebra
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOnsiteTrace
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! The extensive onsite pairing of the actual normalized fifth coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem actual_third_lie_trace (n : ℕ) :
    trace (fieldMatrix n*⁅⁅fieldMatrix n,⁅fieldMatrix n,bondMatrix n⁆⁆,
      ⁅fieldMatrix n,bondMatrix n⁆⁆) = (1024 : ℝ)*(n-1 : ℕ) := by
  rw [trace_third_lie_word _ _ (fieldMatrix_square n)]
  have h0 : trace (fieldMatrix n*bondMatrix n*fieldMatrix n*bondMatrix n)=0 := by
    simpa only [pow_two,mul_assoc] using field_bond_power_trace n 2 (by norm_num)
  rw [h0,bondMatrix_square_trace]
  ring

theorem actual_fifth_lie_trace (n : ℕ) :
    trace (fieldMatrix n*⁅⁅fieldMatrix n,bondMatrix n⁆,
      ⁅⁅fieldMatrix n,bondMatrix n⁆,bondMatrix n⁆⁆) = 0 := by
  rw [trace_fifth_lie_word _ _ (fieldMatrix_square n) (bondMatrix_cube n),
    field_bond_power_trace n 3 (by norm_num)]
  have h0 : trace (fieldMatrix n*bondMatrix n)=0 := by
    simpa only [pow_one] using field_bond_power_trace n 1 (by norm_num)
  rw [h0]
  ring

theorem actual_sixth_lie_trace (m : ℕ) :
    trace (fieldMatrix (m+2)*⁅⁅⁅⁅fieldMatrix (m+2),bondMatrix (m+2)⁆,
      bondMatrix (m+2)⁆,bondMatrix (m+2)⁆,bondMatrix (m+2)⁆) =
      -1024*(m+2 : ℝ)+1792 := by
  have h0 : trace (fieldMatrix (m+2)*bondMatrix (m+2)*
      fieldMatrix (m+2)*bondMatrix (m+2))=0 := by
    simpa only [pow_two,mul_assoc] using field_bond_power_trace (m+2) 2 (by norm_num)
  have hP : trace (fieldMatrix (m+2)*(bondMatrix (m+2))^2*
      fieldMatrix (m+2)*(bondMatrix (m+2))^2) = (-128 : ℝ)*m := by
    rw [bondMatrix_square_projection]
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,trace_smul,smul_eq_mul]
    rw [field_projection_trace]
    ring
  rw [trace_sixth_lie_word _ _ (fieldMatrix_square _) (bondMatrix_cube _),
    h0,bondMatrix_square_trace,hP]
  rw [show m+2-1=m+1 by omega]
  push_cast
  ring

def isingBoundaryCoefficient (a : ℝ) : ℝ := 1/375 - (26/1125)*a + (83/375)*a^2
def isingBulkCoefficient (a : ℝ) : ℝ := -4/375 + (104/1125)*a + (56/125)*a^2

theorem actual_fifth_lie_pairing (m : ℕ) (a : ℝ) :
    trace (fieldMatrix (m+2)*fourthFifthLie (fieldMatrix (m+2)) (bondMatrix (m+2)) a) =
      -8*(2*isingBoundaryCoefficient a + m*isingBulkCoefficient a) := by
  simp only [fourthFifthLie,fifthLieCombination,mul_add,mul_smul_comm,
    trace_add,trace_smul,smul_eq_mul,trace_mul_self_lie,
    actual_third_lie_trace,actual_fifth_lie_trace,actual_sixth_lie_trace,
    mul_zero,zero_add,add_zero]
  rw [show m+2-1=m+1 by omega]
  unfold isingBoundaryCoefficient isingBulkCoefficient
  push_cast
  ring

theorem isingFifthCoefficient_pairing (n : ℕ) (hn : 2 ≤ n) :
    (∑ j : Fin n, isingFifthCoefficient n (j,false) (j,true)) =
      -2*(2*isingBoundaryCoefficient (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) +
        ((n : ℝ)-2)*isingBulkCoefficient (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  have ht := isingFifthCoefficient_onsite_trace (m+2)
  have hv := actual_fifth_lie_pairing m (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)
  rw [←isingFifthCoefficient_eq_lie] at hv
  push_cast
  linear_combination (1/4 : ℝ)*(hv-ht)

#print axioms actual_third_lie_trace
#print axioms actual_fifth_lie_trace
#print axioms actual_sixth_lie_trace
#print axioms actual_fifth_lie_pairing
#print axioms isingFifthCoefficient_pairing
end TrotterConnectedIsingResearch
