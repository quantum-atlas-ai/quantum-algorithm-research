import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingPathGeometry
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthLie
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! The real trace pairing equals the actual onsite coefficient sum. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem isSkew_lie {n : ℕ} {K L : SingleParticle n} (hK : IsSkew K) (hL : IsSkew L) :
    IsSkew ⁅K,L⁆ := by
  have hKT : Kᵀ = -K := by ext p q; exact hK q p
  have hLT : Lᵀ = -L := by ext p q; exact hL q p
  have hT : (⁅K,L⁆)ᵀ = -⁅K,L⁆ := by
    simp only [Ring.lie_def,transpose_sub,transpose_mul,hKT,hLT,neg_mul_neg]
    abel
  intro p q
  exact congrArg (fun M : SingleParticle n => M q p) hT

theorem fourthFifthLie_skew {n : ℕ} {A B : SingleParticle n}
    (hA : IsSkew A) (hB : IsSkew B) (a : ℝ) : IsSkew (fourthFifthLie A B a) := by
  unfold fourthFifthLie fifthLieCombination
  repeat' first
    | apply isSkew_lie
    | apply isSkew_smul
    | apply isSkew_add
    | exact hA
    | exact hB

theorem trace_field_onsite {n : ℕ} (M : SingleParticle n) (hM : IsSkew M) :
    trace (fieldMatrix n*M) = 4*∑ j : Fin n, M (j,false) (j,true) := by
  have hd (j : Fin n) :
      2*M (j,false) (j,true) + -2*M (j,true) (j,false) =
        4*M (j,false) (j,true) := by
    rw [hM (j,true) (j,false)]
    ring
  simp only [trace,Matrix.diag,Fintype.sum_prod_type,Fintype.sum_bool,
    fieldMatrix_mul_false,fieldMatrix_mul_true,hd,Finset.mul_sum]

def isingFifthCoefficient (n : ℕ) : SingleParticle n :=
  PowerSeries.coeff 5 (coefficientWord
    (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)) -
    (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5

theorem isingFifthCoefficient_eq_lie (n : ℕ) :
    isingFifthCoefficient n = fourthFifthLie (fieldMatrix n) (bondMatrix n)
      (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) := actual_fourth_fifth_lie n

theorem isingFifthCoefficient_skew (n : ℕ) : IsSkew (isingFifthCoefficient n) := by
  rw [isingFifthCoefficient_eq_lie]
  exact fourthFifthLie_skew (fieldMatrix_skew n) (bondMatrix_skew n) _

theorem isingFifthCoefficient_onsite_trace (n : ℕ) :
    trace (fieldMatrix n*isingFifthCoefficient n) =
      4*∑ j : Fin n, isingFifthCoefficient n (j,false) (j,true) :=
  trace_field_onsite _ (isingFifthCoefficient_skew n)

#print axioms isSkew_lie
#print axioms fourthFifthLie_skew
#print axioms trace_field_onsite
#print axioms isingFifthCoefficient_eq_lie
#print axioms isingFifthCoefficient_skew
#print axioms isingFifthCoefficient_onsite_trace
end TrotterConnectedIsingResearch
