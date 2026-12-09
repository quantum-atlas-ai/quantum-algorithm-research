import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotient
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipeline
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual forming circuits for the retained Ritz correction entries

Only initial coefficient words are encoded. The certified graph computes the
bilinear numerator, squared denominator, scaling and floor quotient itself.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped BigOperators
set_option autoImplicit false
theorem q1_forming_coefficients_bits (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    ∀ i k s, (q1FormingCoefficients K L W i k s).natAbs.size ≤ max L_K L_W := by
  intro i k s
  unfold q1FormingCoefficients
  split_ifs
  · exact (hL _ _).trans (Nat.le_max_left _ _)
  · exact (hW _ _).trans (Nat.le_max_right _ _)
  · exact (hL _ _).trans (Nat.le_max_left _ _)
  · exact hK.trans (Nat.le_max_left _ _)

private theorem formed_input_decode (w : ℕ) (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (i k : Fin 2 × Fin 2) (hb : ∀ s, (q1FormingCoefficients K L W i k s).natAbs.size ≤ w) (s : Fin 16) :
    booleanWordBilinearInputValue w (q1FormedQuotientInput w K L W i k) s = q1FormingCoefficients K L W i k s := by
  rw [q1FormedQuotientInput,boolean_word_bilinear_input_decode]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  exact boolean_signed_word_encode_exact _ _ (hb s)

private theorem formed_u (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) (m : Fin 3) :
    q1FormingCoefficients K L W i k ⟨m.val,by have := m.isLt; omega⟩ = L i m := by
  simp only [q1FormingCoefficients,dif_pos m.isLt]
private theorem formed_v (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) (m : Fin 3) :
    q1FormingCoefficients K L W i k ⟨12+m.val,by have := m.isLt; omega⟩ = L k m := by
  have h0 : ¬12+m.val < 3 := by omega
  have h1 : ¬12+m.val < 12 := by omega
  have h2 : 12+m.val < 15 := by have := m.isLt; omega
  simp only [q1FormingCoefficients,dif_neg h0,dif_neg h1,dif_pos h2,Nat.add_sub_cancel_left]
private theorem formed_W (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) (m n : Fin 3) :
    q1FormingCoefficients K L W i k (booleanWordBilinearMatrixSlot m n) = W m n := by
  have h0 : ¬3+3*m.val+n.val < 3 := by omega
  have h1 : 3+3*m.val+n.val < 12 := by have := m.isLt; have := n.isLt; omega
  simp only [q1FormingCoefficients,booleanWordBilinearMatrixSlot,Fin.val_mk,dif_neg h0,dif_pos h1]
  apply congrArg₂ W
  · apply Fin.ext
    change (3+3*m.val+n.val-3)/3 = m.val
    have := n.isLt
    omega
  · apply Fin.ext
    change (3+3*m.val+n.val-3)%3 = n.val
    have := n.isLt
    omega
private theorem formed_K (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) :
    q1FormingCoefficients K L W i k 15 = K := by
  norm_num [q1FormingCoefficients]

theorem q1_correction_formed_quotient_kernel (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    ∀ i k, q1FormedQuotientKernel (max L_K L_W) K L W d b i k =
      (q1IntegerRitzCorrectionScan K L W d b).entries i k := by
  intro i k
  have hb := q1_forming_coefficients_bits K L W L_K L_W hK hL hW i k
  rw [q1FormedQuotientKernel,boolean_word_bilinear_quotient_value]
  simp only [booleanWordBilinearForm,formed_input_decode _ K L W i k hb,formed_u,formed_v,formed_W,formed_K]
  have hv := q1_integer_ritz_correction_value K L W d b
  rw [hv.2 i k]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,hv.1]
  rw [Int.natCast_natAbs,abs_of_nonneg (mul_nonneg (by positivity) (mul_self_nonneg K))]

theorem q1_angle_retained_formed_quotient_kernel (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j,l) ≠ (0,0)) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordBilinearQuotientProgram w b d
    let gs := booleanDAGSteps p.graph p.output
    q1AngleFormedQuotientKernel N j l B d b i k =
      (q1AngleRetainedRitzCorrectionScan N j l B d b).entries i k ∧
      reflectionLegal gs ∧
      gs.length ≤ 600*V^2+511*V+7260*w^2+27000*w+19263 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      16*(w+1)+p.nodes+(V+3) ≤ 20*V^2+18*V+242*w^2+916*w+661
 := by
  let q := 2*N.size+B+7
  let L := q1AngleRitzLiftScan N j l B
  let P := q1AnglePipelineInverseScan N j l B d
  have hlift := q1_angle_ritz_lift_and_correction N j l hne B d
  have hinv := q1_angle_pipeline_inverse_scan N j l hne B d
  have hK : L.denominator.natAbs.size ≤ 2*q+3 := hlift.2.2.1
  have hL : ∀ i m, (L.entries i m).natAbs.size ≤ 2*q+3 := hlift.2.2.2.1
  have hW : ∀ m n, (P.entries m n).natAbs.size ≤ d+1 := hinv.2.2.2.2.1
  have hc := q1_correction_formed_quotient_kernel L.denominator L.entries P.entries d b
    (2*q+3) (d+1) hK hL hW i k
  have hr := boolean_word_bilinear_quotient_resources (q1AngleFormingWidth N B d) b d
  refine ⟨?_,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2⟩
  rw [q1_angle_retained_correction_eq]
  exact hc

end QuantumAlgorithmResearch.RitzQuantumAccess
