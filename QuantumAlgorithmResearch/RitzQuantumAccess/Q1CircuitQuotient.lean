import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CircuitQuotientData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipeline
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivision
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Uniform quotient words for the actual retained Ritz entries

The word bounds certify the supplied numerator and denominator labels. The
kernel is the same actual signed graph at one width for all entries and labels;
forming those inputs and their coherent preparation have separate obligations.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

private theorem quotient_pow_bits (b : ℕ) : ((2 : ℤ)^b).natAbs.size ≤ b+1 := by
  simp [Int.natAbs_pow,Nat.size_pow]

private theorem quotient_dot_bits (u v : Fin 3 → ℤ) (A B : ℕ)
    (hu : ∀ j, (u j).natAbs.size ≤ A) (hv : ∀ j, (v j).natAbs.size ≤ B) :
    (∑ j, u j*v j).natAbs.size ≤ A+B+2 := by
  have h0 := gaussian_integer_mul_bits (u 0) (v 0) A B (hu 0) (hv 0)
  have h1 := gaussian_integer_mul_bits (u 1) (v 1) A B (hu 1) (hv 1)
  have h2 := gaussian_integer_mul_bits (u 2) (v 2) A B (hu 2) (hv 2)
  have h01 : (u 0*v 0+u 1*v 1).natAbs.size ≤ A+B+1 := by
    simpa using gaussian_integer_add_bits (u 0*v 0) (u 1*v 1) (A+B) (A+B) h0 h1
  have h := gaussian_integer_add_bits (u 0*v 0+u 1*v 1) (u 2*v 2) (A+B+1) (A+B) h01 h2
  have hs : (∑ j, u j*v j).natAbs.size ≤ max (A+B+1) (A+B)+1 := by
    simpa only [Fin.sum_univ_three,add_assoc] using h
  exact hs.trans (by omega)

theorem q1_correction_division_operand_bits (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    (q1CorrectionDivisionDivisor K d).size ≤ d+2*L_K+2 ∧
      ∀ i k, (q1CorrectionDivisionNumerator L W b i k).natAbs.size ≤ b+2*L_K+L_W+5 := by
  have hK2 : (K*K).natAbs.size ≤ 2*L_K :=
    (gaussian_integer_mul_bits K K L_K L_K hK hK).trans (by omega)
  have hU (i : Fin 2 × Fin 2) (m : Fin 3) : ((L*W) i m).natAbs.size ≤ L_K+L_W+2 := by
    rw [Matrix.mul_apply]
    exact quotient_dot_bits (fun j => L i j) (fun j => W j m) L_K L_W (hL i) (fun j => hW j m)
  have hM (i k : Fin 2 × Fin 2) : ((L*W*L.transpose) i k).natAbs.size ≤ 2*L_K+L_W+4 := by
    rw [Matrix.mul_apply]
    have h := quotient_dot_bits (fun m => (L*W) i m) (fun m => L.transpose m k)
      (L_K+L_W+2) L_K (hU i) (hL k)
    exact h.trans (by omega)
  constructor
  · exact (gaussian_integer_mul_bits ((2 : ℤ)^d) (K*K) (d+1) (2*L_K)
      (quotient_pow_bits d) hK2).trans (by omega)
  · intro i k
    exact (gaussian_integer_mul_bits ((2 : ℤ)^b) ((L*W*L.transpose) i k)
      (b+1) (2*L_K+L_W+4) (quotient_pow_bits b) (hM i k)).trans (by omega)

section
attribute [local irreducible] q1IntegerRitzCorrectionScan q1AngleRitzLiftScan
  q1AnglePipelineInverseScan q1IntegerZeroGreenScan

theorem q1_correction_quotient_kernel (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    ∀ i k, q1CorrectionQuotientKernel (b+d+2*L_K+L_W+8) K L W d b i k =
      (q1IntegerRitzCorrectionScan K L W d b).entries i k := by
  obtain ⟨hd,hn⟩ := q1_correction_division_operand_bits K L W d b L_K L_W hK hL hW
  have hv := q1_integer_ritz_correction_value K L W d b
  intro i k
  rw [q1CorrectionQuotientKernel,boolean_encoded_signed_div_value _ _ _
    ((hn i k).trans (by omega)) (hd.trans (by omega))]
  simpa only [q1CorrectionDivisionNumerator,q1CorrectionDivisionDivisor,hv.1] using (hv.2 i k).symm

private theorem quotient_zero_formula (b : ℕ) (i k : Fin 2 × Fin 2) :
    (if i=k ∧ i≠(0,0) then (2 : ℤ)^b else 0) /
      ((if i=(1,1) then 24 else 12 : ℕ) : ℤ) =
      (q1IntegerZeroGreenScan b).entries i k := by
  simp only [q1IntegerZeroGreenScan,gaussianScanNatCast,gaussian_scan_pow2_value,
    gaussian_scan_int_div_value,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hik : i = k
  · subst k
    by_cases hi0 : i = (0,0)
    · simp [hi0]
    · by_cases hi1 : i = (1,1)
      · simp [hi1]
      · simp [hi0,hi1]
  · simp [hik]

private theorem quotient_zero_bits (b : ℕ) (i k : Fin 2 × Fin 2) :
    (if i=k ∧ i≠(0,0) then (2 : ℤ)^b else 0).natAbs.size ≤ b+1 ∧
      (if i=(1,1) then 24 else 12 : ℕ).size ≤ 5 := by
  constructor
  · split_ifs
    · exact quotient_pow_bits b
    · simp
  · split_ifs <;> decide

private theorem quotient_operand_spec (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleQuotientWidth N B d b
    let v := q1AngleQuotientOperands N j l B d b i k
    v.1.natAbs.size ≤ w ∧ v.2.size ≤ w ∧
      v.1 / (v.2 : ℤ) = (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k := by
  rw [q1_angle_retained_all_eq]
  by_cases hzero : (j,l)=(0,0)
  · simp only [q1AngleQuotientOperands,if_pos hzero,q1AngleAllRitzCorrectionScan]
    obtain ⟨hn,hd⟩ := quotient_zero_bits b i k
    refine ⟨hn.trans (by dsimp only [q1AngleQuotientWidth]; omega),
      hd.trans (by dsimp only [q1AngleQuotientWidth]; omega),?_⟩
    exact quotient_zero_formula b i k
  · simp only [q1AngleQuotientOperands,if_neg hzero,q1AngleAllRitzCorrectionScan]
    let q := 2*N.size+B+7
    let L := q1AngleRitzLiftScan N j l B
    let P := q1AnglePipelineInverseScan N j l B d
    have hlift := q1_angle_ritz_lift_and_correction N j l hzero B d
    have hinv := q1_angle_pipeline_inverse_scan N j l hzero B d
    have hK : L.denominator.natAbs.size ≤ 2*q+3 := hlift.2.2.1
    have hL : ∀ i m, (L.entries i m).natAbs.size ≤ 2*q+3 := hlift.2.2.2.1
    have hW : ∀ m n, (P.entries m n).natAbs.size ≤ d+1 := hinv.2.2.2.2.1
    obtain ⟨hd,hn⟩ := q1_correction_division_operand_bits L.denominator L.entries P.entries
      d b (2*q+3) (d+1) hK hL hW
    refine ⟨(hn i k).trans (by dsimp only [q1AngleQuotientWidth,q]; omega),
      hd.trans (by dsimp only [q1AngleQuotientWidth,q]; omega),?_⟩
    have hv := q1_integer_ritz_correction_value L.denominator L.entries P.entries d b
    simpa only [q1AngleRitzCorrectionScan,q1CorrectionDivisionNumerator,
      q1CorrectionDivisionDivisor,hv.1] using (hv.2 i k).symm

theorem q1_angle_retained_quotient_kernel (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleQuotientWidth N B d b
    let v := q1AngleQuotientOperands N j l B d b i k
    let p := booleanWordSignedDivProgram w
    let gs := booleanDAGSteps p.graph p.output
    v.1.natAbs.size ≤ w ∧ v.2.size ≤ w ∧
      q1AngleQuotientKernel N j l B d b i k =
        (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k ∧
      reflectionLegal gs ∧ gs.length ≤ 600*w^2+511*w+303 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      (2*w+1)+p.nodes+(w+3) ≤ 20*w^2+20*w+14 := by
  obtain ⟨hn,hd,hv⟩ := quotient_operand_spec N j l B d b i k
  have hres := boolean_word_signed_div_resources (q1AngleQuotientWidth N B d b)
  refine ⟨hn,hd,?_,hres.2.1,hres.2.2.1,hres.2.2.2.1,hres.2.2.2.2.1,hres.2.2.2.2.2⟩
  rw [q1AngleQuotientKernel,boolean_encoded_signed_div_value _ _ _ hn hd]
  exact hv

end
end QuantumAlgorithmResearch.RitzQuantumAccess
