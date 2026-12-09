import QuantumAlgorithmResearch.CouplingCPCharacterization.PrefixApproximationCore
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Full physical-prefix approximation

The unchanged factors are actual slices of the emitted eleven-wire code. Four
literal word occurrences account for four one-qubit errors. The proof works
on the entire physical register and on arbitrary finite-reference raw inputs;
it does not assume or establish the separate source-channel identity.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The complete nine-piece decomposition is checked on the actual finite data. -/
theorem contextualWord_reassemble (site : Bool) :
    contextualWord site =
      prefixPart site 0 ++ trineWord.map (code 5) ++
      prefixPart site 1 ++ finiteWordAdjoint (trineWord.map (code 5)) ++
      prefixPart site 2 ++ finiteWordAdjoint (trineWord.map (code 5)) ++
      prefixPart site 3 ++ trineWord.map (code 5) ++ prefixPart site 4 := by
  cases site <;> decide +kernel

/-- No unitary oracle is supplied: every scaffold letter passes the fixed-code validator. -/
theorem prefixPart_legal (site : Bool) (i : Fin 5) :
    finiteWordLegal 11 (prefixPart site i) = true := by
  cases site <;> fin_cases i <;> decide +kernel

/-- The actual program matrix is the product of its unchanged scaffolds and paid words. -/
theorem actualPrefix_eq_factors (site : Bool) :
    actualPrefix site = (prefixFactors site (wordMatrix trineWord)).prod := by
  have hw : finiteWordLegal 11 (trineWord.map (code 5)) = true :=
    mapped_word_legal 11 (5 : Fin 11) trineWord
  have hm : finiteCodeWordMatrix 11 (trineWord.map (code 5)) =
      wireGate 11 5 (wordMatrix trineWord) := mapped_word_matrix 11 (5 : Fin 11) trineWord
  have ha := finiteWordMatrix_adjoint 11 (trineWord.map (code 5)) hw
  rw [actualPrefix, contextualWord_reassemble]
  simp only [finiteWordMatrix_append, ha, hm,
    prefixFactors, List.prod_cons, List.prod_nil, Matrix.mul_one]

private theorem wire_tensor_split (n : ℕ) (w : Fin n) (U : Matrix Bool Bool ℂ) :
    wireGate n w U = relabelGate (Equiv.funSplitAt w Bool).symm
      (TensorGate U (1 : Matrix ({ j : Fin n // j ≠ w } → Bool)
        ({ j : Fin n // j ≠ w } → Bool) ℂ)) := by
  classical
  ext x y
  have hiff : (∀ k : Fin n, k ≠ w → x k = y k) ↔
      (fun k : {j : Fin n // j ≠ w} => x k.val) =
        (fun k : {j : Fin n // j ≠ w} => y k.val) := by
    constructor
    · intro h; funext k; exact h k k.property
    · intro h k hk; exact congrFun h ⟨k,hk⟩
  simp only [wireGate_apply, relabelGate, Matrix.reindex_apply,
    Matrix.submatrix_apply, TensorGate, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.symm_symm, Equiv.funSplitAt_apply]
  by_cases h : ∀ k : Fin n, k ≠ w → x k = y k
  · simp only [if_pos h, if_pos (hiff.mp h), mul_one]
  · have hn := (not_congr hiff).mp h
    simp only [if_neg h, if_neg hn, mul_zero]

/-- Wire lifting is isometric in the full-register Euclidean operator norm. -/
theorem wireGate_error_isometry (n : ℕ) (w : Fin n) (U V : Matrix Bool Bool ℂ) :
    ‖wireGate n w U - wireGate n w V‖ = ‖U - V‖ := by
  rw [wire_tensor_split, wire_tensor_split, l2_norm_relabelGate_sub]
  exact (l2_tensor_ancilla_error (J := ({j : Fin n // j ≠ w} → Bool)) U V).1

private theorem prefixPart_unitary (site : Bool) (i : Fin 5) :
    finiteCodeWordMatrix 11 (prefixPart site i) ∈ Matrix.unitaryGroup (Reg 11) ℂ :=
  (finite_code_word_determinant_invariant 11 _ (prefixPart_legal site i)).1

/-- Every factor is unitary by the actual fixed-word proof or the supplied local unitary. -/
theorem prefixFactors_unitary (site : Bool) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    (prefixFactors site U).prod ∈ Matrix.unitaryGroup (Reg 11) ℂ := by
  have hw := wireGate_unitary 11 5 U hU
  have ha : (wireGate 11 5 U).conjTranspose ∈ Matrix.unitaryGroup (Reg 11) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hw
  apply (Matrix.unitaryGroup (Reg 11) ℂ).list_prod_mem
  intro A hA
  simp only [prefixFactors, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prefixPart_unitary site 4
  · exact hw
  · exact prefixPart_unitary site 3
  · exact ha
  · exact prefixPart_unitary site 2
  · exact ha
  · exact prefixPart_unitary site 1
  · exact hw
  · exact prefixPart_unitary site 0

/-- Only the four word positions contribute to the ordered-product error sum. -/
theorem prefixFactors_error (site : Bool) (U V : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    ‖(prefixFactors site U).prod - (prefixFactors site V).prod‖ ≤ 4 * ‖U - V‖ := by
  let S := fun i : Fin 5 => finiteCodeWordMatrix 11 (prefixPart site i)
  let A := wireGate 11 5 U
  let B := wireGate 11 5 V
  have hS (i : Fin 5) : ‖S i‖ ≤ 1 := l2_norm_unitary_le_one (prefixPart_unitary site i)
  have hA : ‖A‖ ≤ 1 := l2_norm_unitary_le_one (wireGate_unitary 11 5 U hU)
  have hB : ‖B‖ ≤ 1 := l2_norm_unitary_le_one (wireGate_unitary 11 5 V hV)
  have hAH : ‖A.conjTranspose‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hA
  have hBH : ‖B.conjTranspose‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hB
  let pairs := [(S 4,S 4),(A,B),(S 3,S 3),(A.conjTranspose,B.conjTranspose),
    (S 2,S 2),(A.conjTranspose,B.conjTranspose),(S 1,S 1),(A,B),(S 0,S 0)]
  have hp : ∀ p ∈ pairs, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
    intro p hp
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hS 4,hS 4⟩
    · exact ⟨hA,hB⟩
    · exact ⟨hS 3,hS 3⟩
    · exact ⟨hAH,hBH⟩
    · exact ⟨hS 2,hS 2⟩
    · exact ⟨hAH,hBH⟩
    · exact ⟨hS 1,hS 1⟩
    · exact ⟨hA,hB⟩
    · exact ⟨hS 0,hS 0⟩
  have he := l2_norm_list_prod_sub_prod_le pairs hp
  have hleft : (pairs.map Prod.fst).prod = (prefixFactors site U).prod := rfl
  have hright : (pairs.map Prod.snd).prod = (prefixFactors site V).prod := rfl
  rw [hleft, hright] at he
  have hsum : (pairs.map (fun p => ‖p.1-p.2‖)).sum = 4 * ‖U-V‖ := by
    simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sub_self, norm_zero, zero_add, add_zero]
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    have hab : ‖A-B‖ = ‖U-V‖ := wireGate_error_isometry 11 5 U V
    rw [hab]
    ring
  exact he.trans_eq hsum

/-- Unitarity of the actual physical prefix is derived from its legal finite code. -/
theorem actualPrefix_unitary (site : Bool) :
    actualPrefix site ∈ Matrix.unitaryGroup (Reg 11) ℂ :=
  (finite_code_word_determinant_invariant 11 _ (contextual_word_legal site)).1

/-- The ideal comparison also acts unitarily on all physical encodings. -/
theorem idealPrefix_unitary (site : Bool) :
    idealPrefix site ∈ Matrix.unitaryGroup (Reg 11) ℂ :=
  prefixFactors_unitary site trineTarget trineTarget_unitary

/-- The certified 1/1024 word error is paid four times, uniformly on eleven wires. -/
theorem prefix_operator_error (site : Bool) :
    ‖actualPrefix site - idealPrefix site‖ ≤ (1 / 256 : ℝ) := by
  rw [actualPrefix_eq_factors, idealPrefix]
  have h := (prefixFactors_error site (wordMatrix trineWord) trineTarget
    (wordMatrix_unitary trineWord) trineTarget_unitary).trans
    (mul_le_mul_of_nonneg_left trine_word_error (by norm_num : (0 : ℝ) ≤ 4))
  norm_num at h ⊢
  exact h

/-- Raw finite-reference half trace error; no positivity or clean-input restriction. -/
theorem prefix_reference_error (site : Bool) (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :
    let U : Operator 2048 := relabelGate (bitVecEquiv 11) (actualPrefix site)
    let V : Operator 2048 := relabelGate (bitVecEquiv 11) (idealPrefix site)
    Matrix.traceNorm
      (TensorGate U (1 : Operator r) * X * (TensorGate U (1 : Operator r)).conjTranspose -
       TensorGate V (1 : Operator r) * X * (TensorGate V (1 : Operator r)).conjTranspose) / 2 ≤
      (1 / 256 : ℝ) * Matrix.traceNorm X := by
  dsimp only
  let U : Operator 2048 := relabelGate (bitVecEquiv 11) (actualPrefix site)
  let V : Operator 2048 := relabelGate (bitVecEquiv 11) (idealPrefix site)
  have hU : U ∈ Matrix.unitaryGroup (Fin 2048) ℂ := by
    apply (relabelGate_mem_unitaryGroup (bitVecEquiv 11) _).2
    exact actualPrefix_unitary site
  have hV : V ∈ Matrix.unitaryGroup (Fin 2048) ℂ := by
    apply (relabelGate_mem_unitaryGroup (bitVecEquiv 11) _).2
    exact idealPrefix_unitary site
  have he : ‖U-V‖ ≤ (1 / 256 : ℝ) := by
    change ‖relabelGate (bitVecEquiv 11) _ - relabelGate (bitVecEquiv 11) _‖ ≤ _
    rw [l2_norm_relabelGate_sub]
    exact prefix_operator_error site
  have hraw := finite_reference_conjugation_error U V r X hU hV
  calc
    _ ≤ (2 * ‖U-V‖ * Matrix.traceNorm X) / 2 :=
      div_le_div_of_nonneg_right hraw (by norm_num)
    _ = ‖U-V‖ * Matrix.traceNorm X := by ring
    _ ≤ (1 / 256 : ℝ) * Matrix.traceNorm X :=
      mul_le_mul_of_nonneg_right he (Matrix.traceNorm_nonneg X)

/-- Full frozen endpoint, without importing the research-contract file. -/
theorem prefix_endpoint :
    (∀ site : Bool,
      actualPrefix site ∈ Matrix.unitaryGroup (Reg 11) ℂ ∧
      idealPrefix site ∈ Matrix.unitaryGroup (Reg 11) ℂ ∧
      ‖actualPrefix site - idealPrefix site‖ ≤ (1 / 256 : ℝ)) ∧
    (∀ (site : Bool) (r : ℕ)
        (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ),
      let U : Operator 2048 := relabelGate (bitVecEquiv 11) (actualPrefix site)
      let V : Operator 2048 := relabelGate (bitVecEquiv 11) (idealPrefix site)
      Matrix.traceNorm
        (TensorGate U (1 : Operator r) * X * (TensorGate U (1 : Operator r)).conjTranspose -
         TensorGate V (1 : Operator r) * X * (TensorGate V (1 : Operator r)).conjTranspose) / 2 ≤
        (1 / 256 : ℝ) * Matrix.traceNorm X) := by
  exact ⟨fun site => ⟨actualPrefix_unitary site, idealPrefix_unitary site,
    prefix_operator_error site⟩, prefix_reference_error⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
