module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesis
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisNode
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparationNative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

A bounded exact classical search for a rational branch probability.
The output contains the paired controlled word and the number of
certificate tests performed by the same run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PaidRotation

open QuantumAlgorithmResearch.LCHSNormalizedPreparation
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The exact search produces the word and counts the candidates
    inspected in that same run. -/
def core (q : ℚ) (prec depth : ℕ) : Option (List (Fin 3)) × ℕ :=
  let x := (bisectHalfTangent q prec).1
  certifiedRotationReceipt (doubledCayleyCos x) (doubledCayleySin x)
    (doubledCayleyDen x) (1/(2 : ℚ)^prec) depth

/-- The precision and depth are public, and search and accounting
    share the same exact rational result. -/
def compile (q : ℚ) (prec depth control target : ℕ) : Option (List FiniteGateCode) × ℕ :=
  if q = 0 then (some [], 0)
  else
    let receipt := core q prec depth
    (receipt.1.map (fun w => pairedWord control target (searchWordCore w)),receipt.2)

/-- The counted search returns the word accepted by the original
    overlap verifier, with no second search in the emitter. -/
theorem compile_word (q : ℚ) (prec depth c t : ℕ) :
    (compile q prec depth c t).1 = boundedRotation q prec depth c t := by
  by_cases h : q = 0 <;> simp [compile,core,boundedRotation,h,certifiedRotationReceipt_spec]

theorem core_tests (q : ℚ) (prec depth : ℕ) :
    2*(core q prec depth).2+1 ≤ 3^(depth+1) := by
  unfold core
  dsimp only
  rw [certifiedRotationReceipt_spec]
  exact (nativeRotationCertificateTests_bound _ _ _ _ _).1

/-- Candidate tests are charged even when the depth is insufficient.
    This is an exponential bound in the public search depth. -/
theorem compile_tests (q : ℚ) (prec depth c t : ℕ) :
    2*(compile q prec depth c t).2+1 ≤ 3^(depth+1) := by
  unfold compile
  split
  · exact Nat.one_le_pow' _ 2
  · exact core_tests q prec depth

/-- The returned physical word and its count satisfy one local
    contract. The active block has the intended rotation's phase. -/
theorem compile_accuracy (q : ℚ) (hq : 0 < q) (hu : q ≤ 1) (prec depth : ℕ)
    (word : List FiniteGateCode) (h : (compile q prec depth 0 1).1 = some word) :
    word.length ≤ 2*depth+2 ∧
    ∃ A : Matrix Bool Bool ℂ,
      relabelGate (finTwoArrowEquiv Bool) (finiteCodeWordMatrix 2 word) =
        select (fun b : Bool => if b then A else 1) ∧
      ‖A-rotation (Real.sqrt (1-(q : ℝ))) (Real.sqrt (q : ℝ))‖ ≤
        3*(1/(2 : ℝ)^prec) := by
  rw [compile_word] at h
  rcases bounded_rotation_receipt q prec depth 0 1 word h with ⟨hz,_⟩ | ⟨_,_,_,hl⟩
  · exact (hq.ne' hz).elim
  · exact ⟨hl,bounded_rotation_probability_error q hq hu prec depth word h⟩

/-- One public depth profile suffices for all branch probabilities.
    The bound controls word length and certificate tests separately. -/
theorem uniform_classical_search :
    ∃ C : ℕ, ∀ q prec depth c t, C*(prec+1)^4 ≤ depth →
      (compile q prec depth c t).1.isSome = true ∧
      2*(compile q prec depth c t).2+1 ≤ 3^(depth+1) := by
  obtain ⟨C,hC⟩ := bounded_rotation_uniform_total
  exact ⟨C,fun q prec depth c t h => ⟨by rw [compile_word]; exact hC q prec depth c t h,
    compile_tests q prec depth c t⟩⟩

/-- The Pauli-X word is exact in the same three-letter alphabet. -/
def xWord : List (Fin 3) := [0,1,1,1,1,0]

private theorem xWord_eq : ctEval xWord = searchPauliX := by
  have sg : ctEval ([1,1,1,1] : List (Fin 3)) = tGateM^4 := by
    simp only [ctEval_cons,ctEval_nil,ctGen,Matrix.cons_val_one,mul_one,pow_succ,pow_zero]
    noncomm_ring
  change ctEval ([0] ++ [1,1,1,1] ++ [0]) = _
  rw [ctEval_append,ctEval_append,sg]
  simp only [ctEval_cons,ctEval_nil,mul_one]
  change hGateM*tGateM^4*hGateM = _
  rw [tGateM_pow,tPhase_pow_four]
  have hsq : ((↑((Real.sqrt 2)⁻¹) : ℂ)^2)*2 = 1 := by
    rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hGateM,searchPauliX,Matrix.mul_apply,Fin.sum_univ_two,
      ← Complex.ofReal_inv] <;> ring_nf <;> exact hsq

def activeWord (w : List (Fin 3)) : List (Fin 3) :=
  w ++ xWord ++ ctInvWord w ++ xWord

private theorem activeWord_eq (w : List (Fin 3)) : ctEval (activeWord w) = searchActiveBlock w := by
  simp only [activeWord,ctEval_append,xWord_eq,← star_ctEval,Matrix.star_eq_conjTranspose,searchActiveBlock]

private theorem activeWord_length (w : List (Fin 3)) : (activeWord w).length = 2*w.length+12 := by
  simp only [activeWord,xWord,ctInvWord,List.length_append,List.length_map,List.length_reverse,
    List.length_cons,List.length_nil]
  omega

/-- Produce the actual Clifford–T word consumable by the selector
    and seed emitter. -/
def toRotationWords (prec depth : ℕ) : PreparationNative.RotationWords :=
  fun q inverse =>
    if q = 0 then [] else
    match (core q prec depth).1 with
    | none => []
    | some w => if inverse then ctInvWord (activeWord w) else activeWord w

private theorem realRotation {q : ℚ} :
    relabelGate boolEquivFin2
      (rotation (Real.sqrt (1-(q : ℝ))) (Real.sqrt (q : ℝ))) = RotationNative.matrix q false := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem nativeAdjoint (q : ℚ) :
    (RotationNative.matrix q false)ᴴ = RotationNative.matrix q true := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RotationNative.matrix,RotationNative.signedSine,Matrix.conjTranspose_apply,
      TreePreparation.c,TreePreparation.s]

private theorem active_error (q : ℚ) (hq : 0 ≤ q) (hu : q ≤ 1) (prec depth : ℕ)
    (w : List (Fin 3)) (h : (core q prec depth).1 = some w) :
    ‖ctEval (activeWord w)-RotationNative.matrix q false‖ ≤ 3*(1/(2 : ℝ)^prec) := by
  let x := (bisectHalfTangent q prec).1
  let δ := (1/(2 : ℚ)^prec)
  have hw := findCertifiedRotation_some (doubledCayleyCos x) (doubledCayleySin x)
    (doubledCayleyDen x) δ depth w (by simpa only [core,certifiedRotationReceipt_spec] using h)
  have hδ : (0 : ℚ) ≤ δ := by dsimp [δ]; positivity
  have hden : 0 < doubledCayleyDen x := by unfold doubledCayleyDen; positivity
  have hs := (rotationCertificate_iff_operator_approx _ _ _ _ hden (doubled_cayley_circle x) hδ w).mp hw.1
  let R := relabelGate boolEquivFin2 (rotation
    ((doubledCayleyCos x : ℝ)/(doubledCayleyDen x : ℝ))
    ((doubledCayleySin x : ℝ)/(doubledCayleyDen x : ℝ)))
  have hb : ‖R-RotationNative.matrix q false‖ ≤ 2*(1/(2 : ℝ)^prec) := by
    rw [← realRotation,l2_norm_relabelGate_sub]
    exact bisection_rotation_error q hq hu prec
  rw [activeWord_eq,show searchActiveBlock w-RotationNative.matrix q false =
    (searchActiveBlock w-R)+(R-RotationNative.matrix q false) by abel]
  have hh : ‖searchActiveBlock w-R‖ ≤ 1/(2 : ℝ)^prec := by
    simpa [R,δ] using hs
  exact (norm_add_le _ _).trans (by linarith)

/-- Local error and output length of the paid Clifford–T generator.
    Positive branches use the returned word, and inverse branches
    reverse that word's adjoint letters. -/
theorem toRotationWords_spec (q : ℚ) (hq : 0 ≤ q) (hu : q ≤ 1) (prec depth : ℕ)
    (hh : q = 0 ∨ (core q prec depth).1.isSome = true) (v : Bool) :
    (toRotationWords prec depth q v).length ≤ 2*depth+12 ∧
      ‖RotationNative.matrix q v-ctEval (toRotationWords prec depth q v)‖ ≤ 3*(1/(2 : ℝ)^prec) := by
  by_cases hz : q = 0
  · subst q
    have hI : RotationNative.matrix 0 v = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> cases v <;> norm_num [RotationNative.matrix,
        RotationNative.signedSine,TreePreparation.c,TreePreparation.s,Matrix.one_apply]
    simp [toRotationWords,hI]
  · obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (hh.resolve_left hz)
    have hl := (findCertifiedRotation_some _ _ _ _ _ w
      (by simpa only [core,certifiedRotationReceipt_spec] using hw)).2
    have hl' : (activeWord w).length ≤ 2*depth+12 := by rw [activeWord_length]; omega
    have he := active_error q hq hu prec depth w hw
    cases v
    · simp only [toRotationWords,ite_eq_right hz,hw,Bool.false_eq_true,ite_false]
      exact ⟨hl',by rwa [norm_sub_rev]⟩
    · simp only [toRotationWords,ite_eq_right hz,hw,ite_true]
      refine ⟨by simpa [ctInvWord] using hl',?_⟩
      rw [← nativeAdjoint,← star_ctEval,Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_sub,
        Matrix.l2_opNorm_conjTranspose,norm_sub_rev]
      exact he

/-- A single depth threshold gives a total classical generator for
    every branch of every selector and range tree. -/
theorem uniform_paid_words :
    ∃ C : ℕ, ∀ prec depth, C*(prec+1)^4 ≤ depth →
      ∀ q v, 0 ≤ q → q ≤ 1 →
        (toRotationWords prec depth q v).length ≤ 2*depth+12 ∧
        ‖RotationNative.matrix q v-ctEval (toRotationWords prec depth q v)‖ ≤ 3*(1/(2 : ℝ)^prec) := by
  obtain ⟨C,hC⟩ := cayley_certificate_uniform_depth
  refine ⟨C,fun prec depth hd q v hq hu => toRotationWords_spec q hq hu prec depth (.inr ?_) v⟩
  let x := (bisectHalfTangent q prec).1
  obtain ⟨word,hc,hlen⟩ := hC x prec
  rw [Option.isSome_iff_ne_none]
  intro h
  rw [core,certifiedRotationReceipt_spec] at h
  have hh := (findCertifiedRotation_none_iff _ _ _ _ _).mp h word (hlen.trans hd)
  rw [hc] at hh
  contradiction

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PaidRotation
