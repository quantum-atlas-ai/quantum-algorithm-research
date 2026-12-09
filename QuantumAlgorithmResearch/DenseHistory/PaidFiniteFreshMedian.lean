import QuantumAlgorithmResearch.DenseHistory.PaidFreshWordProduct
import QuantumAlgorithmResearch.DenseHistory.PaidAEMedian
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
A finite trial contains only its physical width, actual instruction list,
and rational decoder. Its execution always starts from the complete zero
register. Fresh trials execute literal disjoint renamed copies and take
the native rational median of their complete measured registers.

The single-trial good-mass hypothesis is a local statistical premise about
this actual execution. The product law is proved from the disjoint physical
word; independence, reset, and a sampling oracle are not input fields.
Widths zero and one median copy retain their exact state semantics,
including scalar phases. No application-specific bias is added here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidFiniteFreshMedian

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

structure Trial where
  width : ℕ
  word : List (Instruction width)
  decode : Reg width → ℚ

/-- Legality is an ordinary proposition, not part of the finite input. -/
def Trial.Legal (q : Trial) : Prop := reflectionLegal (q.word.map interpret)

theorem trial_legal (q : Trial) (hw : reflectionLegal (q.word.map interpret)) :
    q.Legal := hw

theorem trial_legal_iff (q : Trial) :
    q.Legal ↔ reflectionLegal (q.word.map interpret) := Iff.rfl

noncomputable def execute (q : Trial) : QState (Reg q.width) :=
  PaidFreshWordProduct.singleOutput q.word

theorem execute_run (q : Trial) :
    execute q = Run 1 (reflectionCompile (q.word.map interpret))
      (Ket (ZeroStr q.width)) := rfl

theorem execute_normalized (q : Trial) (hw : reflectionLegal (q.word.map interpret)) :
    Normalized (execute q) :=
  PaidFreshWordProduct.singleOutput_normalized q.word hw

/-- Exactly 2r+1 disjoint actual words, followed by finite rational sorting. -/
def fresh (q : Trial) (r : ℕ) : Trial where
  width := (2*r+1)*q.width
  word := PaidFreshWordProduct.instructions (2*r+1) q.word
  decode z := nativeRationalMedian r
    (fun j => q.decode (PaidFreshWordProduct.blockEquiv (2*r+1) q.width z j))

@[simp] theorem fresh_width (q : Trial) (r : ℕ) :
    (fresh q r).width = (2*r+1)*q.width := rfl

theorem execute_fresh (q : Trial) (r : ℕ) :
    execute (fresh q r) = PaidFreshWordProduct.output (2*r+1) q.word := rfl

theorem fresh_resources (q : Trial) (hw : reflectionLegal (q.word.map interpret)) (r : ℕ) :
    reflectionLegal ((fresh q r).word.map interpret) ∧
      (fresh q r).width = (2*r+1)*q.width ∧
      (fresh q r).word.length = (2*r+1)*q.word.length ∧
      QueryCount (reflectionCompile ((fresh q r).word.map interpret)) = 0 ∧
      GateCount (reflectionCompile ((fresh q r).word.map interpret)) =
        (2*r+1)*q.word.length := by
  have hf := PaidFreshWordProduct.instructions_resources (2*r+1) q.word hw
  exact ⟨hf.1,rfl,hf.2.1,hf.2.2.1,hf.2.2.2⟩

theorem fresh_legal (q : Trial) (hw : reflectionLegal (q.word.map interpret)) (r : ℕ) :
    reflectionLegal ((fresh q r).word.map interpret) := (fresh_resources q hw r).1

theorem fresh_normalized (q : Trial) (hw : reflectionLegal (q.word.map interpret)) (r : ℕ) :
    Normalized (execute (fresh q r)) := execute_normalized _ (fresh_legal q hw r)

/-- The actual complete-register Born distribution of one physical execution. -/
noncomputable def oneLaw (q : Trial) (hw : reflectionLegal (q.word.map interpret)) :
    FinDist (Reg q.width) where
  prob z := BornProb (execute q) z
  nonneg z := bornProb_nonneg _ z
  sum_one := bornProb_sum_eq_one (execute_normalized q hw)

theorem oneLaw_mass (q : Trial) (hw : reflectionLegal (q.word.map interpret))
    (E : Reg q.width → Prop) :
    Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw q hw) E =
      MeasureProb (execute q) (Finset.univ.filter E) := rfl

noncomputable def failureEvent (q : Trial) (mu R : ℝ) : Finset (Reg q.width) :=
  Finset.univ.filter (fun z => R < |(q.decode z:ℝ)-mu|)

def tupleEstimate (q : Trial) (r : ℕ) (ω : Fin (2*r+1) → Reg q.width) : ℚ :=
  nativeRationalMedian r (fun j => q.decode (ω j))

noncomputable def tupleFailure (q : Trial) (mu R : ℝ) (r : ℕ) :
    Finset (Fin (2*r+1) → Reg q.width) :=
  Finset.univ.filter (fun ω => R < |(tupleEstimate q r ω:ℝ)-mu|)

theorem tupleFailure_eq_sorted (q : Trial) (mu R : ℝ) (r : ℕ) :
    tupleFailure q mu R r = Finset.univ.filter
      (fun ω : Fin (2*r+1) → Reg q.width => R <
        |sortedBlockMedian r (fun j => (q.decode (ω j):ℝ))-mu|) := by
  ext ω
  simp only [tupleFailure,Finset.mem_filter,Finset.mem_univ,true_and,
    tupleEstimate,nativeRationalMedian_cast]

theorem failureEvent_eq (q : Trial) (mu R : ℝ) (r : ℕ) :
    PaidFreshWordProduct.event (2*r+1) q.width (tupleFailure q mu R r) =
      failureEvent (fresh q r) mu R := by
  ext z
  rw [PaidFreshWordProduct.mem_event]
  constructor
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩

/-- Whole physical tuple-event equality; no iid premise is used. -/
theorem failure_probability_eq_product (q : Trial)
    (hw : reflectionLegal (q.word.map interpret)) (mu R : ℝ) (r : ℕ) :
    MeasureProb (execute (fresh q r)) (failureEvent (fresh q r) mu R) =
      (oneLaw q hw).probEvent
        (fun ω : Fin (2*r+1) → Reg q.width => R <
          |sortedBlockMedian r (fun j => (q.decode (ω j):ℝ))-mu|) := by
  rw [execute_fresh,← failureEvent_eq q mu R r]
  erw [PaidFreshWordProduct.output_event (N:=q.width) (2*r+1) q.word hw
    (tupleFailure q mu R r)]
  rw [tupleFailure_eq_sorted]
  rfl

theorem single_bad_of_single_good (q : Trial)
    (hw : reflectionLegal (q.word.map interpret)) (mu R : ℝ)
    (hgood : (3:ℝ)/4 ≤ MeasureProb (execute q)
      (Finset.univ.filter (fun z => |(q.decode z:ℝ)-mu| ≤ R))) :
    Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw q hw) (fun z => R < |(q.decode z:ℝ)-mu|) ≤ 1/4 := by
  have hg : (3:ℝ)/4 ≤ Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (oneLaw q hw)
      (fun z => |(q.decode z:ℝ)-mu| ≤ R) := by
    rw [oneLaw_mass]
    exact hgood
  have hc := Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass_complement (oneLaw q hw)
    (fun z => |(q.decode z:ℝ)-mu| ≤ R)
  simp only [not_le] at hc
  linarith

/-- A local premise about the real single execution yields the actual
fresh-word failure bound with the same center and radius. -/
theorem median_failure_of_single_good (q : Trial)
    (hw : reflectionLegal (q.word.map interpret)) (mu R : ℝ) (hR : 0 ≤ R)
    (hgood : (3:ℝ)/4 ≤ MeasureProb (execute q)
      (Finset.univ.filter (fun z => |(q.decode z:ℝ)-mu| ≤ R))) (r : ℕ) :
    MeasureProb (execute (fresh q r))
      (Finset.univ.filter (fun z => R < |((fresh q r).decode z:ℝ)-mu|)) ≤
        (8/9:ℝ)^r := by
  change MeasureProb (execute (fresh q r)) (failureEvent (fresh q r) mu R) ≤ _
  rw [failure_probability_eq_product q hw mu R r]
  apply Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.sorted_median_failure (oneLaw q hw)
    (fun z => (q.decode z:ℝ)) r mu R hR
  exact (single_bad_of_single_good q hw mu R hgood).trans (by norm_num)

def confidenceRounds (eta : ℚ) : ℕ := PaidAEMedian.confidenceRounds eta

def confidence (q : Trial) (eta : ℚ) : Trial := fresh q (confidenceRounds eta)

theorem confidence_tail (eta : ℚ) (heta : 0 < eta) :
    (8/9:ℝ)^(confidenceRounds eta) ≤ (eta:ℝ) :=
  PaidAEMedian.confidence_tail eta heta

theorem confidence_failure_of_single_good (q : Trial)
    (hw : reflectionLegal (q.word.map interpret)) (mu R : ℝ) (hR : 0 ≤ R)
    (hgood : (3:ℝ)/4 ≤ MeasureProb (execute q)
      (Finset.univ.filter (fun z => |(q.decode z:ℝ)-mu| ≤ R)))
    (eta : ℚ) (heta : 0 < eta) :
    MeasureProb (execute (confidence q eta))
      (Finset.univ.filter (fun z => R < |((confidence q eta).decode z:ℝ)-mu|)) ≤
        (eta:ℝ) :=
  (median_failure_of_single_good q hw mu R hR hgood (confidenceRounds eta)).trans
    (confidence_tail eta heta)

theorem confidence_resources (q : Trial) (hw : reflectionLegal (q.word.map interpret))
    (eta : ℚ) :
    reflectionLegal ((confidence q eta).word.map interpret) ∧
      (confidence q eta).width = (2*confidenceRounds eta+1)*q.width ∧
      (confidence q eta).word.length = (2*confidenceRounds eta+1)*q.word.length ∧
      QueryCount (reflectionCompile ((confidence q eta).word.map interpret)) = 0 ∧
      GateCount (reflectionCompile ((confidence q eta).word.map interpret)) =
        (2*confidenceRounds eta+1)*q.word.length :=
  fresh_resources q hw (confidenceRounds eta)

theorem confidence_normalized (q : Trial) (hw : reflectionLegal (q.word.map interpret))
    (eta : ℚ) : Normalized (execute (confidence q eta)) :=
  fresh_normalized q hw (confidenceRounds eta)

/-- Generic literal inverse resources, with exactly the original list fee. -/
theorem inverse_resources (q : Trial) (hw : reflectionLegal (q.word.map interpret)) :
    reflectionLegal ((wordAdjoint q.word).map interpret) ∧
      (wordAdjoint q.word).length = q.word.length ∧
      QueryCount (reflectionCompile ((wordAdjoint q.word).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((wordAdjoint q.word).map interpret)) = q.word.length := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ hw
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length]

theorem inverse_matrix (q : Trial) (hw : reflectionLegal (q.word.map interpret)) :
    matrix (wordAdjoint q.word) = (matrix q.word)ᴴ := matrix_wordAdjoint _ hw

theorem fresh_inverse_resources (q : Trial) (hw : reflectionLegal (q.word.map interpret))
    (r : ℕ) :
    reflectionLegal ((wordAdjoint (fresh q r).word).map interpret) ∧
      (wordAdjoint (fresh q r).word).length = (2*r+1)*q.word.length ∧
      QueryCount (reflectionCompile ((wordAdjoint (fresh q r).word).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((wordAdjoint (fresh q r).word).map interpret)) =
        (2*r+1)*q.word.length := by
  have hf := fresh_resources q hw r
  have hi := inverse_resources (fresh q r) hf.1
  exact ⟨hi.1,hi.2.1.trans hf.2.2.1,hi.2.2.1,hi.2.2.2.trans hf.2.2.1⟩

theorem fresh_inverse_matrix (q : Trial) (hw : reflectionLegal (q.word.map interpret))
    (r : ℕ) :
    matrix (wordAdjoint (fresh q r).word) = (matrix (fresh q r).word)ᴴ :=
  inverse_matrix (fresh q r) (fresh_legal q hw r)

theorem confidence_inverse_resources (q : Trial)
    (hw : reflectionLegal (q.word.map interpret)) (eta : ℚ) :
    reflectionLegal ((wordAdjoint (confidence q eta).word).map interpret) ∧
      (wordAdjoint (confidence q eta).word).length = (2*confidenceRounds eta+1)*q.word.length ∧
      QueryCount (reflectionCompile ((wordAdjoint (confidence q eta).word).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((wordAdjoint (confidence q eta).word).map interpret)) =
        (2*confidenceRounds eta+1)*q.word.length :=
  fresh_inverse_resources q hw (confidenceRounds eta)

theorem confidence_inverse_matrix (q : Trial)
    (hw : reflectionLegal (q.word.map interpret)) (eta : ℚ) :
    matrix (wordAdjoint (confidence q eta).word) = (matrix (confidence q eta).word)ᴴ :=
  fresh_inverse_matrix q hw (confidenceRounds eta)

end QuantumAlgorithmResearch.DenseHistory.PaidFiniteFreshMedian
