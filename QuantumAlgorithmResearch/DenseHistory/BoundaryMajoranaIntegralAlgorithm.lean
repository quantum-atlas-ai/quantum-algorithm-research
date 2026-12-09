import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFreshMedian
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
A total finite program packet for the original full-chain boundary integral.
The first branch reads n from the actual field array: n=0 emits a genuinely
zero-width empty word and rational output T. On positive chains, T=0 emits
the same zero-width empty word with output zero. Only the remaining branch
constructs the existing ODE/readout/native-AE/fresh-median program.

The target is always OriginalReadout.targetMean of the same original arrays
and same paid Pprep marginal. No value, ODE accuracy, iid, reset, gap, or
native/reference success law is a constructor input or endpoint hypothesis.
The caller supplies positive error/confidence and actual Pprep legality.

Program stores only finite width/tags and a rational record decoder. Matrix,
state and integral objects occur only in proof-side consumers. Every positive
branch preparation/control/inverse/purifier occurrence is paid; the explicit
constant branches execute no Pprep. No lambda-zero optimization, fixed gate
alphabet synthesis, or classical bit/runtime theorem is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegralAlgorithm

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open PauliClockSignalExpectation
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- No proof or successful semantics is stored in the actual program packet. -/
structure Program where
  width : ℕ
  word : List (Instruction width)
  decode : Reg width → ℚ

def constantProgram (q : ℚ) : Program := ⟨0,[],fun _ => q⟩

def freshProgram {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : Program :=
  { width := BoundaryMajoranaFreshMedian.width x e T eps
      (BoundaryMajoranaFreshMedian.confidenceRounds eta)
    word := BoundaryMajoranaFreshMedian.confidenceInstructions x T eps hn Pprep eta
    decode := BoundaryMajoranaFreshMedian.confidenceEstimate x e T eps eta }

/-- Both finite branch tests precede all ODE/normalization/AE construction. -/
def program {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : Program :=
  if hn : 0<n x then
    if T=0 then constantProgram 0 else freshProgram x T eps hn Pprep eta
  else constantProgram T

def width {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : ℕ := (program x T eps Pprep eta).width

def instructions {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    List (Instruction (width x T eps Pprep eta)) := (program x T eps Pprep eta).word

def estimate {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    Reg (width x T eps Pprep eta) → ℚ := (program x T eps Pprep eta).decode

noncomputable def execute (p : Program) : QState (Reg p.width) :=
  Run 1 (reflectionCompile (p.word.map interpret)) (Ket (ZeroStr p.width))

noncomputable def output {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : QState (Reg (width x T eps Pprep eta)) :=
  execute (program x T eps Pprep eta)

private def packetLegal (p : Program) : Prop := reflectionLegal (p.word.map interpret)
private def packetLength (p : Program) : ℕ := p.word.length

theorem program_of_pos {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : 0<n x) :
    program x T eps Pprep eta=
      if T=0 then constantProgram 0 else freshProgram x T eps hn Pprep eta := dif_pos hn

theorem program_of_nonpos {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : ¬0<n x) :
    program x T eps Pprep eta=constantProgram T := dif_neg hn

theorem program_of_pos_nonzero {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : 0<n x) (ht : T≠0) :
    program x T eps Pprep eta=freshProgram x T eps hn Pprep eta := by
  rw [program_of_pos x T eps Pprep eta hn,if_neg ht]

theorem program_of_zero_chain {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hn : n x=0) :
    program x T eps Pprep eta=constantProgram T :=
  program_of_nonpos x T eps Pprep eta (by rw [hn]; omega)

theorem program_of_zero_time {e : ℕ} (x : Input) (eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    program x 0 eps Pprep eta=constantProgram 0 := by
  by_cases hn : 0<n x
  · rw [program_of_pos x 0 eps Pprep eta hn,if_pos rfl]
  · exact program_of_nonpos x 0 eps Pprep eta hn

theorem constant_execute (q : ℚ) : execute (constantProgram q)=Ket (ZeroStr 0) := by
  rw [execute,run_reflectionCompile]
  change (1 : Matrix (Reg 0) (Reg 0) ℂ)*ᵥKet (ZeroStr 0)=Ket (ZeroStr 0)
  exact Matrix.one_mulVec _

private theorem constant_legal (q : ℚ) :
    reflectionLegal ((constantProgram q).word.map interpret) := by
  intro g hg
  cases hg

private theorem fresh_legal {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((freshProgram x T eps hn Pprep eta).word.map interpret) :=
  (BoundaryMajoranaFreshMedian.confidence_resources x T eps hn Pprep hP eta).1

theorem program_legal {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((program x T eps Pprep eta).word.map interpret) := by
  change packetLegal (program x T eps Pprep eta)
  by_cases hn : 0<n x
  · by_cases ht : T=0
    · rw [program_of_pos x T eps Pprep eta hn,if_pos ht]
      exact constant_legal 0
    · rw [program_of_pos_nonzero x T eps Pprep eta hn ht]
      exact fresh_legal x T eps hn Pprep eta hP
  · rw [program_of_nonpos x T eps Pprep eta hn]
    exact constant_legal T

theorem instructions_legal {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps Pprep eta).map interpret) := program_legal x T eps Pprep eta hP

theorem output_execution {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    output x T eps Pprep eta=
      Run 1 (reflectionCompile ((instructions x T eps Pprep eta).map interpret))
        (Ket (ZeroStr (width x T eps Pprep eta))) := rfl

theorem output_eq_matrix {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    output x T eps Pprep eta=matrix (instructions x T eps Pprep eta)*ᵥ
      Ket (ZeroStr (width x T eps Pprep eta)) := by
  rw [output_execution,run_reflectionCompile]
  rfl

theorem output_normalized {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    Normalized (output x T eps Pprep eta) := by
  rw [output_eq_matrix]
  exact normalized_applyGate (reflectionProgramMatrix_unitary _ (instructions_legal x T eps Pprep eta hP))
    (normalized_ket _)

/-- Dimension is generalized independently of x, so elimination transports
the SAME Pprep type automatically without a physical rename or free density. -/
private theorem zero_expectation_of_eq {m e : ℕ} (h J : ℕ → ℝ) (T : ℝ)
    (Pprep : List (Instruction (m+e))) (hP : reflectionLegal (Pprep.map interpret)) (hm : m=0) :
    (Matrix.trace (rhoPrep Pprep*
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full m h J)
        (FilteredEvolution.PauliChain.full_hermitian m h J)).timeIntegral T
          (PaidLocalY.localTarget m))).re=T := by
  subst m
  exact BoundaryMajoranaOriginalReadout.zero_chain_integral_expectation h J T Pprep hP

theorem targetMean_zero_chain {e : ℕ} (x : Input) (T : ℚ)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) (hn : n x=0) :
    BoundaryMajoranaOriginalReadout.targetMean x T Pprep=(T:ℝ) :=
  zero_expectation_of_eq (fieldsReal x) (bondsReal x) (T:ℝ) Pprep hP hn

theorem targetMean_zero_time {e : ℕ} (x : Input)
    (Pprep : List (Instruction (n x+e))) : BoundaryMajoranaOriginalReadout.targetMean x 0 Pprep=0 := by
  simp [BoundaryMajoranaOriginalReadout.targetMean,BoundaryMajoranaOriginalReadout.originalIntegral]

/-- A real-valued wrapper lets branch proofs rewrite the whole dependent
packet at once, rather than casting its word, state and event separately. -/
noncomputable def failureProbability (p : Program) (eps : ℚ) (target : ℝ) : ℝ :=
  MeasureProb (execute p)
    (Finset.univ.filter (fun z => (eps:ℝ) < |(p.decode z:ℝ)-target|))

private theorem constant_failure (q eps : ℚ) (heps : 0<eps) :
    failureProbability (constantProgram q) eps (q:ℝ)=0 := by
  have hp : ¬(eps:ℝ)<0 := not_lt_of_ge (by exact_mod_cast heps.le)
  simp [failureProbability,constantProgram,hp,MeasureProb]

private theorem fresh_failure {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (heta : 0<eta)
    (hP : reflectionLegal (Pprep.map interpret)) :
    failureProbability (freshProgram x T eps hn Pprep eta) eps
      (BoundaryMajoranaOriginalReadout.targetMean x T Pprep)≤(eta:ℝ) := by
  change MeasureProb (BoundaryMajoranaFreshMedian.output x T eps hn Pprep
    (BoundaryMajoranaFreshMedian.confidenceRounds eta))
      (Finset.univ.filter (fun z => (eps:ℝ) <
        |(BoundaryMajoranaFreshMedian.confidenceEstimate x e T eps eta z:ℝ)-
          BoundaryMajoranaOriginalReadout.targetMean x T Pprep|))≤(eta:ℝ)
  exact BoundaryMajoranaFreshMedian.confidence_original_integral_failure
    x T eps heps hn Pprep hP eta heta

theorem failureProbability_le {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (heta : 0<eta)
    (hP : reflectionLegal (Pprep.map interpret)) :
    failureProbability (program x T eps Pprep eta) eps
      (BoundaryMajoranaOriginalReadout.targetMean x T Pprep)≤(eta:ℝ) := by
  have hetaR : (0:ℝ)≤eta := by exact_mod_cast heta.le
  by_cases hn : 0<n x
  · by_cases ht : T=0
    · subst T
      rw [program_of_zero_time,targetMean_zero_time]
      simpa only [Rat.cast_zero] using (constant_failure 0 eps heps).le.trans hetaR
    · rw [program_of_pos_nonzero x T eps Pprep eta hn ht]
      exact fresh_failure x T eps heps hn Pprep eta heta hP
  · rw [program_of_nonpos x T eps Pprep eta hn,
      targetMean_zero_chain x T Pprep hP (Nat.eq_zero_of_not_pos hn)]
    exact (constant_failure T eps heps).le.trans hetaR

/-- Total original-input endpoint, with no positive-spin premise. All output
registers start at the actual whole zero state, including the constant cases. -/
theorem original_integral_failure {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (heta : 0<eta)
    (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps Pprep eta)
      (Finset.univ.filter (fun z => (eps:ℝ) < |(estimate x T eps Pprep eta z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|))≤(eta:ℝ) :=
  failureProbability_le x T eps heps Pprep eta heta hP

/-- Exact branch tag ledger. The constant branches never build an AE word. -/
def tagFee {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : ℕ :=
  if hn : 0<n x then
    if T=0 then 0 else (2*BoundaryMajoranaFreshMedian.confidenceRounds eta+1)*
      (BoundaryMajoranaFreshMedian.word x T eps hn Pprep).length
  else 0

def fullBudget {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) : ℕ :=
  if hn : 0<n x then
    if T=0 then 0 else (2*BoundaryMajoranaFreshMedian.confidenceRounds eta+1)*
      PaidAEProgram.gateBudget (BoundaryMajoranaAEStatistics.gridBits x T eps) (n x+e)
        (BoundaryMajoranaAEStatistics.Aword x T eps hn Pprep)
  else 0

theorem width_eq {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) :
    width x T eps Pprep eta=
      if 0<n x then if T=0 then 0 else BoundaryMajoranaFreshMedian.width x e T eps
        (BoundaryMajoranaFreshMedian.confidenceRounds eta) else 0 := by
  by_cases hn : 0<n x
  · by_cases ht : T=0
    · simp only [width,program,dif_pos hn,if_pos hn,if_pos ht,constantProgram]
    · simp only [width,program,dif_pos hn,if_pos hn,if_neg ht,freshProgram]
  · simp only [width,program,dif_neg hn,if_neg hn,constantProgram]

theorem instructions_length {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    (instructions x T eps Pprep eta).length=tagFee x T eps Pprep eta := by
  change packetLength (program x T eps Pprep eta)=tagFee x T eps Pprep eta
  by_cases hn : 0<n x
  · by_cases ht : T=0
    · rw [program_of_pos x T eps Pprep eta hn,if_pos ht]
      simp only [packetLength,constantProgram,tagFee,dif_pos hn,if_pos ht,List.length_nil]
    · have hh := (BoundaryMajoranaFreshMedian.confidence_resources x T eps hn Pprep hP eta).2.1
      rw [program_of_pos_nonzero x T eps Pprep eta hn ht]
      simpa only [packetLength,freshProgram,tagFee,dif_pos hn,if_neg ht] using hh
  · rw [program_of_nonpos x T eps Pprep eta hn]
    simp only [packetLength,constantProgram,tagFee,dif_neg hn,List.length_nil]

theorem tagFee_le_fullBudget {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    tagFee x T eps Pprep eta≤fullBudget x T eps Pprep eta := by
  by_cases hn : 0<n x
  · by_cases ht : T=0
    · simp only [tagFee,fullBudget,dif_pos hn,if_pos ht,le_refl]
    · simp only [tagFee,fullBudget,dif_pos hn,if_neg ht]
      exact Nat.mul_le_mul_left _ (BoundaryMajoranaFreshMedian.word_length_le x T eps hn Pprep hP)
  · simp only [tagFee,fullBudget,dif_neg hn,le_refl]

theorem resources {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps Pprep eta).map interpret) ∧
      (instructions x T eps Pprep eta).length=tagFee x T eps Pprep eta ∧
      QueryCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))=tagFee x T eps Pprep eta ∧
      GateCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))≤fullBudget x T eps Pprep eta := by
  have hlen := instructions_length x T eps Pprep eta hP
  have hg : GateCount (reflectionCompile ((instructions x T eps Pprep eta).map interpret))=
      tagFee x T eps Pprep eta := by
    rw [gateCount_reflectionCompile,List.length_map,hlen]
  exact ⟨instructions_legal x T eps Pprep eta hP,hlen,queryCount_reflectionCompile _,hg,
    hg.le.trans (tagFee_le_fullBudget x T eps Pprep eta hP)⟩

theorem inverse_resources {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions x T eps Pprep eta)).map interpret) ∧
      (wordAdjoint (instructions x T eps Pprep eta)).length=tagFee x T eps Pprep eta ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))=
        tagFee x T eps Pprep eta ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))≤
        fullBudget x T eps Pprep eta := by
  have hlen := (wordAdjoint_length (instructions x T eps Pprep eta)).trans
    (instructions_length x T eps Pprep eta hP)
  have hg : GateCount (reflectionCompile ((wordAdjoint (instructions x T eps Pprep eta)).map interpret))=
      tagFee x T eps Pprep eta := by
    rw [gateCount_reflectionCompile,List.length_map,hlen]
  refine ⟨?_,hlen,queryCount_reflectionCompile _,hg,
    hg.le.trans (tagFee_le_fullBudget x T eps Pprep eta hP)⟩
  rw [interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ (instructions_legal x T eps Pprep eta hP)

theorem inverse_matrix {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) (eta : ℚ) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (instructions x T eps Pprep eta))=(matrix (instructions x T eps Pprep eta))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal x T eps Pprep eta hP)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegralAlgorithm
