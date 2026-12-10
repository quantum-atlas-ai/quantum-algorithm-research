import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Qatlib.Concepts.QueryComplexity.Amplification.ParallelCopies
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Fresh executions of one finite known word, on disjoint physical blocks.
The producer only reads the finite word and repetition count. It emits
literal renamed tags, with one all-zero initial state on all L*N wires.
There is no reset, unknown-state cloning, or matrix-valued gate constructor.

The semantic bridge to Frozen ParallelCopies is proved for arbitrary full
tuple vectors. Its existing run_seqCopiesCircuit_piTensorState theorem and
PiTensorState Born laws then give the actual product output and joint event
law. This does not assume an iid law for the physical word. The block
equivalence is proof-side indexing, not an additional executed permutation.
L=0 and N=0 are retained by the same finite equivalence; no scalar phase is
discarded from the state equations.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidFreshWordProduct

open Matrix Qatlib TaylorFiniteInstructions TaylorInstructionEmbedding
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Exact finite block addresses, including the empty product cases. -/
def wireEquiv (L N : ℕ) : Fin L × Fin N ≃ Fin (L*N) := finProdFinEquiv

def blockEmbedding (L N : ℕ) (j : Fin L) : Fin N ↪ Fin (L*N) where
  toFun i := wireEquiv L N (j,i)
  inj' := by
    intro a b hab
    exact (Prod.mk.inj ((wireEquiv L N).injective hab)).2

/-- Physical bits read as an L-tuple of N-bit registers. -/
def blockEquiv (L N : ℕ) : Reg (L*N) ≃ (Fin L → Reg N) where
  toFun z j i := z (wireEquiv L N (j,i))
  invFun ω r := ω ((wireEquiv L N).symm r).1 ((wireEquiv L N).symm r).2
  left_inv z := by
    funext r
    change z (wireEquiv L N ((wireEquiv L N).symm r)) = z r
    rw [Equiv.apply_symm_apply]
  right_inv ω := by
    funext j i
    change ω ((wireEquiv L N).symm (wireEquiv L N (j,i))).1
      ((wireEquiv L N).symm (wireEquiv L N (j,i))).2 = ω j i
    rw [Equiv.symm_apply_apply]

@[simp] theorem blockEquiv_read (L N : ℕ) (z : Reg (L*N)) (j : Fin L) (i : Fin N) :
    blockEquiv L N z j i = z (blockEmbedding L N j i) := rfl

@[simp] theorem blockEquiv_write (L N : ℕ) (ω : Fin L → Reg N)
    (j : Fin L) (i : Fin N) :
    (blockEquiv L N).symm ω (blockEmbedding L N j i) = ω j i := by
  change ω ((wireEquiv L N).symm (wireEquiv L N (j,i))).1
    ((wireEquiv L N).symm (wireEquiv L N (j,i))).2 = ω j i
  rw [Equiv.symm_apply_apply]

def onBlocks {N : ℕ} (L : ℕ) (ids : List (Fin L)) (w : List (Instruction N)) :
    List (Instruction (L*N)) :=
  ids.flatMap (fun j => renameWord (blockEmbedding L N j) w)

/-- The only executing constructor: a list of actual finite instruction tags. -/
def instructions {N : ℕ} (L : ℕ) (w : List (Instruction N)) :
    List (Instruction (L*N)) := onBlocks L (List.finRange L) w

private theorem onBlocks_length {N : ℕ} (L : ℕ) (ids : List (Fin L))
    (w : List (Instruction N)) : (onBlocks L ids w).length = ids.length*w.length := by
  induction ids with
  | nil => simp [onBlocks]
  | cons j ids ih =>
    simp only [onBlocks,List.flatMap_cons,List.length_append,renameWord_length,
      List.length_cons,Nat.succ_mul] at *
    omega

theorem instructions_length {N : ℕ} (L : ℕ) (w : List (Instruction N)) :
    (instructions L w).length = L*w.length := by
  rw [instructions,onBlocks_length,List.length_finRange]

private theorem onBlocks_legal {N : ℕ} (L : ℕ) (ids : List (Fin L))
    (w : List (Instruction N)) (hw : reflectionLegal (w.map interpret)) :
    reflectionLegal ((onBlocks L ids w).map interpret) := by
  induction ids with
  | nil => simp [onBlocks,reflectionLegal]
  | cons j ids ih =>
    simp only [onBlocks,List.flatMap_cons,List.map_append,reflectionLegal_append] at *
    exact ⟨renameWord_legal _ w hw,ih⟩

theorem instructions_resources {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) :
    reflectionLegal ((instructions L w).map interpret) ∧
      (instructions L w).length = L*w.length ∧
      QueryCount (reflectionCompile ((instructions L w).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions L w).map interpret)) = L*w.length := by
  refine ⟨onBlocks_legal L (List.finRange L) w hw,instructions_length L w,
    queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,instructions_length]

theorem instructions_unitary {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) :
    reflectionProgramMatrix ((instructions L w).map interpret) ∈
      Matrix.unitaryGroup (Reg (L*N)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_resources L w hw).1

private theorem encode_ket (L N : ℕ) (ω : Fin L → Reg N) :
    relabelState (blockEquiv L N).symm (Qatlib.Foundations.PureStateMath.Ket ω) = Qatlib.Foundations.PureStateMath.Ket ((blockEquiv L N).symm ω) := by
  funext z
  have he : blockEquiv L N z = ω ↔ z = (blockEquiv L N).symm ω := by
    constructor
    · intro h
      apply (blockEquiv L N).injective
      simpa only [Equiv.apply_symm_apply] using h
    · intro h
      rw [h,Equiv.apply_symm_apply]
  simp only [relabelState,Function.comp_apply,Equiv.symm_symm,Qatlib.Foundations.PureStateMath.Ket,he]

private theorem encode_weighted_sum (L N : ℕ) {I : Type} [Fintype I]
    (c : I → ℂ) (ψ : I → Qatlib.Foundations.PureStateMath.QState (Fin L → Reg N)) :
    relabelState (blockEquiv L N).symm (∑ i, c i • ψ i) =
      ∑ i, c i • relabelState (blockEquiv L N).symm (ψ i) := by
  funext z
  simp only [relabelState,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]

private theorem run_weighted_sum {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
    (O : Matrix H H ℂ) (C : Circuit H) (c : I → ℂ) (ψ : I → Qatlib.Foundations.PureStateMath.QState H) :
    Run O C (∑ i, c i • ψ i) = ∑ i, c i • Run O C (ψ i) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s <;>
      simp only [run_gate,run_query,ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul,ih]

private theorem piTensor_kets {I : Type} [Fintype I] [DecidableEq I]
    {H : Type} [Fintype H] [DecidableEq H] (ω : I → H) :
    PiTensorState (fun j => Qatlib.Foundations.PureStateMath.Ket (ω j)) = Qatlib.Foundations.PureStateMath.Ket ω := by
  funext ν
  by_cases h : ν=ω
  · subst ν
    simp [PiTensorState,Qatlib.Foundations.PureStateMath.Ket]
  · have hn : ∃ j,ν j ≠ ω j := by
      by_contra hn
      apply h
      funext j
      exact not_not.mp (fun hj => hn ⟨j,hj⟩)
    obtain ⟨j,hj⟩ := hn
    simp only [PiTensorState,Qatlib.Foundations.PureStateMath.Ket,if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- Only the j-th tensor factor varies; this is a proof expansion, not a
state preparation or a repetition of the computation on one register. -/
private theorem piTensor_update_kets {I H : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] (j : I) (ω : I → H) (ψ : Qatlib.Foundations.PureStateMath.QState H) :
    PiTensorState (Function.update (fun l => Qatlib.Foundations.PureStateMath.Ket (ω l)) j ψ) =
      ∑ a,ψ a • Qatlib.Foundations.PureStateMath.Ket (Function.update ω j a) := by
  funext ν
  by_cases hc : ∀ l,l ≠ j → ν l=ω l
  · have he (a : H) : ν=Function.update ω j a ↔ ν j=a := by
      constructor
      · intro h
        simpa only [Function.update_self] using congrFun h j
      · intro h
        funext l
        by_cases hl : l=j
        · subst l
          simpa only [Function.update_self] using h
        · simpa only [Function.update_of_ne hl] using hc l hl
    have hp : (∏ l : I,(Function.update (fun l => Qatlib.Foundations.PureStateMath.Ket (ω l)) j ψ) l (ν l)) = ψ (ν j) := by
      rw [Finset.prod_eq_single j]
      · rw [Function.update_self]
      · intro l _ hl
        simp only [Function.update_of_ne hl,Qatlib.Foundations.PureStateMath.Ket,hc l hl,ite_true]
      · exact fun h => (h (Finset.mem_univ j)).elim
    change (∏ l : I,(Function.update (fun l => Qatlib.Foundations.PureStateMath.Ket (ω l)) j ψ) l (ν l)) = _
    rw [hp]
    simp [Qatlib.Foundations.PureStateMath.Ket,he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · push Not at hc
    obtain ⟨l,hl,hn⟩ := hc
    have hp : (∏ k : I,(Function.update (fun k => Qatlib.Foundations.PureStateMath.Ket (ω k)) j ψ) k (ν k))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      simp only [Function.update_of_ne hl,Qatlib.Foundations.PureStateMath.Ket,if_neg hn]
    have he (a : H) : ν ≠ Function.update ω j a := by
      intro h
      apply hn
      simpa only [Function.update_of_ne hl] using congrFun h l
    change (∏ k : I,(Function.update (fun k => Qatlib.Foundations.PureStateMath.Ket (ω k)) j ψ) k (ν k)) = _
    rw [hp]
    simp [Qatlib.Foundations.PureStateMath.Ket,he,Finset.sum_apply,Pi.smul_apply]

private theorem context_extend (L N : ℕ) (j : Fin L) (ω : Fin L → Reg N) (x : Reg N) :
    wireContextExtend (blockEmbedding L N j) ((blockEquiv L N).symm ω) x =
      (blockEquiv L N).symm (Function.update ω j x) := by
  apply (blockEquiv L N).injective
  funext k i
  change wireContextExtend (blockEmbedding L N j) ((blockEquiv L N).symm ω) x
    (blockEmbedding L N k i) = _
  by_cases hk : k=j
  · subst k
    rw [(wire_context_extend N (L*N) (blockEmbedding L N j)
      ((blockEquiv L N).symm ω)).1]
    simp only [Equiv.apply_symm_apply,Function.update_self]
  · have hout : ¬ ∃ a,blockEmbedding L N j a=blockEmbedding L N k i := by
      rintro ⟨a,ha⟩
      have hh := (wireEquiv L N).injective ha
      exact hk (congrArg Prod.fst hh).symm
    rw [(wire_context_extend N (L*N) (blockEmbedding L N j)
      ((blockEquiv L N).symm ω)).2.1 _ _ hout,blockEquiv_write]
    simp only [Equiv.apply_symm_apply,Function.update_of_ne hk]

private theorem context_embed (L N : ℕ) (j : Fin L) (ω : Fin L → Reg N)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    wireContextEmbed (blockEmbedding L N j) ((blockEquiv L N).symm ω) ψ =
      relabelState (blockEquiv L N).symm
        (PiTensorState (Function.update (fun l => Qatlib.Foundations.PureStateMath.Ket (ω l)) j ψ)) := by
  rw [piTensor_update_kets,encode_weighted_sum]
  unfold wireContextEmbed
  apply Finset.sum_congr rfl
  intro a _
  rw [encode_ket,context_extend]

private theorem block_run_ket {N : ℕ} (L : ℕ) (j : Fin L)
    (w : List (Instruction N)) (hw : reflectionLegal (w.map interpret))
    (ω : Fin L → Reg N) :
    Run 1 (reflectionCompile ((renameWord (blockEmbedding L N j) w).map interpret))
      (relabelState (blockEquiv L N).symm (Qatlib.Foundations.PureStateMath.Ket ω)) =
      relabelState (blockEquiv L N).symm
        (Run 1 (FactorCircuit j (reflectionCompile (w.map interpret))) (Qatlib.Foundations.PureStateMath.Ket ω)) := by
  have hc := context_program (blockEmbedding L N j) ((blockEquiv L N).symm ω) w hw
    (Qatlib.Foundations.PureStateMath.Ket (ω j))
  rw [wire_context_ket,context_extend] at hc
  have hu : Function.update ω j (ω j)=ω := Function.update_eq_self j ω
  rw [hu] at hc
  rw [encode_ket]
  rw [← piTensor_kets ω,
    run_factorCircuit_piTensorState j (reflectionCompile (w.map interpret))
      (queryCount_reflectionCompile _) 1 (fun l => Qatlib.Foundations.PureStateMath.Ket (ω l))]
  exact hc.trans (context_embed L N j ω _)

/-- Full-vector bridge, not an estimate inferred from basis-column errors. -/
theorem block_run {N : ℕ} (L : ℕ) (j : Fin L) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin L → Reg N)) :
    Run 1 (reflectionCompile ((renameWord (blockEmbedding L N j) w).map interpret))
      (relabelState (blockEquiv L N).symm ψ) =
      relabelState (blockEquiv L N).symm
        (Run 1 (FactorCircuit j (reflectionCompile (w.map interpret))) ψ) := by
  conv_lhs => arg 3; arg 2; rw [state_ket_expansion ψ]
  rw [encode_weighted_sum,run_weighted_sum]
  simp_rw [block_run_ket L j w hw]
  conv_rhs => arg 2; arg 3; rw [state_ket_expansion ψ]
  rw [run_weighted_sum,encode_weighted_sum]

private theorem onBlocks_run {N : ℕ} (L : ℕ) (ids : List (Fin L))
    (w : List (Instruction N)) (hw : reflectionLegal (w.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin L → Reg N)) :
    Run 1 (reflectionCompile ((onBlocks L ids w).map interpret))
      (relabelState (blockEquiv L N).symm ψ) =
      relabelState (blockEquiv L N).symm
        (Run 1 (ids.flatMap (fun j => FactorCircuit j (reflectionCompile (w.map interpret)))) ψ) := by
  induction ids generalizing ψ with
  | nil => rfl
  | cons j ids ih =>
    simp only [onBlocks,List.flatMap_cons,List.map_append,reflectionCompile_append,run_append] at *
    rw [block_run L j w hw,ih]

theorem instructions_run {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin L → Reg N)) :
    Run 1 (reflectionCompile ((instructions L w).map interpret))
      (relabelState (blockEquiv L N).symm ψ) =
      relabelState (blockEquiv L N).symm
        (Run 1 (SeqCopiesCircuit L (reflectionCompile (w.map interpret))) ψ) :=
  onBlocks_run L (List.finRange L) w hw ψ

noncomputable def singleOutput {N : ℕ} (w : List (Instruction N)) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  Run 1 (reflectionCompile (w.map interpret)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr N))

theorem singleOutput_matrix {N : ℕ} (w : List (Instruction N)) :
    singleOutput w = reflectionProgramMatrix (w.map interpret) *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr N) :=
  run_reflectionCompile _ _

noncomputable def output {N : ℕ} (L : ℕ) (w : List (Instruction N)) : Qatlib.Foundations.PureStateMath.QState (Reg (L*N)) :=
  Run 1 (reflectionCompile ((instructions L w).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (L*N)))

private theorem encode_zero (L N : ℕ) :
    relabelState (blockEquiv L N).symm
      (PiTensorState (fun _ : Fin L => Qatlib.Foundations.PureStateMath.Ket (ZeroStr N))) = Qatlib.Foundations.PureStateMath.Ket (ZeroStr (L*N)) := by
  rw [piTensorState_const_ket,encode_ket]
  apply congrArg Qatlib.Foundations.PureStateMath.Ket
  funext r
  rfl

/-- Actual execution from one complete physical all-zero state. -/
theorem output_product {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) :
    output L w = relabelState (blockEquiv L N).symm
      (PiTensorState (fun _ : Fin L => singleOutput w)) := by
  have h := instructions_run L w hw
    (PiTensorState (fun _ : Fin L => Qatlib.Foundations.PureStateMath.Ket (ZeroStr N)))
  rw [encode_zero,
    run_seqCopiesCircuit_piTensorState L (reflectionCompile (w.map interpret))
      (queryCount_reflectionCompile _) 1 (fun _ => Qatlib.Foundations.PureStateMath.Ket (ZeroStr N))] at h
  exact h

theorem singleOutput_normalized {N : ℕ} (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) : Qatlib.Foundations.PureStateMath.Normalized (singleOutput w) := by
  rw [singleOutput_matrix]
  exact normalized_applyGate (reflectionProgramMatrix_unitary _ hw) (normalized_ket _)

theorem output_normalized {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) : Qatlib.Foundations.PureStateMath.Normalized (output L w) := by
  rw [output_product L w hw]
  exact normalized_relabelState _ (normalized_piTensorState (fun _ => singleOutput_normalized w hw))

theorem output_born {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) (z : Reg (L*N)) :
    BornProb (output L w) z = ∏ j : Fin L,BornProb (singleOutput w) (blockEquiv L N z j) := by
  rw [output_product L w hw,bornProb_relabelState,bornProb_piTensorState]
  rfl

/-- Arbitrary tuple events, including median/majority events, with no
postselection on unmeasured bits in an individual output block. -/
noncomputable def event (L N : ℕ) (S : Finset (Fin L → Reg N)) : Finset (Reg (L*N)) :=
  S.map (blockEquiv L N).symm.toEmbedding

theorem mem_event (L N : ℕ) (S : Finset (Fin L → Reg N)) (z : Reg (L*N)) :
    z ∈ event L N S ↔ blockEquiv L N z ∈ S := by
  constructor
  · intro hz
    obtain ⟨ω,hω,he⟩ := Finset.mem_map.mp hz
    have hh : blockEquiv L N z=ω := by
      rw [← he]
      exact (blockEquiv L N).apply_symm_apply ω
    rwa [hh]
  · intro hz
    exact Finset.mem_map.mpr ⟨blockEquiv L N z,hz,(blockEquiv L N).symm_apply_apply z⟩

theorem output_event {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) (S : Finset (Fin L → Reg N)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output L w) (event L N S) =
      ∑ ω ∈ S,∏ j : Fin L,BornProb (singleOutput w) (ω j) := by
  rw [output_product L w hw]
  change Qatlib.Foundations.PureStateMath.MeasureProb (relabelState (blockEquiv L N).symm
    (PiTensorState (fun _ : Fin L => singleOutput w)))
      (S.map (blockEquiv L N).symm.toEmbedding) = _
  rw [measureProb_relabelState]
  simp only [Qatlib.Foundations.PureStateMath.MeasureProb,bornProb_piTensorState]

/-- In particular, every Cartesian tuple of per-block events has the
product of the genuine one-run Born event probabilities. -/
theorem output_coordinate_events {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) (S : Fin L → Finset (Reg N)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output L w) (event L N (Fintype.piFinset S)) =
      ∏ j : Fin L,Qatlib.Foundations.PureStateMath.MeasureProb (singleOutput w) (S j) := by
  rw [output_event L w hw]
  exact (Finset.prod_univ_sum S (fun (_ : Fin L) (x : Reg N) => BornProb (singleOutput w) x)).symm

end QuantumAlgorithmResearch.DenseHistory.PaidFreshWordProduct
