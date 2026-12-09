import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
import QuantumAlgorithmResearch.DenseHistory.PaidFreshWordProduct
import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.LocalQFTReadout
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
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
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Three finite words, possibly with different physical widths, on disjoint
register windows. The producer is nested binary concatenation of literal
prefix/suffix wire renamings. Its width is exactly N0+(N1+N2), with one
complete all-zero input and no reset or additional preparation oracle.

The prefix action is the existing public TaylorPrefixLift theorem. Only
the arbitrary-width suffix context bridge is supplied here. Frozen Tensor
Born and marginal laws then apply to the actual three-word output. Neither
independence nor a success law is a premise. Register equivalences below
only describe physical addresses; no permutation gate is executed.

The state identities allow arbitrary unnormalized tensor factors, so
scalar phases, including zero-width factors, are retained. All zero-width
cases use the original finite words and the same exact resource ledger.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidThreeWordProduct

open Matrix Qatlib TaylorFiniteInstructions TaylorInstructionEmbedding
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The last n positions after an m-wire spectator block. -/
def suffixEmbedding (m n : ℕ) : Fin n ↪ Fin (m+n) where
  toFun i := Fin.natAdd m i
  inj' := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val hij
    change m+i.val=m+j.val at hh
    omega

def suffixWord {n : ℕ} (m : ℕ) (w : List (Instruction n)) :
    List (Instruction (m+n)) := renameWord (suffixEmbedding m n) w

theorem suffixWord_length {n : ℕ} (m : ℕ) (w : List (Instruction n)) :
    (suffixWord m w).length=w.length := renameWord_length _ _

theorem suffixWord_legal {n : ℕ} (m : ℕ) (w : List (Instruction n))
    (hw : reflectionLegal (w.map interpret)) :
    reflectionLegal ((suffixWord m w).map interpret) := renameWord_legal _ _ hw

private theorem suffix_context_point (m n : ℕ) (a : Reg m) (x : Reg n) :
    wireContextExtend (suffixEmbedding m n)
      ((regAppendEquiv m n).symm (a,ZeroStr n)) x =
        (regAppendEquiv m n).symm (a,x) := by
  apply (regAppendEquiv m n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change wireContextExtend (suffixEmbedding m n)
      ((regAppendEquiv m n).symm (a,ZeroStr n)) x (Fin.castAdd n i)=a i
    have hout : ¬ ∃ j,suffixEmbedding m n j=Fin.castAdd n i := by
      rintro ⟨j,hj⟩
      have hh := congrArg Fin.val hj
      change m+j.val=i.val at hh
      have hi := i.isLt
      omega
    rw [(wire_context_extend n (m+n) (suffixEmbedding m n)
      ((regAppendEquiv m n).symm (a,ZeroStr n))).2.1 _ _ hout]
    exact congrArg (fun p : Reg m × Reg n => p.1 i)
      ((regAppendEquiv m n).apply_symm_apply (a,ZeroStr n))
  · funext i
    change wireContextExtend (suffixEmbedding m n)
      ((regAppendEquiv m n).symm (a,ZeroStr n)) x (suffixEmbedding m n i)=x i
    exact (wire_context_extend n (m+n) (suffixEmbedding m n)
      ((regAppendEquiv m n).symm (a,ZeroStr n))).1 x i

private theorem suffix_context_embed (m n : ℕ) (a : Reg m) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (suffixEmbedding m n)
      ((regAppendEquiv m n).symm (a,ZeroStr n)) ψ =
        relabelState (regAppendEquiv m n).symm (TensorState (Qatlib.Foundations.PureStateMath.Ket a) ψ) := by
  funext z
  obtain ⟨p,rfl⟩ := (regAppendEquiv m n).symm.surjective z
  rcases p with ⟨a',x'⟩
  simp only [wireContextEmbed,suffix_context_point,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,(regAppendEquiv m n).symm.injective.eq_iff,Prod.mk.injEq,
    relabelState,Function.comp_apply,Equiv.symm_symm,Equiv.apply_symm_apply,TensorState]
  by_cases ha : a'=a <;> simp [ha]

private theorem tensor_context_expansion (m n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m))
    (χ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    relabelState (regAppendEquiv m n).symm (TensorState ψ χ) =
      ∑ a : Reg m,ψ a • wireContextEmbed (suffixEmbedding m n)
        ((regAppendEquiv m n).symm (a,ZeroStr n)) χ := by
  funext z
  simp [suffix_context_embed,relabelState,TensorState,Qatlib.Foundations.PureStateMath.Ket,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_ite,ite_mul]

/-- Arbitrary spectator state, without normalization or a cleanliness
premise. The actual suffix word updates only its own tensor factor. -/
theorem suffixWord_run_tensor {n : ℕ} (m : ℕ) (w : List (Instruction n))
    (hw : reflectionLegal (w.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m)) (χ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((suffixWord m w).map interpret))
      (relabelState (regAppendEquiv m n).symm (TensorState ψ χ)) =
      relabelState (regAppendEquiv m n).symm
        (TensorState ψ (Run 1 (reflectionCompile (w.map interpret)) χ)) := by
  rw [tensor_context_expansion,run_reflectionCompile_sum]
  simp_rw [run_reflectionCompile_smul]
  change (∑ a : Reg m,ψ a • Run 1
    (reflectionCompile ((renameWord (suffixEmbedding m n) w).map interpret))
      (wireContextEmbed (suffixEmbedding m n)
        ((regAppendEquiv m n).symm (a,ZeroStr n)) χ)) = _
  have hc (a : Reg m) := context_program (suffixEmbedding m n)
    ((regAppendEquiv m n).symm (a,ZeroStr n)) w hw χ
  simp_rw [hc]
  rw [← tensor_context_expansion]

def pairWord {m n : ℕ} (u : List (Instruction m)) (v : List (Instruction n)) :
    List (Instruction (m+n)) := TaylorPrefixLift.prefixWord n u ++ suffixWord m v

theorem pairWord_length {m n : ℕ} (u : List (Instruction m)) (v : List (Instruction n)) :
    (pairWord u v).length=u.length+v.length := by
  rw [pairWord,List.length_append,TaylorPrefixLift.prefixWord_length,suffixWord_length]

theorem pairWord_legal {m n : ℕ} (u : List (Instruction m)) (v : List (Instruction n))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((pairWord u v).map interpret) := by
  rw [pairWord,List.map_append,reflectionLegal_append]
  exact ⟨(TaylorPrefixLift.prefixWord_resources n u hu).1,suffixWord_legal m v hv⟩

theorem pairWord_run_tensor {m n : ℕ} (u : List (Instruction m)) (v : List (Instruction n))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m)) (χ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((pairWord u v).map interpret))
      (relabelState (regAppendEquiv m n).symm (TensorState ψ χ)) =
      relabelState (regAppendEquiv m n).symm
        (TensorState (Run 1 (reflectionCompile (u.map interpret)) ψ)
          (Run 1 (reflectionCompile (v.map interpret)) χ)) := by
  rw [pairWord,List.map_append,reflectionCompile_append,run_append,
    TaylorPrefixLift.prefixWord_run_tensor n u hu,suffixWord_run_tensor m v hv]

private theorem tensor_zero (m n : ℕ) :
    relabelState (regAppendEquiv m n).symm
      (TensorState (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))) = Qatlib.Foundations.PureStateMath.Ket (ZeroStr (m+n)) := by
  have hz : (regAppendEquiv m n).symm (ZeroStr m,ZeroStr n)=ZeroStr (m+n) := by
    apply (regAppendEquiv m n).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [tensorState_ket_ket,relabelState_ket,hz]

theorem pairWord_output {m n : ℕ} (u : List (Instruction m)) (v : List (Instruction n))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    PaidFreshWordProduct.singleOutput (pairWord u v) =
      relabelState (regAppendEquiv m n).symm
        (TensorState (PaidFreshWordProduct.singleOutput u) (PaidFreshWordProduct.singleOutput v)) := by
  have h := pairWord_run_tensor u v hu hv (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))
  rw [tensor_zero] at h
  exact h

abbrev Logical (N0 N1 N2 : ℕ) := Reg N0 × (Reg N1 × Reg N2)

/-- Both register sums are the existing physical prefix/suffix split. -/
def tripleEquiv (N0 N1 N2 : ℕ) : Reg (N0+(N1+N2)) ≃ Logical N0 N1 N2 :=
  (regAppendEquiv N0 (N1+N2)).trans
    (Equiv.prodCongr (Equiv.refl (Reg N0)) (regAppendEquiv N1 N2))

def read0 (N0 N1 N2 : ℕ) (z : Reg (N0+(N1+N2))) : Reg N0 :=
  (tripleEquiv N0 N1 N2 z).1

def read1 (N0 N1 N2 : ℕ) (z : Reg (N0+(N1+N2))) : Reg N1 :=
  (tripleEquiv N0 N1 N2 z).2.1

def read2 (N0 N1 N2 : ℕ) (z : Reg (N0+(N1+N2))) : Reg N2 :=
  (tripleEquiv N0 N1 N2 z).2.2

def instructions {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2)) :
    List (Instruction (N0+(N1+N2))) := pairWord w0 (pairWord w1 w2)

theorem instructions_resources {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) :
    reflectionLegal ((instructions w0 w1 w2).map interpret) ∧
      (instructions w0 w1 w2).length=w0.length+(w1.length+w2.length) ∧
      QueryCount (reflectionCompile ((instructions w0 w1 w2).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions w0 w1 w2).map interpret))=
        w0.length+(w1.length+w2.length) := by
  have hl : (instructions w0 w1 w2).length=w0.length+(w1.length+w2.length) := by
    simp only [instructions,pairWord_length]
  refine ⟨pairWord_legal w0 (pairWord w1 w2) h0 (pairWord_legal w1 w2 h1 h2),hl,
    queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,hl]

theorem instructions_unitary {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) :
    reflectionProgramMatrix ((instructions w0 w1 w2).map interpret) ∈
      Matrix.unitaryGroup (Reg (N0+(N1+N2))) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_resources w0 w1 w2 h0 h1 h2).1

noncomputable def output {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (N0+(N1+N2))) := PaidFreshWordProduct.singleOutput (instructions w0 w1 w2)

/-- The three real single-run outputs, including every work bit of each
word, not just a compressed data or counter state. -/
theorem output_product {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) :
    output w0 w1 w2 = relabelState (tripleEquiv N0 N1 N2).symm
      (TensorState (PaidFreshWordProduct.singleOutput w0)
        (TensorState (PaidFreshWordProduct.singleOutput w1) (PaidFreshWordProduct.singleOutput w2))) := by
  have h := pairWord_output w0 (pairWord w1 w2) h0 (pairWord_legal w1 w2 h1 h2)
  rw [pairWord_output w1 w2 h1 h2] at h
  exact h

theorem output_normalized {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) : Qatlib.Foundations.PureStateMath.Normalized (output w0 w1 w2) :=
  PaidFreshWordProduct.singleOutput_normalized _ (instructions_resources w0 w1 w2 h0 h1 h2).1

/-- A proof-side event specified by the three complete physical-block
readers, without postselection on a block's unmeasured coordinates. -/
noncomputable def event (N0 N1 N2 : ℕ) (S : Finset (Logical N0 N1 N2)) :
    Finset (Reg (N0+(N1+N2))) := S.map (tripleEquiv N0 N1 N2).symm.toEmbedding

theorem mem_event (N0 N1 N2 : ℕ) (S : Finset (Logical N0 N1 N2))
    (z : Reg (N0+(N1+N2))) : z ∈ event N0 N1 N2 S ↔ tripleEquiv N0 N1 N2 z ∈ S := by
  constructor
  · intro hz
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hz
    have hh : tripleEquiv N0 N1 N2 z=u := by
      rw [← he]
      exact (tripleEquiv N0 N1 N2).apply_symm_apply u
    rwa [hh]
  · intro hz
    exact Finset.mem_map.mpr ⟨tripleEquiv N0 N1 N2 z,hz,
      (tripleEquiv N0 N1 N2).symm_apply_apply z⟩

theorem event_marginal0 (N0 N1 N2 : ℕ) (S0 : Finset (Reg N0)) :
    event N0 N1 N2 (S0 ×ˢ (Finset.univ ×ˢ Finset.univ)) =
      Finset.univ.filter (fun z => read0 N0 N1 N2 z ∈ S0) := by
  ext z
  simp [mem_event,read0]

theorem event_marginal1 (N0 N1 N2 : ℕ) (S1 : Finset (Reg N1)) :
    event N0 N1 N2 (Finset.univ ×ˢ (S1 ×ˢ Finset.univ)) =
      Finset.univ.filter (fun z => read1 N0 N1 N2 z ∈ S1) := by
  ext z
  simp [mem_event,read1]

theorem event_marginal2 (N0 N1 N2 : ℕ) (S2 : Finset (Reg N2)) :
    event N0 N1 N2 (Finset.univ ×ˢ (Finset.univ ×ˢ S2)) =
      Finset.univ.filter (fun z => read2 N0 N1 N2 z ∈ S2) := by
  ext z
  simp [mem_event,read2]

theorem output_event {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) (S : Finset (Logical N0 N1 N2)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output w0 w1 w2) (event N0 N1 N2 S) =
      ∑ u ∈ S,BornProb (PaidFreshWordProduct.singleOutput w0) u.1 *
        (BornProb (PaidFreshWordProduct.singleOutput w1) u.2.1 *
          BornProb (PaidFreshWordProduct.singleOutput w2) u.2.2) := by
  rw [output_product w0 w1 w2 h0 h1 h2]
  change Qatlib.Foundations.PureStateMath.MeasureProb (relabelState (tripleEquiv N0 N1 N2).symm
    (TensorState (PaidFreshWordProduct.singleOutput w0)
      (TensorState (PaidFreshWordProduct.singleOutput w1) (PaidFreshWordProduct.singleOutput w2))))
        (S.map (tripleEquiv N0 N1 N2).symm.toEmbedding) = _
  rw [measureProb_relabelState]
  apply Finset.sum_congr rfl
  intro u _
  rw [bornProb_tensorState,bornProb_tensorState]

theorem output_cartesian {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret))
    (S0 : Finset (Reg N0)) (S1 : Finset (Reg N1)) (S2 : Finset (Reg N2)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output w0 w1 w2) (event N0 N1 N2 (S0 ×ˢ (S1 ×ˢ S2))) =
      Qatlib.Foundations.PureStateMath.MeasureProb (PaidFreshWordProduct.singleOutput w0) S0 *
        (Qatlib.Foundations.PureStateMath.MeasureProb (PaidFreshWordProduct.singleOutput w1) S1 *
          Qatlib.Foundations.PureStateMath.MeasureProb (PaidFreshWordProduct.singleOutput w2) S2) := by
  rw [output_product w0 w1 w2 h0 h1 h2]
  change Qatlib.Foundations.PureStateMath.MeasureProb (relabelState (tripleEquiv N0 N1 N2).symm
    (TensorState (PaidFreshWordProduct.singleOutput w0)
      (TensorState (PaidFreshWordProduct.singleOutput w1) (PaidFreshWordProduct.singleOutput w2))))
        ((S0 ×ˢ (S1 ×ˢ S2)).map (tripleEquiv N0 N1 N2).symm.toEmbedding) = _
  rw [measureProb_relabelState,measureProb_tensorState_prod,measureProb_tensorState_prod]

theorem output_marginal0 {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) (S0 : Finset (Reg N0)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output w0 w1 w2) (event N0 N1 N2 (S0 ×ˢ (Finset.univ ×ˢ Finset.univ))) =
      Qatlib.Foundations.PureStateMath.MeasureProb (PaidFreshWordProduct.singleOutput w0) S0 := by
  rw [output_cartesian w0 w1 w2 h0 h1 h2,
    measureProb_univ (PaidFreshWordProduct.singleOutput_normalized w1 h1),
    measureProb_univ (PaidFreshWordProduct.singleOutput_normalized w2 h2),mul_one,mul_one]

theorem output_marginal1 {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) (S1 : Finset (Reg N1)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output w0 w1 w2) (event N0 N1 N2 (Finset.univ ×ˢ (S1 ×ˢ Finset.univ))) =
      Qatlib.Foundations.PureStateMath.MeasureProb (PaidFreshWordProduct.singleOutput w1) S1 := by
  rw [output_cartesian w0 w1 w2 h0 h1 h2,
    measureProb_univ (PaidFreshWordProduct.singleOutput_normalized w0 h0),
    measureProb_univ (PaidFreshWordProduct.singleOutput_normalized w2 h2),mul_one,one_mul]

theorem output_marginal2 {N0 N1 N2 : ℕ} (w0 : List (Instruction N0))
    (w1 : List (Instruction N1)) (w2 : List (Instruction N2))
    (h0 : reflectionLegal (w0.map interpret)) (h1 : reflectionLegal (w1.map interpret))
    (h2 : reflectionLegal (w2.map interpret)) (S2 : Finset (Reg N2)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output w0 w1 w2) (event N0 N1 N2 (Finset.univ ×ˢ (Finset.univ ×ˢ S2))) =
      Qatlib.Foundations.PureStateMath.MeasureProb (PaidFreshWordProduct.singleOutput w2) S2 := by
  rw [output_cartesian w0 w1 w2 h0 h1 h2,
    measureProb_univ (PaidFreshWordProduct.singleOutput_normalized w0 h0),
    measureProb_univ (PaidFreshWordProduct.singleOutput_normalized w1 h1),one_mul,one_mul]

end QuantumAlgorithmResearch.DenseHistory.PaidThreeWordProduct
