import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCleanupLayout
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! The same paid source count/scan/adjoint followed by the actual copy/scanner
on its actual label addresses. All approximate failure rows are retained. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPartialCleanup
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanCountFrame RegisteredScanCleanupLayout GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

variable {m c p R J : ℕ}

def word (g : GrandDAGBlock m (Fin (slots p*c))) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) : List FiniteGateCode :=
  RegisteredScanCountWord.word g b hb++GrandDAGWord.code image pre
    (wires g b hb hcap pre.nodes (block image pre).nodes)

noncomputable def inputColumns (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J) (b : ℕ) (hb : 0 < b) :=
  CountTree.Cleanup.appendZero (RegisteredScanCountFrame.width g b hb)
    (Fresh m pre.nodes (block image pre).nodes)*RegisteredScanCountWord.inputColumns g b hb

noncomputable def finiteOutput (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J) (b : ℕ) (hb : 0 < b)
    (hcap : R+J=p+1) :=
  finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes)
    (GrandDAGWord.code image pre (wires g b hb hcap pre.nodes (block image pre).nodes))*
      CountTree.Cleanup.appendZero (RegisteredScanCountFrame.width g b hb)
        (Fresh m pre.nodes (block image pre).nodes)*RegisteredScanCountWord.idealOutput g b hb

theorem resources (g : GrandDAGBlock m (Fin (slots p*c))) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    let L := Width g b hb pre.nodes (block image pre).nodes
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    finiteWordLegal L (word g image pre b hb hcap)=true ∧
    QueryCount (finiteCodeCircuit L (word g image pre b hb hcap))=0 ∧
    GateCount (finiteCodeCircuit L (word g image pre b hb hcap))=(word g image pre b hb hcap).length ∧
    (word g image pre b hb hcap).length=2*(countLoad g b hb).length+
      (RegisteredScanDepth.treeWord c p b hb).length+(GrandDAGWord.code image pre e).length ∧
    (GrandDAGWord.code image pre e).length ≤ 30*(pre.nodes+(block image pre).nodes)+2*m+J := by
  dsimp only
  have ht := RegisteredScanCountWord.word_resources g b hb
  have he := RegisteredTree.word_legal (k:=Fresh m pre.nodes (block image pre).nodes)
    (RegisteredScanCountWord.word g b hb) ht.1
  have hc := GrandDAGWord.resources image pre (wires g b hb hcap pre.nodes (block image pre).nodes)
  refine ⟨?_,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_,hc.2.2.2⟩
  · simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨he,hc.1⟩
  · rw [word,List.length_append,ht.2.2.2]

theorem gate_bound (g : GrandDAGBlock m (Fin (slots p*c))) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    GateCount (finiteCodeCircuit (Width g b hb pre.nodes (block image pre).nodes)
      (word g image pre b hb hcap)) ≤
      2*(30*g.nodes+slots p*c)+(p+1)*RegisteredScanDepth.stageGateBound c p b+2*p+
        (30*(pre.nodes+(block image pre).nodes)+2*m+J) := by
  rw [(finiteCodeCircuit_counts _ _).2]
  have ht := RegisteredScanCountWord.word_gate_bound g b hb
  rw [(finiteCodeCircuit_counts _ _).2] at ht
  have hr := resources g image pre b hb hcap
  rw [word,List.length_append]
  exact Nat.add_le_add ht hr.2.2.2.2

theorem encoded_error_factor (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (n b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    let L := Width g b hb pre.nodes (block image pre).nodes
    let C := finiteCodeWordMatrix L
      (GrandDAGWord.code image pre (wires g b hb hcap pre.nodes (block image pre).nodes))
    let A := CountTree.Cleanup.appendZero (RegisteredScanCountFrame.width g b hb)
      (Fresh m pre.nodes (block image pre).nodes)
    finiteCodeWordMatrix L (word g image pre b hb hcap)*
        (inputColumns g image pre b hb*CountTree.stateColumns m n)-
      finiteOutput g image pre b hb hcap*CountTree.stateColumns m n=
      C*A*(finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb) (RegisteredScanCountWord.word g b hb)*
        (RegisteredScanCountWord.inputColumns g b hb*CountTree.stateColumns m n)-
          RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns m n) := by
  dsimp only
  have hA := CountTree.Cleanup.append_zero_word (RegisteredScanCountFrame.width g b hb)
    (Fresh m pre.nodes (block image pre).nodes) (RegisteredScanCountWord.word g b hb)
    (RegisteredScanCountWord.word_resources g b hb).1
  rw [word,finiteWordMatrix_append,inputColumns,finiteOutput]
  simp only [Matrix.mul_sub,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (finiteCodeWordMatrix _ (RegisteredScanCountWord.word g b hb)) _ _,hA]
  simp only [Matrix.mul_assoc]

theorem encoded_reference_error {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (g : GrandDAGBlock m (Fin (slots p*c))) (image : GrandDAGBlock (m+R) (Fin m))
    (pre : Preimage m R J) (n b : ℕ) (hN : n ≤ 2^m) (hb : 0 < b) (hb2 : 2 ≤ b)
    (hcap : R+J=p+1) :
    ‖((finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes) (word g image pre b hb hcap)*
        (inputColumns g image pre b hb*CountTree.stateColumns m n)-
      finiteOutput g image pre b hb hcap*CountTree.stateColumns m n) ⊗ₖ
        (1 : Matrix Ref Ref ℂ))‖ ≤ 12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  let C := finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes)
    (GrandDAGWord.code image pre (wires g b hb hcap pre.nodes (block image pre).nodes))
  let A := CountTree.Cleanup.appendZero (RegisteredScanCountFrame.width g b hb)
    (Fresh m pre.nodes (block image pre).nodes)
  have hC : C.conjTranspose*C=1 := by
    simpa only [C,Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp
        (GrandDAGWord.unitary image pre (wires g b hb hcap pre.nodes (block image pre).nodes))
  have hCA : (C*A).conjTranspose*(C*A)=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc C.conjTranspose,hC,Matrix.one_mul]
    exact CountTree.Cleanup.append_zero_gram _ _
  have hI : ‖(1 : Matrix Ref Ref ℂ)‖ ≤ 1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff'];simp
  have hn : ‖(C*A) ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ ≤ 1 :=
    (l2_norm_kronecker_le _ _).trans
      ((mul_le_mul (isometry_norm_le hCA) hI (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1))
  rw [encoded_error_factor]
  rw [← Matrix.one_mul (1 : Matrix Ref Ref ℂ),Matrix.mul_kronecker_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hn).trans
      (RegisteredScanCountWord.encoded_reference_error g n b hN hb hb2))

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPartialCleanup
