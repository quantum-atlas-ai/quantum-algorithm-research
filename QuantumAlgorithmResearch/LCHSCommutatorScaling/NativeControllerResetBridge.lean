import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetTree
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeResetSemantics
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! The same actual reset histories are matched with the old observed reset
instrument, including its conditional-X ledger. The leaf equivalence is fixed
before every store and operator. No rank-one reset calculation is repeated.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ResetBridge
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

theorem conj_comp_apply {D : ℕ} (A C X : Operator D) :
    conjBranch A (conjBranch C X)=conjBranch (A*C) X := by
  simpa only [LinearMap.comp_apply] using
    congrArg (fun f : Operator D →ₗ[ℂ] Operator D => f X) (conjBranch_comp A C)

theorem one_wire (n : ℕ) (S : Store) (wire : Fin (localPhysicalQubits n))
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    ResetTree.oneQuantum n S wire.val X bit=
      if bit then conjBranch (wireResetX (localPhysicalQubits n) wire)
        (conjBranch (Projector (Finset.univ.filter fun x =>
          wireResetLabel (localPhysicalQubits n) wire x=boolEquivFin2 bit)) X)
      else conjBranch (Projector (Finset.univ.filter fun x =>
        wireResetLabel (localPhysicalQubits n) wire x=boolEquivFin2 bit)) X := by
  have hargs : ResetTree.argumentsAt S wire.val 0=wire.val.bits := by
    simp [ResetTree.argumentsAt]
  simp only [ResetTree.oneQuantum,reset_projector n wire.val wire.isLt bit,
    reset_known_x n wire.val wire.isLt (ResetTree.argumentsAt S wire.val) hargs]

/-- A consecutive finite list of actual physical wire addresses, with no
matrix-valued or decoded input supplied to the controller. -/
theorem quantum_ofFn (n : ℕ) (S : Store) (k : ℕ) :
    ∀ (f : Fin k → Fin (localPhysicalQubits n))
      (b : Reg (localPhysicalQubits n)) (j : ℕ)
      (X : Operator (HybridController.Dimension n)),
    (∀ i,(f i).val=j+i.val) →
    ResetTree.quantum n S j X (List.ofFn (fun i => b (f i)))=
      conjBranch (NativeResetSemantics.resetPathLeaf (localPhysicalQubits n)
        (List.ofFn f) b).operator X := by
  induction k with
  | zero =>
    intro f b j X _
    simp [List.ofFn_zero,ResetTree.quantum,NativeResetSemantics.resetPathLeaf]
  | succ k ih =>
    intro f b j X hindex
    have hhead : (f 0).val=j := by simpa only [Fin.val_zero,Nat.add_zero] using hindex 0
    have htail : ∀ i : Fin k,(f i.succ).val=(j+1)+i.val := by
      intro i
      have he := hindex i.succ
      simp only [Fin.val_succ] at he
      omega
    have ht := ih (fun i => f i.succ) b (j+1)
      (ResetTree.oneQuantum n S j X (b (f 0))) htail
    rw [List.ofFn_succ,List.ofFn_succ,ResetTree.quantum,ht]
    have hone := one_wire n S (f 0) X (b (f 0))
    rw [hhead] at hone
    rw [hone]
    cases hb : b (f 0) with
    | false =>
      simp only [NativeResetSemantics.resetPathLeaf,hb,Bool.false_eq_true,if_false,
        Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]
      exact conj_comp_apply _ _ _
    | true =>
      simp only [NativeResetSemantics.resetPathLeaf,hb,if_true,Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]
      rw [conj_comp_apply,conj_comp_apply]
      norm_num [boolEquivFin2]

theorem quantum_full (n : ℕ) (S : Store) (X : Operator (HybridController.Dimension n))
    (b : Reg (localPhysicalQubits n)) :
    ResetTree.quantum n S 0 X (List.ofFn b)=
      conjBranch (NativeResetSemantics.resetPathLeaf (localPhysicalQubits n)
        (List.ofFn id) b).operator X := by
  simpa only [id_eq,Nat.zero_add] using quantum_ofFn n S (localPhysicalQubits n)
    id b 0 X (fun _ => by simp only [id_eq,Nat.zero_add])

theorem map_count_true {A : Type} (xs : List A) (f : A → Bool) :
    (xs.map f).count true=(xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

theorem ones_ofFn (m : ℕ) (b : Reg m) :
    ResetTree.ones (List.ofFn b)=((List.ofFn id : List (Fin m)).filter b).length := by
  rw [ResetTree.ones_eq_count]
  simpa only [List.map_ofFn,Function.comp_def,id_eq] using
    map_count_true (List.ofFn (id : Fin m → Fin m)) b

/-- The old reset leaf is chosen once for the complete family of incoming
operators, including zero and nonpositive operators. The gate and measurement
metadata refer to this SAME leaf, not to a separately chosen scalar witness. -/
theorem full_semantics (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (S : Store) (b : Reg (localPhysicalQubits n))
      (X : Operator (HybridController.Dimension n)),
    let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)
    ResetTree.quantum n S 0 X (List.ofFn b)=
        (wireResetInstrument (localPhysicalQubits n)).branch (e b) X ∧
    ResetTree.ones (List.ofFn b)=leaf.gates ∧
    (List.ofFn b).length=leaf.measurements ∧
    (List.ofFn b).map (fun bit => (2,if bit then 1 else 0))=leaf.outcomes ∧
    leaf.queries=0 ∧ leaf.accepted=true := by
  obtain ⟨e,he⟩ := NativeResetSemantics.wire_reset_path_encoding (localPhysicalQubits n)
  refine ⟨e,?_⟩
  intro S b X
  obtain ⟨hleaf,ha,hq,hm,hg,ho⟩ := he b
  dsimp only
  refine ⟨?_,?_,?_,?_,hq,ha⟩
  · rw [quantum_full]
    change _=conjBranch
      (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).operator X
    rw [hleaf]
  · exact (ones_ofFn (localPhysicalQubits n) b).trans hg.symm
  · simpa only [List.length_ofFn] using hm.symm
  · simpa only [List.map_ofFn,Function.comp_def] using ho.symm

theorem history_ofFn_mem (m : ℕ) (b : Reg m) : List.ofFn b ∈ SamplerTree.histories m := by
  induction m with
  | zero => simp [SamplerTree.histories]
  | succ m ih =>
    rw [List.ofFn_succ]
    simp only [SamplerTree.histories,List.mem_flatMap,List.mem_map]
    refine ⟨b 0,?_,List.ofFn (fun i => b i.succ),ih (fun i => b i.succ),rfl⟩
    cases b 0 <;> simp

/-- The same old observed leaf describes the actual native path, its complete
physical operator, and its gate/measurement ledger. The final classical frame
retains every protected incoming tape and really clears the two reset ports. -/
structure ObservedGood (n : ℕ) (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (v : Local) (S : Store) (width : ℕ) (X : Operator (HybridController.Dimension n))
    (b : Reg (localPhysicalQubits n)) (path : ResetTree.Leaf n) : Prop where
  last_eq : path.receipt.last=
    ⟨NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig .maskInitialize (ResetTree.finalLocal v) (ResetTree.clearedStore S)),
      (wireResetInstrument (localPhysicalQubits n)).branch (e b) X,.running⟩
  public_eq : path.receipt.charge.public=
    ⟨0,0,0,(observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).gates,
      (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).measurements⟩
  outcomes_eq : ResetTree.outcomes path.receipt.events=List.ofFn b
  observed_outcomes : (ResetTree.outcomes path.receipt.events).map
      (fun bit => (2,if bit then 1 else 0))=
    (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).outcomes
  elapsed_le : path.elapsed ≤ ResetTree.budget (localPhysicalQubits n) width (localPhysicalQubits n)
  classical_le : path.receipt.charge.classical ≤
    ResetTree.budget (localPhysicalQubits n) width (localPhysicalQubits n)

/-- The actual full reset loop, using the original reset instrument's fixed
leaf index BEFORE every incoming operator. The continuation formula is the
same true run as in ResetTree.execution, with each path's own elapsed fuel.
No leaf, zero operator, conditional-X cost or protected tape is erased. -/
theorem execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store) (input : Bits)
      (X : Operator (HybridController.Dimension n)),
    S .resetCount=input → S (.operand 0)=[] → S .counterTemporary=[] →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=localPhysicalQubits n →
    ∃ paths : Bits → ResetTree.Leaf n,
      (∀ b : Reg (localPhysicalQubits n),
        ObservedGood n e v S input.length X b (paths (List.ofFn b))) ∧
      ∀ fuel : ℕ,ResetTree.budget (localPhysicalQubits n) input.length (localPhysicalQubits n) ≤ fuel →
      HybridController.run lowered B fuel
          (samplerConfig (.decrement .resetCount .borrow) v S X)=
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed)
            (paths bits).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  obtain ⟨e,hsemantics⟩ := full_semantics n
  refine ⟨e,?_⟩
  intro B v S input X hb ha ht hk
  obtain ⟨paths,hgood,hcontinue⟩ := ResetTree.execution B (localPhysicalQubits n)
    0 v S input X hb ha ht hk (by omega)
  refine ⟨paths,?_,hcontinue⟩
  intro b
  have hg := hgood (List.ofFn b) (history_ofFn_mem (localPhysicalQubits n) b)
  obtain ⟨hQ,hG,hM,hOut,_hq,_hAccepted⟩ := hsemantics S b X
  constructor
  · rw [hg.last_eq]
    change samplerConfig .maskInitialize (ResetTree.finalLocal v) (ResetTree.clearedStore S)
        (ResetTree.quantum n S 0 X (List.ofFn b))=_
    rw [hQ]
    rfl
  · rw [hg.public_eq,hG,hM]
  · exact hg.outcomes_eq
  · rw [hg.outcomes_eq]
    exact hOut
  · exact hg.elapsed_le
  · exact hg.classical_le

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ResetBridge
