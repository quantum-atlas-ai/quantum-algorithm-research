import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeEntry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodePhase
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFT
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamily
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalFrequencyRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrix
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The same actual rectangular new-node J word and its unequal literal ports. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalNewNodeEntryProgram q1NodalNewNodeEntryFullProgram
  q1NodalNewNodeEntryResult q1NodalDirectEntryPrefix q1FrequencyRitzPrefix
  q1FrequencyRitzPrefix0 q1CosWordProgram

private theorem xa_lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro x y h
  have hf := (bitVecEquiv m).injective (Fin.ext h)
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private theorem xa_pad (n : ℕ) (k : Fin (2^n)) :
    booleanWordEncode (n+1) k.val = Fin.snoc (booleanWordLSBFromNat n k.val) false := by
  apply xa_lsb_injective (n+1)
  have hs := (boolean_word_lsb_from_nat_and_castSucc n k.val
    (Fin.snoc (booleanWordLSBFromNat n k.val) false)).2.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ite_false, zero_mul,
    add_zero] at hs
  have hw := (boolean_word_lsb_from_nat_and_castSucc n k.val (fun _ => false)).1
  rw [Nat.mod_eq_of_lt k.isLt] at hw
  rw [hs, hw, boolean_word_encode_value, Nat.mod_eq_of_lt]
  have h : 2^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
  exact k.isLt.trans h

private theorem xa_pad_low (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val<n) :
    booleanWordEncode w k.val i = booleanWordLSBFromNat n k.val ⟨i.val,hi⟩ := by
  subst w
  rw [xa_pad]
  have he : i=(⟨i.val,hi⟩ : Fin n).castSucc := Fin.ext rfl
  simpa only [Fin.snoc_castSucc] using
    congrArg (Fin.snoc (booleanWordLSBFromNat n k.val) false : Reg (n+1)) he

private theorem xa_pad_high (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val=n) : booleanWordEncode w k.val i=false := by
  subst w
  rw [xa_pad]
  have he : i=Fin.last n := Fin.ext hi
  rw [he,Fin.snoc_last]

private def xaRaw (n : ℕ) (k : Fin (2^n) × Fin (2^n)) : Reg (2*(2^n).size) :=
  booleanWordAdderInput (2^n).size (booleanWordEncode (2^n).size k.1.val)
    (booleanWordEncode (2^n).size k.2.val)

private def xaInput (n p : ℕ) (a : Q1AliasCoords (2^n)) :
    Reg (q1NodalNewNodeAccessWidth n p) :=
  q1ComputedMeanInput (q1NodalNewNodeAccessProgram n p)
    (q1TailInput (2*(2^n).size) (xaRaw n a.2) (q1FormedEntryBits (0,0) a.1))

private theorem xa_alias_first (n : ℕ) (a : Q1AliasCoords (2^n)) (i : Fin (n+1)) :
    q1NodalQFTAliasWord n a (Fin.castAdd (n+1) i) =
      (Fin.snoc (booleanWordLSBFromNat n a.2.1.val) (decide (a.1.1.val=1)) : Reg (n+1)) i := by
  change ((q1NodalQFTSplit n) (q1NodalQFTAliasWord n a)).1 i = _
  rw [q1NodalQFTAliasWord, Equiv.apply_symm_apply]

private theorem xa_alias_second (n : ℕ) (a : Q1AliasCoords (2^n)) (i : Fin (n+1)) :
    q1NodalQFTAliasWord n a (Fin.natAdd (n+1) i) =
      (Fin.snoc (booleanWordLSBFromNat n a.2.2.val) (decide (a.1.2.val=1)) : Reg (n+1)) i := by
  change ((q1NodalQFTSplit n) (q1NodalQFTAliasWord n a)).2 i = _
  rw [q1NodalQFTAliasWord, Equiv.apply_symm_apply]

private theorem xa_selected (n p : ℕ) (a : Q1AliasCoords (2^n))
    (i : Fin (q1NodalQFTWidth n)) :
    xaInput n p a (q1NodalNewNodeAccessFineWires n p i) = q1NodalQFTAliasWord n a i := by
  have hs : (2^n).size=n+1 := Nat.size_pow
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [xa_alias_first]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp (disch := omega) [xaInput, q1NodalNewNodeAccessFineWires, q1ComputedMeanInput,
        q1TailInput, q1FormedEntryBits, Fin.ext_iff]
    · have hk := k.isLt
      have hne : k.val≠n := by omega
      have hne' : k.val≠2*n+1 := by omega
      have hin : k.val<2*(2^n).size+4 := by omega
      have hraw : k.val<2*(2^n).size := by omega
      have hw : k.val<(2^n).size := by omega
      simp [xaInput,xaRaw,q1NodalNewNodeAccessFineWires,q1ComputedMeanInput,q1TailInput,
        booleanWordAdderInput,hne,hne',hin,hraw,hw]
      exact xa_pad_low n _ hs _ _ hk
  · rw [xa_alias_second]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have he : n+1+n=2*n+1 := by omega
      have hn : 2*n+1≠n := by omega
      simp (disch := omega) [xaInput,q1NodalNewNodeAccessFineWires,q1ComputedMeanInput,
        q1TailInput,q1FormedEntryBits,Fin.ext_iff,he,hn]
    · have hk := k.isLt
      have hne : k.val+(n+1)≠n := by omega
      have hne' : k.val+(n+1)≠2*n+1 := by omega
      have hin : k.val+(n+1)<2*(2^n).size+4 := by omega
      have hraw : k.val+(n+1)<2*(2^n).size := by omega
      have hw : ¬k.val+(n+1)<(2^n).size := by omega
      have hd : k.val+(n+1)-(2^n).size=k.val := by omega
      simp [xaInput,xaRaw,q1NodalNewNodeAccessFineWires,q1ComputedMeanInput,q1TailInput,
        booleanWordAdderInput,hne,hne',hin,hraw,hw,hd]
      exact xa_pad_low n _ hs _ _ hk

private theorem xa_outside (n p : ℕ) (a : Q1AliasCoords (2^n))
    (j : Fin (q1NodalNewNodeAccessWidth n p))
    (hj : ¬ ∃ i, q1NodalNewNodeAccessFineWires n p i=j) : xaInput n p a j=false := by
  have hfirst : ¬j.val<n := by
    intro hv
    apply hj
    refine ⟨⟨j.val,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simp [q1NodalNewNodeAccessFineWires, show j.val≠n by omega, show j.val≠2*n+1 by omega]
  have hsecond : ¬(n+1≤j.val ∧ j.val<2*n+1) := by
    intro hv
    apply hj
    refine ⟨⟨j.val,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simp [q1NodalNewNodeAccessFineWires, show j.val≠n by omega, show j.val≠2*n+1 by omega]
  have halias1 : j.val ≠ 2*(2^n).size+2 := by
    intro hv
    apply hj
    refine ⟨⟨n,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simpa [q1NodalNewNodeAccessFineWires] using hv.symm
  have halias2 : j.val ≠ 2*(2^n).size+3 := by
    intro hv
    apply hj
    refine ⟨⟨2*n+1,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simpa [q1NodalNewNodeAccessFineWires, show 2*n+1≠n by omega] using hv.symm
  rw [Nat.size_pow] at halias1 halias2
  have hs : (2^n).size=n+1 := Nat.size_pow
  by_cases h0 : j.val=n
  · have hin : n<2*(2^n).size+4 := by omega
    have hraw : n<2*(2^n).size := by omega
    have hw : n<(2^n).size := by omega
    simp only [xaInput,xaRaw,q1ComputedMeanInput,q1TailInput,booleanWordAdderInput,h0,
      dif_pos hin,dif_pos hraw,dif_pos hw]
    exact xa_pad_high n _ hs _ _ rfl
  by_cases h1 : j.val=2*n+1
  · have hin : 2*n+1<2*(2^n).size+4 := by omega
    have hraw : 2*n+1<2*(2^n).size := by omega
    have hw : ¬2*n+1<(2^n).size := by omega
    have hd : 2*n+1-(2^n).size=n := by omega
    simp only [xaInput,xaRaw,q1ComputedMeanInput,q1TailInput,booleanWordAdderInput,h1,
      dif_pos hin,dif_pos hraw,dif_neg hw,hd]
    exact xa_pad_high n _ hs _ _ rfl
  by_cases h2 : j.val=2*(n+1)
  · simp (disch := omega) [xaInput,q1ComputedMeanInput,q1TailInput,
      Nat.size_pow,q1FormedEntryBits,h2]
  by_cases h3 : j.val=2*(n+1)+1
  · simp (disch := omega) [xaInput,q1ComputedMeanInput,q1TailInput,
      Nat.size_pow,q1FormedEntryBits,h3]
  have hout : ¬j.val<2*(n+1)+4 := by omega
  simp [xaInput,q1ComputedMeanInput,Nat.size_pow,hout]

private theorem xa_input_word (n p : ℕ) (a : Q1AliasCoords (2^n)) :
    xaInput n p a = wireContextExtend (q1NodalNewNodeAccessFineWires n p)
      (fun _ => false) (q1NodalQFTAliasWord n a) := by
  funext j
  by_cases hj : ∃ i, q1NodalNewNodeAccessFineWires n p i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [(wire_context_extend _ _ _ _).1]
    exact xa_selected n p a i
  · rw [(wire_context_extend _ _ _ _).2.1 _ _ hj]
    exact xa_outside n p a j hj

private abbrev xaTailE (M m : ℕ) (p : BooleanDAGWord (M+4) m) := q1TailMatrixLabelInject M m p
private def xaTailB (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :=
  q1ComputedMeanInput p (q1TailInput M s (fun _ => false))
private theorem xa_tail_at (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M)
    (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) ((xaTailE M m p) j) = q1FormedEntryBits i k j := by
  change (if hj : M+j.val < M+4 then q1TailInput M s (q1FormedEntryBits i k) ⟨M+j.val,hj⟩ else false) = _
  have hj := j.isLt
  have hn : ¬M+j.val < M := by omega
  simp (disch := omega) [q1TailInput,hn]
private theorem xa_tail_input (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) (i k : Fin 2 × Fin 2) :
    q1EntryLabelInput (xaTailE M m p) (xaTailB M m p s) i k = q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) := by
  funext j
  by_cases hj : ∃ t, (xaTailE M m p) t=j
  · obtain ⟨t,rfl⟩ := hj
    rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).1,xa_tail_at]
  · rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).2.1 _ j hj]
    by_cases hm : j.val < M+4
    · have hb : j.val < M := by
        by_contra hn
        let t : Fin 4 := ⟨j.val-M,by omega⟩
        apply hj
        refine ⟨t,?_⟩
        apply Fin.ext
        change M+(j.val-M)=j.val
        omega
      simp [xaTailB,q1ComputedMeanInput,q1TailInput,hm,hb]
    · simp [xaTailB,q1ComputedMeanInput,hm]
/-- Literal family success states equal the designated QFT alias states, wire by wire. -/
private theorem xa_family_ports :
  ∀ n p : ℕ,
  q1NodalNewNodeAccessFamilyFrame n p =
    q1NodalQFTLiftAliasFrame n (q1NodalNewNodeAccessFineWires n p) (fun _ => false) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessLeftFrame n p) := by
  intro n p
  refine ⟨?_, (q1_nodal_qft_lift n _ (q1NodalNewNodeAccessFineWires n p)
    (fun _ => false)).2.2.2.2.2.2.2.1⟩
  ext x a
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+4) (q1NodalNewNodeEntryThresholdBits p) :=
    q1NodalNewNodeAccessProgram n p
  change (if x=q1EntryLabelInput (xaTailE (2*((2:ℕ)^n).size)
      (q1NodalNewNodeEntryThresholdBits p) P)
    (xaTailB (2*((2:ℕ)^n).size) (q1NodalNewNodeEntryThresholdBits p)
      P (xaRaw n a.2)) (0,0) a.1 then (1:ℂ) else 0) = _
  rw [xa_tail_input]
  change (if x=xaInput n p a then (1:ℂ) else 0) =
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (q1NodalNewNodeAccessFineWires n p) (fun _ => false)
      (q1NodalQFTAliasWord n a)) x
  rw [xa_input_word]
  rfl


private theorem xa_right_restrict (n p : ℕ) :
    q1NodalNewNodeAccessRightFrame n p =
      (q1NodalNewNodeAccessFamilyFrame n p).submatrix id
        (q1NodalNewNodeAccessDetailLabel n) := by
  ext x a
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+4) (q1NodalNewNodeEntryThresholdBits p) :=
    q1NodalNewNodeAccessProgram n p
  change Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodeAccessTupleWord n p a) x =
    (if x=q1EntryLabelInput (xaTailE (2*((2:ℕ)^n).size)
      (q1NodalNewNodeEntryThresholdBits p) P)
      (xaTailB (2*((2:ℕ)^n).size) (q1NodalNewNodeEntryThresholdBits p)
        P (xaRaw n a.2)) (0,0) (q1DetailIndex a.1) then (1:ℂ) else 0)
  rw [xa_tail_input]
  rfl

private theorem xa_detail_injective (n : ℕ) :
    Function.Injective (q1NodalNewNodeAccessDetailLabel n) := by
  rintro ⟨d,j⟩ ⟨e,k⟩ h
  have hd := congrArg (fun a => a.1) h
  have hj := congrArg (fun a => a.2) h
  change q1DetailIndex d=q1DetailIndex e at hd
  have he : d=e := by
    fin_cases d <;> fin_cases e <;> norm_num [q1DetailIndex] at *
  exact Prod.ext he hj

private theorem xa_right_isometry (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessRightFrame n p) := by
  rw [xa_right_restrict,(xa_family_ports n p).1]
  have h := (q1_nodal_qft_lift n _ (q1NodalNewNodeAccessFineWires n p)
    (fun _ => false)).2.2.2.2.2.2.2.2.1
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at h ⊢
  rw [Matrix.conjTranspose_submatrix,
    ←Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,h]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.one_apply,(xa_detail_injective n).eq_iff]

private theorem xa_fine_port (n p : ℕ) :
    reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n p) *
      q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalNewNodeAccessLeftFrame n p * q1NodalAliasFourier2D (2^n) := by
  have h := (q1_nodal_qft_lift n _ (q1NodalNewNodeAccessFineWires n p)
    (fun _ => false)).2.2.2.2.2.2.2.2.2.1
  simpa only [q1NodalNewNodeAccessFineSteps,q1NodalNewNodeAccessLeftFrame,
    (xa_family_ports n p).1] using h

private theorem xa_tuple_input (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n)) :
    q1NodalNewNodeAccessTupleWord n p a =
      xaInput n p (q1NodalNewNodeAccessDetailLabel n a) := by rfl

private theorem xa_phase_selected (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n))
    (i : Fin (q1NodalNewNodePhaseWidth n)) :
    q1NodalNewNodeAccessTupleWord n p a (q1NodalNewNodeAccessPhaseWires n p i) =
      q1NodalNewNodePhaseInput n a.2 a.1 i := by
  have hi := i.isLt
  dsimp only [q1NodalNewNodePhaseWidth] at hi
  have hs : (2^n).size=n+1 := Nat.size_pow
  by_cases h0 : i.val<n
  · let j : Fin n := ⟨i.val,h0⟩
    have he : q1NodalNewNodeAccessPhaseWires n p i =
        q1NodalNewNodeAccessFineWires n p (Fin.castAdd (n+1) j.castSucc) := by
      apply Fin.ext
      dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires,j]
      split_ifs <;> dsimp only <;> omega
    rw [he,xa_tuple_input,xa_selected,xa_alias_first,Fin.snoc_castSucc]
    simp [q1NodalNewNodePhaseInput,q1NodalNewNodePhaseLabelWord,h0,j,
      q1NodalNewNodeAccessDetailLabel]
  · by_cases h1 : i.val<2*n
    · let j : Fin n := ⟨i.val-n,by omega⟩
      have he : q1NodalNewNodeAccessPhaseWires n p i =
          q1NodalNewNodeAccessFineWires n p (Fin.natAdd (n+1) j.castSucc) := by
        apply Fin.ext
        dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires,j]
        split_ifs <;> dsimp only <;> omega
      rw [he,xa_tuple_input,xa_selected,xa_alias_second,Fin.snoc_castSucc]
      simp [q1NodalNewNodePhaseInput,q1NodalNewNodePhaseLabelWord,h0,h1,j,
        q1NodalNewNodeAccessDetailLabel]
    · by_cases h2 : i.val=2*n
      · have he : q1NodalNewNodeAccessPhaseWires n p i =
            q1NodalNewNodeAccessFineWires n p (Fin.castAdd (n+1) (Fin.last n)) := by
          apply Fin.ext
          dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires]
          split_ifs <;> dsimp only <;> omega
        rw [he,xa_tuple_input,xa_selected,xa_alias_first,Fin.snoc_last]
        simp only [q1NodalNewNodePhaseInput,q1NodalNewNodePhaseLabelWord,
          q1NodalNewNodeAccessDetailLabel,Fin.ext_iff]
        split_ifs; simp_all
      · have he : q1NodalNewNodeAccessPhaseWires n p i =
            q1NodalNewNodeAccessFineWires n p (Fin.natAdd (n+1) (Fin.last n)) := by
          apply Fin.ext
          dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires]
          split_ifs <;> dsimp only <;> omega
        rw [he,xa_tuple_input,xa_selected,xa_alias_second,Fin.snoc_last]
        simp only [q1NodalNewNodePhaseInput,q1NodalNewNodePhaseLabelWord,
          q1NodalNewNodeAccessDetailLabel,Fin.ext_iff]
        split_ifs; simp_all

private theorem xa_fine_in_phase (n p : ℕ) (j : Fin (q1NodalQFTWidth n)) :
    ∃ i : Fin (q1NodalNewNodePhaseWidth n),
      q1NodalNewNodeAccessPhaseWires n p i=q1NodalNewNodeAccessFineWires n p j := by
  have hj := j.isLt
  dsimp only [q1NodalQFTWidth] at hj
  have hs : (2^n).size=n+1 := Nat.size_pow
  by_cases h0 : j.val<n
  · refine ⟨⟨j.val,by dsimp [q1NodalNewNodePhaseWidth]; omega⟩,?_⟩
    apply Fin.ext
    dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires]
    split_ifs <;> dsimp only <;> omega
  · by_cases h1 : j.val=n
    · refine ⟨⟨2*n,by dsimp [q1NodalNewNodePhaseWidth]; omega⟩,?_⟩
      apply Fin.ext
      dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires]
      split_ifs <;> dsimp only <;> omega
    · by_cases h2 : j.val<2*n+1
      · refine ⟨⟨j.val-1,by dsimp [q1NodalNewNodePhaseWidth]; omega⟩,?_⟩
        apply Fin.ext
        dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires]
        split_ifs <;> dsimp only <;> omega
      · refine ⟨⟨2*n+1,by dsimp [q1NodalNewNodePhaseWidth]; omega⟩,?_⟩
        apply Fin.ext
        have hh : j.val=2*n+1 := by omega
        dsimp [q1NodalNewNodeAccessPhaseWires,q1NodalNewNodeAccessFineWires]
        split_ifs <;> dsimp only <;> omega

private theorem xa_phase_input (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n)) :
    q1NodalNewNodeAccessTupleWord n p a =
      wireContextExtend (q1NodalNewNodeAccessPhaseWires n p) (fun _ => false)
        (q1NodalNewNodePhaseInput n a.2 a.1) := by
  funext j
  by_cases hj : ∃ i, q1NodalNewNodeAccessPhaseWires n p i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [(wire_context_extend _ _ _ _).1]
    exact xa_phase_selected n p a i
  · rw [(wire_context_extend _ _ _ _).2.1 _ j hj,xa_tuple_input]
    apply xa_outside n p (q1NodalNewNodeAccessDetailLabel n a) j
    rintro ⟨i,rfl⟩
    exact hj (xa_fine_in_phase n p i)

private theorem xa_embed_smul {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e s (z • ψ)=z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

private theorem xa_phase_port (n p : ℕ) :
    reflectionProgramMatrix (q1NodalNewNodeAccessPhaseSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * q1NodalNewNodeAccessInputPhase n := by
  rw [q1NodalNewNodeAccessInputPhase]
  ext x a
  rw [Matrix.mul_diagonal]
  have h := wire_context_program (q1NodalNewNodePhaseWidth n)
    (q1NodalNewNodeAccessWidth n p) (q1NodalNewNodeAccessPhaseWires n p) (fun _ => false)
    (q1NodalNewNodePhaseSteps n) (q1_nodal_new_node_phase_resources.1 n).1
    (Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput n a.2 a.1))
  rw [wire_context_ket,←xa_phase_input,(q1_nodal_new_node_phase_original_column n a.2 a.1).2,
    xa_embed_smul,wire_context_ket,←xa_phase_input] at h
  rw [run_reflectionCompile] at h
  have hx := congrFun h x
  simpa only [ApplyGate,q1NodalNewNodeAccessPhaseSteps,q1NodalNewNodeAccessRightFrame,
    q1NodalNewNodeAccessInputPhase,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.mulVec,
    dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm] using hx


private theorem xf_matrix_norm_le_general {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ v : n → ℂ,
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ K * ‖x‖
  exact hA (WithLp.ofLp x)

private theorem xf_fin2x2_norm_le_of_entry (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ 4 * ε := by
  refine xf_matrix_norm_le_general A (4 * ε) (by linarith) fun v => ?_
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      ‖(A *ᵥ v) (0, 0)‖ ^ 2 + ‖(A *ᵥ v) (0, 1)‖ ^ 2 +
        ‖(A *ᵥ v) (1, 0)‖ ^ 2 + ‖(A *ᵥ v) (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hrow (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ≤ ε * (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖) := by
    have heq : (A *ᵥ v) i =
        A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1) +
          A i (1, 0) * v (1, 0) + A i (1, 1) * v (1, 1) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
    rw [heq]
    have h1 := norm_add_le (A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1) + A i (1, 0) * v (1, 0))
      (A i (1, 1) * v (1, 1))
    have h2 := norm_add_le (A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1))
      (A i (1, 0) * v (1, 0))
    have h3 := norm_add_le (A i (0, 0) * v (0, 0)) (A i (0, 1) * v (0, 1))
    rw [norm_mul] at h1 h2 h3
    rw [norm_mul] at h3
    have m00 := mul_le_mul_of_nonneg_right (hA i (0, 0)) (norm_nonneg (v (0, 0)))
    have m01 := mul_le_mul_of_nonneg_right (hA i (0, 1)) (norm_nonneg (v (0, 1)))
    have m10 := mul_le_mul_of_nonneg_right (hA i (1, 0)) (norm_nonneg (v (1, 0)))
    have m11 := mul_le_mul_of_nonneg_right (hA i (1, 1)) (norm_nonneg (v (1, 1)))
    linarith
  have hrow_sq (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ^ 2 ≤ 4 * ε ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hr := hrow i
    have hpos : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤
        (ε * (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖)) ^ 2 := by nlinarith
    have hcs : (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖) ^ 2 ≤
        4 * (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v (0, 0)‖ - ‖v (0, 1)‖), sq_nonneg (‖v (0, 0)‖ - ‖v (1, 0)‖),
        sq_nonneg (‖v (0, 0)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (0, 1)‖ - ‖v (1, 0)‖),
        sq_nonneg (‖v (0, 1)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (1, 0)‖ - ‖v (1, 1)‖)]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hsum : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (4 * ε * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have h00 := hrow_sq (0, 0)
    have h01 := hrow_sq (0, 1)
    have h10 := hrow_sq (1, 0)
    have h11 := hrow_sq (1, 1)
    nlinarith [hAv_sq, h00, h01, h10, h11]
  have hnonneg : 0 ≤ 4 * ε * ‖WithLp.toLp 2 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v)), hsum, hnonneg]


private theorem xf_block_diagonal_slice {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (v : Qatlib.Foundations.PureStateMath.QState (A × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem xf_block_diagonal_norm_le {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (l2_norm_mulVec_fromVec_le (B k) (fun a => v (a,k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
    simpa only [xf_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs


private def xf_prefix (N : ℕ) (k : Fin N × Fin N) : Reg (2*N.size) :=
  q1FrequencyRitzMatrixPrefix N k.1 k.2

private theorem xf_prefix_injective (N : ℕ) : Function.Injective (xf_prefix N) :=
  q1_frequency_ritz_matrix_prefix_injective N

private noncomputable def xf_signal (n p : ℕ) (k : Fin (2^n) × Fin (2^n)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  q1TailMatrixSignal (2*((2:ℕ)^n).size) (q1NodalNewNodeEntryThresholdBits p)
    (q1NodalNewNodeAccessProgram n p) (xf_prefix (2^n) k)

private theorem xf_signal_value (n p : ℕ) (k : Fin (2^n) × Fin (2^n))
    (e f : Fin 2 × Fin 2) :
    xf_signal n p k e f =
      (q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
        (q1NodalNewNodeEntryResult (2^n) p (q1FrequencyRitzInput (2^n) k.1 k.2 e f)) : ℂ) := by
  unfold xf_signal q1TailMatrixSignal q1NodalNewNodeEntryResult q1ComputedMeanWord
  rfl

private theorem xf_corner (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n p)
      (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
      (q1NodalNewNodeAccessFamilyFrame n p) =
        (fun i j => (Matrix.blockDiagonal (xf_signal n p)) i j/4) := by
  exact q1_tail_family_corner (2*((2:ℕ)^n).size) (q1NodalNewNodeEntryThresholdBits p)
    (q1NodalNewNodeAccessProgram n p) (xf_prefix (2^n)) (xf_prefix_injective _)

private theorem xf_encoded (n p : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n p)
      (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
      (q1NodalNewNodeAccessFamilyFrame n p) =
        Matrix.blockDiagonal (fun k => (32:ℂ) • xf_signal n p k) := by
  rw [xf_corner]
  ext ⟨e,k⟩ ⟨f,l⟩
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.blockDiagonal_apply]
  by_cases h : k=l
  · subst l
    simp only [ite_true]
    norm_num
    ring
  · simp [h]

private theorem xf_frequency_from_entry (n p : ℕ)
    (he : ∀ (j l : Fin (2^n)) (e f : Fin 2 × Fin 2),
      ‖(32:ℂ)*(q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
        (q1NodalNewNodeEntryResult (2^n) p (q1FrequencyRitzInput (2^n) j l e f)) : ℂ)-
          (q1NodalNewNodePaddedRationalLiftBlock (2^n) (j,l) e f : ℂ)‖≤1/(2:ℝ)^(p+4)) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeAccessPaddedRealFamily n)
      (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
      (q1NodalNewNodeAccessFamilyFrame n p) (q1NodalNewNodeAccessFamilyFrame n p)
      128 (1/(2:ℝ)^p) := by
  have ht := q1_tail_family_block_encoding (2*((2:ℕ)^n).size)
    (q1NodalNewNodeEntryThresholdBits p) (q1NodalNewNodeAccessProgram n p)
    (xf_prefix (2^n)) (xf_prefix_injective _)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,by positivity,?_⟩
  rw [xf_encoded,q1NodalNewNodeAccessPaddedRealFamily,←Matrix.blockDiagonal_sub]
  apply xf_block_diagonal_norm_le _ _ (by positivity)
  intro k
  have hb : ‖(q1NodalNewNodePaddedRationalLiftBlock (2^n) k).map Complex.ofReal-(32:ℂ) • xf_signal n p k‖≤
      4*(1/(2:ℝ)^(p+4)) := by
    apply xf_fin2x2_norm_le_of_entry _ _ (by positivity)
    intro e f
    simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,xf_signal_value,
      Matrix.map_apply,norm_sub_rev] using he k.1 k.2 e f
  refine hb.trans ?_
  have hp : (0:ℝ)≤1/(2:ℝ)^p := by positivity
  have heq : 4*(1/(2:ℝ)^(p+4))=(1/4:ℝ)*(1/(2:ℝ)^p) := by
    rw [pow_add]
    norm_num
    ring
  rw [heq]
  linarith

/-- The actual frequency tail encodes the complete original rational family. -/
theorem q1_nodal_new_node_frequency_block_encoding :
  ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeAccessPaddedRealFamily n)
      (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
      (q1NodalNewNodeAccessFamilyFrame n p) (q1NodalNewNodeAccessFamilyFrame n p)
      128 (1/(2:ℝ)^p) := by
  intro n p
  exact xf_frequency_from_entry n p (q1_nodal_new_node_entry_signal_error (2^n) p)

private theorem nt_coarse_unitary (N : ℕ) [NeZero N] :
    (q1NodalNewNodeCoarseFourier N)ᴴ*q1NodalNewNodeCoarseFourier N=1 ∧
      q1NodalNewNodeCoarseFourier N*(q1NodalNewNodeCoarseFourier N)ᴴ=1 := by
  have he : q1NodalNewNodeCoarseFourier N=
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (QFTMatrix N ⊗ₖ QFTMatrix N) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [q1NodalNewNodeCoarseFourier,Matrix.kronecker_apply,Matrix.one_apply]
    split_ifs <;> simp
  have hq := q1_grid_fourier_unitary N
  constructor <;> simp only [he,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,hq.1,hq.2,Matrix.one_mul,Matrix.one_kronecker_one]
private theorem nt_label_injective (n : ℕ) :
    Function.Injective (q1NodalNewNodeAccessDetailLabel n) := by
  intro ⟨a,k⟩ ⟨b,l⟩ h
  have he : q1DetailIndex a=q1DetailIndex b := congrArg Prod.fst h
  have hk : k=l := congrArg Prod.snd h
  have hd : a=b := by fin_cases a <;> fin_cases b <;> simp_all [q1DetailIndex]
  subst b
  subst l
  rfl
private noncomputable def ntInclude (n : ℕ) :
    Matrix (Q1AliasCoords (2^n)) (Q1NodalNewNodeCoords (2^n)) ℂ :=
  fun a b => if a=q1NodalNewNodeAccessDetailLabel n b then 1 else 0
private theorem nt_include_isometry (n : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (ntInclude n) := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (q1NodalNewNodeAccessDetailLabel n a)]
  · simp [ntInclude,Matrix.conjTranspose_apply,Matrix.one_apply,(nt_label_injective n).eq_iff]
  · intro j _ hj
    simp [ntInclude,Matrix.conjTranspose_apply,hj]
  · simp
private theorem nt_include_mul (n : ℕ)
    (B : Matrix (Q1AliasCoords (2^n)) (Q1AliasCoords (2^n)) ℂ) :
    B*ntInclude n=B.submatrix id (q1NodalNewNodeAccessDetailLabel n) := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (q1NodalNewNodeAccessDetailLabel n b)]
  · simp [ntInclude]
  · intro j _ hj
    simp [ntInclude,hj]
  · simp
private theorem nt_padded_col (n : ℕ) (k : Fin (2^n) × Fin (2^n))
    (e : Fin 2 × Fin 2) (d : Fin 3) :
    q1NodalNewNodePaddedRationalLiftBlock (2^n) k e (q1DetailIndex d)=
      q1NodalNewNodeRationalLiftBlock (2^n) k e d := by
  fin_cases d <;> simp [q1DetailIndex,q1NodalNewNodePaddedRationalLiftBlock]
private theorem nt_family_phase (n : ℕ) :
    (q1NodalNewNodeAccessPaddedRealFamily n).submatrix id
      (q1NodalNewNodeAccessDetailLabel n) * q1NodalNewNodeAccessInputPhase n=
      q1NodalNewNodeLiftFourierFamily (2^n) := by
  ext a b
  simp only [q1NodalNewNodeAccessInputPhase,Matrix.mul_diagonal,
    Matrix.submatrix_apply,q1NodalNewNodeAccessPaddedRealFamily,
    Matrix.blockDiagonal_apply,q1NodalNewNodeAccessDetailLabel,
    Matrix.map_apply,q1NodalNewNodeLiftFourierFamily,q1NodalNewNodeLiftFourierBlock]
  by_cases h : a.2=b.2
  · simp [h,nt_padded_col]
  · simp [h]
private theorem nt_original_target (n : ℕ) :
    q1NodalNewNodeRitzLift (2^n)=
      (q1NodalNewNodeMesh (2^n):ℂ) •
        (q1NodalAliasFourier2D (2^n) *
          ((q1NodalNewNodeAccessPaddedRealFamily n).submatrix id
            (q1NodalNewNodeAccessDetailLabel n) * q1NodalNewNodeAccessInputPhase n) *
          (q1NodalNewNodeCoarseFourier (2^n))ᴴ) := by
  let W := q1NodalAliasFourier2D (2^n)
  let F := q1NodalNewNodeCoarseFourier (2^n)
  let J := q1NodalNewNodeRitzLift (2^n)
  have hw : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary (2^n)).2
  have hf : F*Fᴴ=1 := (nt_coarse_unitary (2^n)).2
  have he : J=W*(Wᴴ*J*F)*Fᴴ := by
    calc
      J=(W*Wᴴ)*J*(F*Fᴴ) := by rw [hw,hf,Matrix.one_mul,Matrix.mul_one]
      _=W*(Wᴴ*J*F)*Fᴴ := by simp only [Matrix.mul_assoc]
  rw [nt_family_phase]
  change J=(_ : ℂ) • (W*q1NodalNewNodeLiftFourierFamily (2^n)*Fᴴ)
  rw [he]
  change W*((q1NodalAliasFourier2D (2^n))ᴴ*J*F)*Fᴴ=_
  rw [q1_nodal_new_node_lift_fourier,Matrix.mul_smul,Matrix.smul_mul]
private theorem nt_phase_norm (n : ℕ) : ‖q1NodalNewNodeAccessInputPhase n‖≤1 := by
  rw [q1NodalNewNodeAccessInputPhase,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro a
  simp only [q1NodalNewNodeColumnPhase,Complex.norm_exp_ofReal_mul_I,le_refl]
private theorem nt_restrict_norm (n : ℕ)
    (B : Matrix (Q1AliasCoords (2^n)) (Q1AliasCoords (2^n)) ℂ) :
    ‖B.submatrix id (q1NodalNewNodeAccessDetailLabel n)‖≤‖B‖ := by
  rw [←nt_include_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left
      (isometry_norm_le (nt_include_isometry n)) (norm_nonneg B)))

private def ntPorts (n p : ℕ) : Prop :=
q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalQFTLiftAliasFrame n (q1NodalNewNodeAccessFineWires n p) (fun _ => false) ∧
    q1NodalNewNodeAccessRightFrame n p =
      (q1NodalNewNodeAccessFamilyFrame n p).submatrix id
        (q1NodalNewNodeAccessDetailLabel n) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessLeftFrame n p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessRightFrame n p) ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessCoarseAdjointSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * (q1NodalNewNodeCoarseFourier (2^n))ᴴ ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessPhaseSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * q1NodalNewNodeAccessInputPhase n ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n p) *
      q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalNewNodeAccessLeftFrame n p * q1NodalAliasFourier2D (2^n)

private theorem nt_norm_left {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) (hA : ‖A‖≤1) : ‖A*B‖≤‖B‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg B))
private theorem nt_norm_right {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) (hB : ‖B‖≤1) : ‖A*B‖≤‖A‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (norm_nonneg A))
private theorem nt_chain_norm (n : ℕ)
    (B : Matrix (Q1AliasCoords (2^n)) (Q1AliasCoords (2^n)) ℂ) :
    ‖q1NodalAliasFourier2D (2^n) *
      (B.submatrix id (q1NodalNewNodeAccessDetailLabel n) * q1NodalNewNodeAccessInputPhase n) *
      (q1NodalNewNodeCoarseFourier (2^n))ᴴ‖≤‖B‖ := by
  have hw : ‖q1NodalAliasFourier2D (2^n)‖≤1 :=
    isometry_norm_le (q1_nodal_alias_fourier_2d_unitary (2^n)).1
  have hf : ‖(q1NodalNewNodeCoarseFourier (2^n))ᴴ‖≤1 := isometry_norm_le (by
    change ((q1NodalNewNodeCoarseFourier (2^n))ᴴ)ᴴ*
      (q1NodalNewNodeCoarseFourier (2^n))ᴴ=1
    simpa only [Matrix.conjTranspose_conjTranspose] using (nt_coarse_unitary (2^n)).2)
  exact (nt_norm_right _ _ hf).trans ((nt_norm_left _ _ hw).trans
    ((nt_norm_right _ _ (nt_phase_norm n)).trans (nt_restrict_norm n B)))
private theorem nt_full_compress (n p : ℕ) (hports : ntPorts n p) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessLeftFrame n p)
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
      (q1NodalNewNodeAccessRightFrame n p)=
      q1NodalAliasFourier2D (2^n) *
        ((Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n p)
            (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
            (q1NodalNewNodeAccessFamilyFrame n p)).submatrix id
              (q1NodalNewNodeAccessDetailLabel n) * q1NodalNewNodeAccessInputPhase n) *
        (q1NodalNewNodeCoarseFourier (2^n))ᴴ := by
  let Q := reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n p)
  let U := reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p)
  let P := reflectionProgramMatrix (q1NodalNewNodeAccessPhaseSteps n p)
  let C := reflectionProgramMatrix (q1NodalNewNodeAccessCoarseAdjointSteps n p)
  let A := q1NodalNewNodeAccessFamilyFrame n p
  let L := q1NodalNewNodeAccessLeftFrame n p
  let R := q1NodalNewNodeAccessRightFrame n p
  let W := q1NodalAliasFourier2D (2^n)
  let D := q1NodalNewNodeAccessInputPhase n
  let F := q1NodalNewNodeCoarseFourier (2^n)
  have hlift := q1_nodal_qft_lift n (q1NodalNewNodeAccessWidth n p)
    (q1NodalNewNodeAccessFineWires n p) (fun _ => false)
  rcases hlift with ⟨hl,_,_,_,_,_,_,_,_,_,hback⟩
  have hi : reflectionProgramMatrix
      (q1NodalQFTLiftAdjointSteps n (q1NodalNewNodeAccessFineWires n p))=Qᴴ :=
    reflectionAdjoint_matrix _ hl
  have hb : Qᴴ*L=A*Wᴴ := by
    rw [hi] at hback
    simpa only [Q,L,A,W,q1NodalNewNodeAccessFineSteps,
      q1NodalNewNodeAccessLeftFrame,hports.1] using hback
  have hb' : Lᴴ*Q=W*Aᴴ := by
    have h := congrArg Matrix.conjTranspose hb
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using h
  have hc : C*R=R*Fᴴ := hports.2.2.2.2.1
  have hp : P*R=R*D := hports.2.2.2.2.2.1
  have hr : Aᴴ*U*R=(Qatlib.Concepts.Execution.WorkspaceCP.compress A U A).submatrix id
      (q1NodalNewNodeAccessDetailLabel n) := by
    have hh : R=A.submatrix id (q1NodalNewNodeAccessDetailLabel n) := hports.2.1
    rw [hh]
    rfl
  have hfull : reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p)=Q*U*P*C := by
    rw [q1NodalNewNodeAccessSteps,reflectionProgramMatrix_append,
      reflectionProgramMatrix_append,reflectionProgramMatrix_append]
    simp only [Q,U,P,C,Matrix.mul_assoc]
  change Lᴴ*reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p)*R=_
  rw [hfull]
  calc
    _=(Lᴴ*Q)*U*P*(C*R) := by simp only [Matrix.mul_assoc]
    _=(W*Aᴴ)*U*(P*R)*Fᴴ := by rw [hb',hc]; simp only [Matrix.mul_assoc]
    _=W*(Aᴴ*U*R)*D*Fᴴ := by rw [hp]; simp only [Matrix.mul_assoc]
    _=W*((Qatlib.Concepts.Execution.WorkspaceCP.compress A U A).submatrix id
        (q1NodalNewNodeAccessDetailLabel n)*D)*Fᴴ := by rw [hr]; simp only [Matrix.mul_assoc]
private theorem nt_access_transport (n p : ℕ) (hports : ntPorts n p)
    (hf : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeAccessPaddedRealFamily n)
      (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
      (q1NodalNewNodeAccessFamilyFrame n p) (q1NodalNewNodeAccessFamilyFrame n p)
      128 (1/(2:ℝ)^p))
    (hu : reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p) ∈
      Matrix.unitaryGroup (Reg (q1NodalNewNodeAccessWidth n p)) ℂ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^n))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
      (q1NodalNewNodeAccessLeftFrame n p) (q1NodalNewNodeAccessRightFrame n p)
      (128*q1NodalNewNodeMesh (2^n)) (q1NodalNewNodeMesh (2^n)/(2:ℝ)^p) := by
  let h := q1NodalNewNodeMesh (2^n)
  let W := q1NodalAliasFourier2D (2^n)
  let F := q1NodalNewNodeCoarseFourier (2^n)
  let D := q1NodalNewNodeAccessInputPhase n
  let T := q1NodalNewNodeAccessPaddedRealFamily n
  let C := Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n p)
    (reflectionProgramMatrix (q1NodalNewNodeAccessFrequencySteps n p))
    (q1NodalNewNodeAccessFamilyFrame n p)
  have hh : 0<h := by dsimp [h,q1NodalNewNodeMesh]; positivity
  refine ⟨hu,hports.2.2.1,hports.2.2.2.1,mul_pos (by norm_num) hh,by positivity,?_⟩
  have hd : q1NodalNewNodeRitzLift (2^n)=h •
      (W*(T.submatrix id (q1NodalNewNodeAccessDetailLabel n)*D)*Fᴴ) := by
    dsimp only [h,W,T,D,F]
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    exact nt_original_target n
  have hc := nt_full_compress n p hports
  change Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessLeftFrame n p)
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
    (q1NodalNewNodeAccessRightFrame n p)=
      W*(C.submatrix id (q1NodalNewNodeAccessDetailLabel n)*D)*Fᴴ at hc
  have hsub : (T-(128:ℝ) • C).submatrix id (q1NodalNewNodeAccessDetailLabel n)=
      T.submatrix id (q1NodalNewNodeAccessDetailLabel n)-
        (128:ℝ) • C.submatrix id (q1NodalNewNodeAccessDetailLabel n) := by rfl
  have he : q1NodalNewNodeRitzLift (2^n)-(128*h) •
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessLeftFrame n p)
        (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
        (q1NodalNewNodeAccessRightFrame n p)=
      h • (W*((T-(128:ℝ) • C).submatrix id
        (q1NodalNewNodeAccessDetailLabel n)*D)*Fᴴ) := by
    rw [hd,hc,hsub]
    simp only [Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul,mul_comm (128:ℝ) h]
  change ‖q1NodalNewNodeRitzLift (2^n)-(128*h) • _‖≤h/(2:ℝ)^p
  rw [he,norm_smul,Real.norm_of_nonneg hh.le]
  have hb := (nt_chain_norm n (T-(128:ℝ) • C)).trans hf.error_le
  simpa only [W,D,F,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hb hh.le


private theorem xa_budget_bound (n : ℕ) :
    2*q1LSBQFTGateBudget n ≤ 5*(n+1)^2 := by
  cases n with
  | zero => norm_num [q1LSBQFTGateBudget]
  | succ n =>
    have h := (q1_nodal_qft_resources n).2.2.2.2.2.2.2.2.2
    change 2*q1LSBQFTGateBudget (n+1) ≤ 5*(n+1+1)^2
    apply h.trans
    gcongr
    omega

/-- The same chronological coarse-QFT, phase, arithmetic-tail and fine-QFT word has
these exact and upper gate counts on its literal ports. -/
theorem q1_nodal_new_node_access_resources :
  ∀ n p : ℕ,
  let C := q1NodalNewNodeEntryNodeBound (2^n) p
  let m := q1NodalNewNodeEntryThresholdBits p
  let gs := q1NodalNewNodeAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalNewNodeAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length = 2*q1LSBQFTGateBudget n+10*n+
      (q1NodalNewNodeAccessFrequencySteps n p).length+2*q1LSBQFTGateBudget (n+1) ∧
    gs.length ≤ 60*C+16*m^2+30*m+11+10*n+10*(n+1)^2 ∧
    q1NodalNewNodeAccessWidth n p ≤ 2*(2^n).size+4+C+(4*m+1) := by
  intro n p
  dsimp only
  have hd := q1_nodal_new_node_entry_resources (2^n) p
  dsimp only at hd
  have hn : (q1NodalNewNodeAccessProgram n p).nodes ≤ q1NodalNewNodeEntryNodeBound (2^n) p :=
    hd.2.2.2.1
  have ht := q1_tail_matrix_resources (2*(2^n).size) (q1NodalNewNodeEntryThresholdBits p)
    (q1NodalNewNodeAccessProgram n p)
  dsimp only at ht
  have hq := q1_nodal_qft_lift n _ (q1NodalNewNodeAccessFineWires n p) (fun _ => false)
  have ha := q1_lsb_qft_adjoint n
  have hp := q1_nodal_new_node_phase_resources.1 n
  have hc : reflectionLegal (q1NodalNewNodeAccessCoarseAdjointSteps n p) := by
    rw [q1NodalNewNodeAccessCoarseAdjointSteps,reflectionLegal_append]
    exact ⟨knownWireMapList_legal _ _ ha.1,knownWireMapList_legal _ _ ha.1⟩
  have hph : reflectionLegal (q1NodalNewNodeAccessPhaseSteps n p) :=
    knownWireMapList_legal _ _ hp.1
  have hqf : (q1NodalNewNodeAccessFineSteps n p).length = 2*q1LSBQFTGateBudget (n+1) :=
    (gateCount_reflectionCompile _).symm.trans hq.2.2.2.1
  have hcl : (q1NodalNewNodeAccessCoarseAdjointSteps n p).length=2*q1LSBQFTGateBudget n := by
    simp only [q1NodalNewNodeAccessCoarseAdjointSteps,List.length_append,List.length_map,
      ha.2.2.2.1]
    omega
  have hpl : (q1NodalNewNodeAccessPhaseSteps n p).length=10*n := by
    simpa only [q1NodalNewNodeAccessPhaseSteps,List.length_map] using hp.2.2.2.2.1
  have hl : reflectionLegal (q1NodalNewNodeAccessSteps n p) := by
    simp only [q1NodalNewNodeAccessSteps,reflectionLegal_append]
    exact ⟨⟨⟨hc,hph⟩,ht.1⟩,hq.1⟩
  have hlen : (q1NodalNewNodeAccessSteps n p).length=
      2*q1LSBQFTGateBudget n+10*n+(q1NodalNewNodeAccessFrequencySteps n p).length+
        2*q1LSBQFTGateBudget (n+1) := by
    simp only [q1NodalNewNodeAccessSteps,List.length_append,hcl,hpl,hqf]
  refine ⟨hl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,
    gateCount_reflectionCompile _,hlen,?_,?_⟩
  · have htail := ht.2.2.2.1
    have hsmall := xa_budget_bound n
    have hlarge := (q1_nodal_qft_resources n).2.2.2.2.2.2.2.2.2
    change (q1NodalNewNodeAccessFrequencySteps n p).length ≤
      60*(q1NodalNewNodeAccessProgram n p).nodes+16*(q1NodalNewNodeEntryThresholdBits p)^2+
        30*q1NodalNewNodeEntryThresholdBits p+11 at htail
    omega
  · change 2*(2^n).size+4+(q1NodalNewNodeAccessProgram n p).nodes+
        (4*q1NodalNewNodeEntryThresholdBits p+1) ≤ _
    omega

private def ccWidth (n : ℕ) := n+n
private def ccSplit (n : ℕ) : Reg (ccWidth n) ≃ Reg n × Reg n := regAppendEquiv n n
private noncomputable def ccFirst (n : ℕ) : Fin n ↪ Fin (ccWidth n) := knownPrefixWires n n
private def ccSecond (n : ℕ) : Fin n ↪ Fin (ccWidth n) :=
  ⟨Fin.natAdd n,by intro i j h; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val h)⟩

private theorem cc_first_extend (n : ℕ) (x y : Reg n) :
    wireContextExtend (ccFirst n)
      ((ccSplit n).symm ((fun _ => false), y)) x =
        (ccSplit n).symm (x,y) := by
  apply (ccSplit n).injective
  apply Prod.ext
  · funext i
    change wireContextExtend (ccFirst n)
      ((ccSplit n).symm ((fun _ => false), y)) x
        (ccFirst n i) = _
    rw [(wire_context_extend _ _ _ _).1 x i]
    exact (congrArg (fun z => z.1 i) ((ccSplit n).apply_symm_apply (x,y))).symm
  · funext i
    have hn : ¬ ∃ j, ccFirst n j =
        Fin.natAdd n i := by
      rintro ⟨j,h⟩
      have hv := congrArg Fin.val h
      change j.val = n + i.val at hv
      have := j.isLt
      omega
    change wireContextExtend (ccFirst n)
      ((ccSplit n).symm ((fun _ => false), y)) x
        (Fin.natAdd n i) = _
    rw [(wire_context_extend _ _ _ _).2.1 x _ hn]
    change ((ccSplit n)
      ((ccSplit n).symm ((fun _ => false),y))).2 i = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun z => z.2 i) ((ccSplit n).apply_symm_apply (x,y))).symm

private theorem cc_second_extend (n : ℕ) (x y : Reg n) :
    wireContextExtend (ccSecond n)
      ((ccSplit n).symm (x,(fun _ => false))) y =
        (ccSplit n).symm (x,y) := by
  apply (ccSplit n).injective
  apply Prod.ext
  · funext i
    have hn : ¬ ∃ j, ccSecond n j =
        Fin.castAdd n i := by
      rintro ⟨j,h⟩
      have hv := congrArg Fin.val h
      change n + j.val = i.val at hv
      have := i.isLt
      omega
    change wireContextExtend (ccSecond n)
      ((ccSplit n).symm (x,(fun _ => false))) y
        (Fin.castAdd n i) = _
    rw [(wire_context_extend _ _ _ _).2.1 y _ hn]
    change ((ccSplit n)
      ((ccSplit n).symm (x,(fun _ => false)))).1 i = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun z => z.1 i) ((ccSplit n).apply_symm_apply (x,y))).symm
  · funext i
    change wireContextExtend (ccSecond n)
      ((ccSplit n).symm (x,(fun _ => false))) y
        (ccSecond n i) = _
    rw [(wire_context_extend _ _ _ _).1 y i]
    exact (congrArg (fun z => z.2 i) ((ccSplit n).apply_symm_apply (x,y))).symm

private theorem cc_first_embed (n : ℕ) (y : Reg n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) (s : Reg (ccWidth n)) :
    wireContextEmbed (ccFirst n)
      ((ccSplit n).symm ((fun _ => false),y)) ψ s =
        ψ (ccSplit n s).1 * Qatlib.Foundations.PureStateMath.Ket y (ccSplit n s).2 := by
  have he (x : Reg n) :
      s = (ccSplit n).symm (x,y) ↔
        (ccSplit n s).1 = x ∧ (ccSplit n s).2 = y := by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [wireContextEmbed, cc_first_extend, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, he]
  by_cases hy : (ccSplit n s).2 = y <;> simp [hy]

private theorem cc_second_embed (n : ℕ) (x : Reg n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) (s : Reg (ccWidth n)) :
    wireContextEmbed (ccSecond n)
      ((ccSplit n).symm (x,(fun _ => false))) ψ s =
        Qatlib.Foundations.PureStateMath.Ket x (ccSplit n s).1 * ψ (ccSplit n s).2 := by
  have he (y : Reg n) :
      s = (ccSplit n).symm (x,y) ↔
        (ccSplit n s).1 = x ∧ (ccSplit n s).2 = y := by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [wireContextEmbed, cc_second_extend, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, he]
  by_cases hx : (ccSplit n s).1 = x <;> simp [hx]

private theorem cc_first_operator (n : ℕ)
    (gs : List (ReflectionGate n)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (ccFirst n))) =
      (reflectionProgramMatrix gs ⊗ₖ (1 : Matrix (Reg n)
        (Reg n) ℂ)).submatrix
          (ccSplit n) (ccSplit n) := by
  ext s t
  have h := wire_context_program n (ccWidth n)
    (ccFirst n)
    ((ccSplit n).symm ((fun _ => false),(ccSplit n t).2))
    gs hgs (Qatlib.Foundations.PureStateMath.Ket (ccSplit n t).1)
  rw [wire_context_ket, cc_first_extend, Equiv.symm_apply_apply] at h
  have hs := congrFun h s
  simpa only [run_reflectionCompile, cc_first_embed, ApplyGate, mulVec_ket_apply,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using hs

private theorem cc_second_operator (n : ℕ)
    (gs : List (ReflectionGate n)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (ccSecond n))) =
      ((1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        reflectionProgramMatrix gs).submatrix
          (ccSplit n) (ccSplit n) := by
  ext s t
  have h := wire_context_program n (ccWidth n)
    (ccSecond n)
    ((ccSplit n).symm ((ccSplit n t).1,(fun _ => false)))
    gs hgs (Qatlib.Foundations.PureStateMath.Ket (ccSplit n t).2)
  rw [wire_context_ket, cc_second_extend, Equiv.symm_apply_apply] at h
  have hs := congrFun h s
  simpa only [run_reflectionCompile, cc_second_embed, ApplyGate, mulVec_ket_apply,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using hs

private noncomputable def ccSteps (n : ℕ) : List (ReflectionGate (ccWidth n)) :=
  (q1LSBQFTAdjointSteps n).map (knownWireGateMap (ccFirst n)) ++
    (q1LSBQFTAdjointSteps n).map (knownWireGateMap (ccSecond n))

private theorem cc_matrix (n : ℕ) : reflectionProgramMatrix (ccSteps n)=
    (((q1LSBQFTTarget n)ᴴ) ⊗ₖ ((q1LSBQFTTarget n)ᴴ)).submatrix (ccSplit n) (ccSplit n) := by
  have hl := (q1_lsb_qft_adjoint n).1
  rw [ccSteps,reflectionProgramMatrix_append,cc_second_operator n _ hl,
    cc_first_operator n _ hl,Matrix.submatrix_mul_equiv,←Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,(q1_lsb_qft_adjoint n).2.2.1]

private theorem cc_index_injective (n : ℕ) : Function.Injective (q1LSBQFTIndex n) := by
  intro x y h
  have hf := (bitVecEquiv n).injective h
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private noncomputable def ccAxis (n : ℕ) : Fin (2^n) ≃ Reg n where
  toFun i := booleanWordLSBFromNat n i.val
  invFun := q1LSBQFTIndex n
  left_inv i := (q1_lsb_qft_positive_matrix n).2.2.1 i
  right_inv x := by
    apply cc_index_injective n
    exact (q1_lsb_qft_positive_matrix n).2.2.1 (q1LSBQFTIndex n x)

private noncomputable def ccNodes (n : ℕ) :
    (Fin (2^n) × Fin (2^n)) ≃ Reg (ccWidth n) :=
  (Equiv.prodCongr (ccAxis n) (ccAxis n)).trans (ccSplit n).symm

private noncomputable def ccFourier (n : ℕ) := QFTMatrix (2^n) ⊗ₖ QFTMatrix (2^n)

private theorem cc_decode_matrix (n : ℕ) :
    reflectionProgramMatrix (ccSteps n)=((ccFourier n)ᴴ).submatrix (ccNodes n).symm (ccNodes n).symm := by
  ext x y
  rw [cc_matrix]
  change star (q1LSBQFTTarget n ((ccSplit n y).1) ((ccSplit n x).1))*
    star (q1LSBQFTTarget n ((ccSplit n y).2) ((ccSplit n x).2)) =
    star (QFTMatrix (2^n) (q1LSBQFTIndex n ((ccSplit n y).1))
      (q1LSBQFTIndex n ((ccSplit n x).1)) *
      QFTMatrix (2^n) (q1LSBQFTIndex n ((ccSplit n y).2))
        (q1LSBQFTIndex n ((ccSplit n x).2)))
  simp only [q1LSBQFTTarget,star_mul]
  ring

private noncomputable def ccNodeFrame (n : ℕ) :
    Matrix (Reg (ccWidth n)) (Fin (2^n) × Fin (2^n)) ℂ :=
  fun x j => Qatlib.Foundations.PureStateMath.Ket (ccNodes n j) x

private theorem cc_node_frame (n : ℕ) : ccNodeFrame n=
    (1 : Matrix (Fin (2^n) × Fin (2^n)) (Fin (2^n) × Fin (2^n)) ℂ).submatrix
      (ccNodes n).symm id := by
  ext x j
  simp only [ccNodeFrame,Qatlib.Foundations.PureStateMath.Ket,Matrix.submatrix_apply,Matrix.one_apply,id_eq,
    Equiv.symm_apply_eq]

private theorem cc_node_port (n : ℕ) :
    reflectionProgramMatrix (ccSteps n)*ccNodeFrame n=ccNodeFrame n*(ccFourier n)ᴴ := by
  rw [cc_decode_matrix,cc_node_frame]
  change ((ccFourier n)ᴴ).submatrix (ccNodes n).symm (ccNodes n).symm *
    (1 : Matrix _ _ ℂ).submatrix (ccNodes n).symm id =
      ((1 : Matrix _ _ ℂ)*(ccFourier n)ᴴ).submatrix (ccNodes n).symm id
  rw [←Matrix.submatrix_mul _ _ _ _ _ (ccNodes n).symm.bijective]
  simp only [Matrix.mul_one,Matrix.one_mul]

private theorem cw_lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro x y h
  have hf := (bitVecEquiv m).injective (Fin.ext h)
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private theorem cw_pad (n : ℕ) (k : Fin (2^n)) :
    booleanWordEncode (n+1) k.val = Fin.snoc (booleanWordLSBFromNat n k.val) false := by
  apply cw_lsb_injective (n+1)
  have hs := (boolean_word_lsb_from_nat_and_castSucc n k.val
    (Fin.snoc (booleanWordLSBFromNat n k.val) false)).2.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ite_false, zero_mul,
    add_zero] at hs
  have hw := (boolean_word_lsb_from_nat_and_castSucc n k.val (fun _ => false)).1
  rw [Nat.mod_eq_of_lt k.isLt] at hw
  rw [hs, hw, boolean_word_encode_value, Nat.mod_eq_of_lt]
  have h : 2^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
  exact k.isLt.trans h

private theorem cw_pad_low (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val<n) :
    booleanWordEncode w k.val i = booleanWordLSBFromNat n k.val ⟨i.val,hi⟩ := by
  subst w
  rw [cw_pad]
  have he : i=(⟨i.val,hi⟩ : Fin n).castSucc := Fin.ext rfl
  simpa only [Fin.snoc_castSucc] using
    congrArg (Fin.snoc (booleanWordLSBFromNat n k.val) false : Reg (n+1)) he

private theorem cw_pad_high (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val=n) : booleanWordEncode w k.val i=false := by
  subst w
  rw [cw_pad]
  have he : i=Fin.last n := Fin.ext hi
  rw [he,Fin.snoc_last]

private noncomputable def cwWires (n p : ℕ) :
    Fin (ccWidth n) ↪ Fin (q1NodalNewNodeAccessWidth n p) where
  toFun i := if hi : i.val<n then q1NodalNewNodeAccessCoarseFirstWires n p ⟨i.val,hi⟩
    else q1NodalNewNodeAccessCoarseSecondWires n p ⟨i.val-n,by
      have := i.isLt; dsimp [ccWidth] at this; omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    have hs : (2^n).size=n+1 := Nat.size_pow
    dsimp [ccWidth] at hi hj
    dsimp at hv
    split_ifs at hv <;>
      dsimp [q1NodalNewNodeAccessCoarseFirstWires,q1NodalNewNodeAccessCoarseSecondWires] at hv <;>
      apply Fin.ext <;> omega

private theorem cw_first (n p : ℕ) (i : Fin n) :
    cwWires n p (ccFirst n i)=q1NodalNewNodeAccessCoarseFirstWires n p i := by
  change cwWires n p (Fin.castAdd n i)=_
  change (if hi : i.val<n then q1NodalNewNodeAccessCoarseFirstWires n p ⟨i.val,hi⟩
    else q1NodalNewNodeAccessCoarseSecondWires n p ⟨i.val-n,by have := i.isLt; omega⟩)=_
  rw [dif_pos i.isLt]

private theorem cw_second (n p : ℕ) (i : Fin n) :
    cwWires n p (ccSecond n i)=q1NodalNewNodeAccessCoarseSecondWires n p i := by
  apply Fin.ext
  simp [cwWires,ccSecond]

private theorem cw_tuple_first (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n)) (i : Fin n) :
    q1NodalNewNodeAccessTupleWord n p a (q1NodalNewNodeAccessCoarseFirstWires n p i)=
      booleanWordLSBFromNat n a.2.1.val i := by
  have hs : (2^n).size=n+1 := Nat.size_pow
  have hi := i.isLt
  have hin : i.val<2*(2^n).size+4 := by omega
  have hraw : i.val<2*(2^n).size := by omega
  have hw : i.val<(2^n).size := by omega
  change q1NodalNewNodeAccessTupleWord n p a ⟨i.val,by
    have := (q1NodalNewNodeAccessCoarseFirstWires n p i).isLt; exact this⟩= _
  simp [q1NodalNewNodeAccessTupleWord,q1ComputedMeanInput,q1TailInput,
    q1NodalNewNodeAccessPrefix,booleanWordAdderInput,hin,hraw,hw]
  exact cw_pad_low n _ hs _ _ hi

private theorem cw_tuple_second (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n)) (i : Fin n) :
    q1NodalNewNodeAccessTupleWord n p a (q1NodalNewNodeAccessCoarseSecondWires n p i)=
      booleanWordLSBFromNat n a.2.2.val i := by
  have hs : (2^n).size=n+1 := Nat.size_pow
  have hi := i.isLt
  have hin : (2^n).size+i.val<2*(2^n).size+4 := by omega
  have hraw : (2^n).size+i.val<2*(2^n).size := by omega
  have hw : ¬(2^n).size+i.val<(2^n).size := by omega
  change q1NodalNewNodeAccessTupleWord n p a ⟨(2^n).size+i.val,by
    have := (q1NodalNewNodeAccessCoarseSecondWires n p i).isLt; exact this⟩= _
  simp [q1NodalNewNodeAccessTupleWord,q1ComputedMeanInput,q1TailInput,
    q1NodalNewNodeAccessPrefix,booleanWordAdderInput,hin,hraw,hw]
  exact cw_pad_low n _ hs _ _ hi

private theorem cw_selected (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n))
    (i : Fin (ccWidth n)) :
    q1NodalNewNodeAccessTupleWord n p a (cwWires n p i)=ccNodes n a.2 i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show Fin.castAdd n j=ccFirst n j by rfl,cw_first,cw_tuple_first]
    change _=((ccSplit n) ((ccSplit n).symm
      (booleanWordLSBFromNat n a.2.1.val,booleanWordLSBFromNat n a.2.2.val))).1 j
    rw [Equiv.apply_symm_apply]
  · rw [show Fin.natAdd n j=ccSecond n j by rfl,cw_second,cw_tuple_second]
    change _=((ccSplit n) ((ccSplit n).symm
      (booleanWordLSBFromNat n a.2.1.val,booleanWordLSBFromNat n a.2.2.val))).2 j
    rw [Equiv.apply_symm_apply]

private theorem cw_prefix_out (n : ℕ) (k : Fin (2^n) × Fin (2^n))
    (j : Fin (2*(2^n).size)) (hf : ¬j.val<n)
    (hsnd : ¬((2^n).size≤j.val ∧ j.val<(2^n).size+n)) :
    q1NodalNewNodeAccessPrefix n k j=false := by
  have hs : (2^n).size=n+1 := Nat.size_pow
  by_cases hw : j.val<(2^n).size
  · have hj : j.val=n := by omega
    simp only [q1NodalNewNodeAccessPrefix,booleanWordAdderInput,dif_pos hw]
    exact cw_pad_high n _ hs _ _ hj
  · have hd : j.val-(2^n).size=n := by have := j.isLt; omega
    simp only [q1NodalNewNodeAccessPrefix,booleanWordAdderInput,dif_neg hw]
    exact cw_pad_high n _ hs _ _ hd

private theorem cw_outside (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n))
    (j : Fin (q1NodalNewNodeAccessWidth n p)) (hj : ¬∃i,cwWires n p i=j) :
    q1NodalNewNodeAccessTupleWord n p a j=
      q1NodalNewNodeAccessTupleWord n p (a.1,(0,0)) j := by
  have hf : ¬j.val<n := by
    intro hv
    apply hj
    refine ⟨ccFirst n ⟨j.val,hv⟩,?_⟩
    rw [cw_first]
    apply Fin.ext
    rfl
  have hsnd : ¬((2^n).size≤j.val ∧ j.val<(2^n).size+n) := by
    intro hv
    apply hj
    refine ⟨ccSecond n ⟨j.val-(2^n).size,by omega⟩,?_⟩
    rw [cw_second]
    apply Fin.ext
    change (2^n).size+(j.val-(2^n).size)=j.val
    omega
  by_cases hin : j.val<2*(2^n).size+4
  · by_cases hraw : j.val<2*(2^n).size
    · simp only [q1NodalNewNodeAccessTupleWord,q1ComputedMeanInput,q1TailInput,
        dif_pos hin,dif_pos hraw]
      rw [cw_prefix_out n a.2 _ hf hsnd,cw_prefix_out n (0,0) _ hf hsnd]
    · simp only [q1NodalNewNodeAccessTupleWord,q1ComputedMeanInput,q1TailInput,
        dif_pos hin,dif_neg hraw]
  · simp only [q1NodalNewNodeAccessTupleWord,q1ComputedMeanInput,dif_neg hin]

private theorem cw_tuple_context (n p : ℕ) (a : Q1NodalNewNodeCoords (2^n)) :
    q1NodalNewNodeAccessTupleWord n p a=
      wireContextExtend (cwWires n p) (q1NodalNewNodeAccessTupleWord n p (a.1,(0,0)))
        (ccNodes n a.2) := by
  funext j
  by_cases hj : ∃i,cwWires n p i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [(wire_context_extend _ _ _ _).1,cw_selected]
  · rw [(wire_context_extend _ _ _ _).2.1 _ j hj,cw_outside n p a j hj]

private theorem cw_map_first (n p : ℕ) (g : ReflectionGate n) :
    knownWireGateMap (cwWires n p) (knownWireGateMap (ccFirst n) g)=
      knownWireGateMap (q1NodalNewNodeAccessCoarseFirstWires n p) g := by
  rcases g with ⟨w,U⟩ | ⟨c,t⟩ <;> simp only [knownWireGateMap,cw_first]

private theorem cw_map_second (n p : ℕ) (g : ReflectionGate n) :
    knownWireGateMap (cwWires n p) (knownWireGateMap (ccSecond n) g)=
      knownWireGateMap (q1NodalNewNodeAccessCoarseSecondWires n p) g := by
  rcases g with ⟨w,U⟩ | ⟨c,t⟩ <;> simp only [knownWireGateMap,cw_second]

private theorem cw_word (n p : ℕ) :
    q1NodalNewNodeAccessCoarseAdjointSteps n p=
      (ccSteps n).map (knownWireGateMap (cwWires n p)) := by
  simp only [q1NodalNewNodeAccessCoarseAdjointSteps,ccSteps,List.map_append,List.map_map,
    Function.comp_def,cw_map_first,cw_map_second]

private theorem cc_legal (n : ℕ) : reflectionLegal (ccSteps n) := by
  rw [ccSteps,reflectionLegal_append]
  exact ⟨knownWireMapList_legal _ _ (q1_lsb_qft_adjoint n).1,
    knownWireMapList_legal _ _ (q1_lsb_qft_adjoint n).1⟩

private noncomputable def cwLift {d L : ℕ} (e : Fin d ↪ Fin L) (s : Reg L) :
    Matrix (Reg L) (Reg d) ℂ := fun x y => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s y) x

private theorem cw_lift_operator {d L : ℕ} (e : Fin d ↪ Fin L) (s : Reg L)
    (gs : List (ReflectionGate d)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e))*cwLift e s=
      cwLift e s*reflectionProgramMatrix gs := by
  ext x i
  have hh := wire_context_program d L e s gs hgs (Qatlib.Foundations.PureStateMath.Ket i)
  rw [wire_context_ket,run_reflectionCompile,run_reflectionCompile] at hh
  have h := congrFun hh x
  simpa [ApplyGate,mulVec_ket_apply,cwLift,Matrix.mul_apply,wireContextEmbed,mul_comm,Qatlib.Foundations.PureStateMath.Ket] using h

private noncomputable def cwFrame (n p : ℕ) (d : Fin 3) :
    Matrix (Reg (q1NodalNewNodeAccessWidth n p)) (Fin (2^n) × Fin (2^n)) ℂ :=
  fun x k => Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodeAccessTupleWord n p (d,k)) x

private theorem cw_frame (n p : ℕ) (d : Fin 3) :
    cwFrame n p d=cwLift (cwWires n p)
      (q1NodalNewNodeAccessTupleWord n p (d,(0,0)))*ccNodeFrame n := by
  ext x k
  change Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodeAccessTupleWord n p (d,k)) x= _
  rw [cw_tuple_context n p (d,k)]
  simp [cwLift,ccNodeFrame,Matrix.mul_apply,Qatlib.Foundations.PureStateMath.Ket]

private theorem cw_frame_port (n p : ℕ) (d : Fin 3) :
    reflectionProgramMatrix (q1NodalNewNodeAccessCoarseAdjointSteps n p)*cwFrame n p d=
      cwFrame n p d*(ccFourier n)ᴴ := by
  let T := cwLift (cwWires n p) (q1NodalNewNodeAccessTupleWord n p (d,(0,0)))
  let A := reflectionProgramMatrix ((ccSteps n).map (knownWireGateMap (cwWires n p)))
  have hf : cwFrame n p d=T*ccNodeFrame n := cw_frame n p d
  calc
    _ = A*(T*ccNodeFrame n) := by rw [cw_word,hf]
    _ = (A*T)*ccNodeFrame n := (Matrix.mul_assoc _ _ _).symm
    _ = (T*reflectionProgramMatrix (ccSteps n))*ccNodeFrame n := by
      rw [cw_lift_operator _ _ _ (cc_legal n)]
    _ = T*(reflectionProgramMatrix (ccSteps n)*ccNodeFrame n) := Matrix.mul_assoc _ _ _
    _ = T*(ccNodeFrame n*(ccFourier n)ᴴ) := by rw [cc_node_port]
    _ = (T*ccNodeFrame n)*(ccFourier n)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [hf]

private theorem xa_coarse_port : ∀ n p : ℕ,
    reflectionProgramMatrix (q1NodalNewNodeAccessCoarseAdjointSteps n p)*
      q1NodalNewNodeAccessRightFrame n p=
    q1NodalNewNodeAccessRightFrame n p*(q1NodalNewNodeCoarseFourier (2^n))ᴴ := by
  intro n p
  ext x ⟨d,k⟩
  have h := congrFun (congrFun (cw_frame_port n p d) x) k
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,q1NodalNewNodeAccessRightFrame,
    cwFrame,q1NodalNewNodeCoarseFourier,ccFourier,Fintype.sum_prod_type,apply_ite,mul_ite] using h


/-- The literal unequal ports pay both coarse inverse QFTs, the original negative
phase and both fine QFTs in the specified chronological word. -/
theorem q1_nodal_new_node_access_ports :
  ∀ n p : ℕ,
    q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalQFTLiftAliasFrame n (q1NodalNewNodeAccessFineWires n p) (fun _ => false) ∧
    q1NodalNewNodeAccessRightFrame n p =
      (q1NodalNewNodeAccessFamilyFrame n p).submatrix id
        (q1NodalNewNodeAccessDetailLabel n) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessLeftFrame n p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessRightFrame n p) ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessCoarseAdjointSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * (q1NodalNewNodeCoarseFourier (2^n))ᴴ ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessPhaseSteps n p) *
      q1NodalNewNodeAccessRightFrame n p =
      q1NodalNewNodeAccessRightFrame n p * q1NodalNewNodeAccessInputPhase n ∧
    reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n p) *
      q1NodalNewNodeAccessFamilyFrame n p =
      q1NodalNewNodeAccessLeftFrame n p * q1NodalAliasFourier2D (2^n) := by
  intro n p
  exact ⟨(xa_family_ports n p).1,xa_right_restrict n p,(xa_family_ports n p).2,
    xa_right_isometry n p,xa_coarse_port n p,xa_phase_port n p,xa_fine_port n p⟩

/-- The same paid word encodes the original assembled new-node Ritz lift. -/
theorem q1_nodal_new_node_access_block_encoding :
  ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^n))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
      (q1NodalNewNodeAccessLeftFrame n p) (q1NodalNewNodeAccessRightFrame n p)
      (128*q1NodalNewNodeMesh (2^n)) (q1NodalNewNodeMesh (2^n)/(2 : ℝ)^p) := by
  intro n p
  exact nt_access_transport n p (q1_nodal_new_node_access_ports n p)
    (q1_nodal_new_node_frequency_block_encoding n p)
    (q1_nodal_new_node_access_resources n p).2.1

end QuantumAlgorithmResearch.RitzQuantumAccess
