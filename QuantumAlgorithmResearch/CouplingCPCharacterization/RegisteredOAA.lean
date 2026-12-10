import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredFrame
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
import QuantumAlgorithmResearch.DenseHistory.FiniteChainArrayInput
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual computed-frame three-call registered OAA. The emitted word loads
its own arithmetic fields, retains every selector/target amplitude through
H/SELECT, actual reflections and paid adjoints, then clears the source banks.
The physical/reference error is for a fixed valid raw input; exact coherent
action for varying inputs is separate from a uniform parameter error bound. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredArithmetic
open scoped BigOperators Classical
attribute [local irreducible] arithmetic

noncomputable def columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) :
    Matrix (Reg (width w b hb)) (Reg b × Bool) ℂ :=
  fun s v => if s=pack w b hb x z v.1 v.2 then 1 else 0

theorem columns_ket (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) (v : Reg b × Bool) :
    columns w b hb x z *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (pack w b hb x z v.1 v.2) := by
  funext s
  simp [columns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem columns_gram (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) :
    (columns w b hb x z).conjTranspose*columns w b hb x z=1 := by
  have hf := pack_injective w b hb x z
  ext a c
  simp [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

theorem source_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    finiteCodeWordMatrix (width w b hb) (load w b hb)*columns w b hb x (fun _ => false)=
      columns w b hb x ((arithmetic w b hb).value x ∘ address b) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,columns_ket,columns_ket]
  exact source_load w b hb x v.1 v.2

noncomputable def smallSelect (b : ℕ) (p : ℚ) : Matrix (Reg b × Bool) (Reg b × Bool) ℂ :=
  fun r v => if r.1=v.1 then Dyadic.branchEntry
    (Dyadic.selectKind (Dyadic.rationalE0 p b false false) (Dyadic.rationalE1 p b false false)
      (Dyadic.rationalE2 p b false false) (booleanWordLSBValue b v.1)) r.2 v.2 else 0

theorem smallSelect_ket (b : ℕ) (p : ℚ) (v : Reg b × Bool) :
    let k := Dyadic.selectKind (Dyadic.rationalE0 p b false false) (Dyadic.rationalE1 p b false false)
      (Dyadic.rationalE2 p b false false) (booleanWordLSBValue b v.1)
    smallSelect b p *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Dyadic.phaseSign k true v.2 • Qatlib.Foundations.PureStateMath.Ket (v.1,v.2 ^^ decide (2≤k.val)) := by
  dsimp only
  funext r
  simp only [mulVec_ket_apply,smallSelect,Dyadic.branchEntry,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  by_cases hy : r.1=v.1 <;> simp [hy,Prod.ext_iff]

theorem select_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let E := columns w b hb x ((arithmetic w b hb).value x ∘ address b)
    finiteCodeWordMatrix (width w b hb) (select w b hb)*E=E*smallSelect b (probability w x) := by
  dsimp only
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,columns_ket,smallSelect_ket,
    Matrix.mulVec_smul,columns_ket]
  exact select_loaded w b hb x v.1 v.2 hv hu

private theorem intertwine_unitary {A I : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (U : Matrix A A ℂ) (E : Matrix A I ℂ) (V : Matrix I I ℂ)
    (hU : U.conjTranspose*U=1) (hE : E.conjTranspose*E=1) (h : U*E=E*V) :
    V ∈ Matrix.unitaryGroup I ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  calc
    V.conjTranspose*V=V.conjTranspose*(E.conjTranspose*E)*V := by rw [hE]; simp
    _=(E*V).conjTranspose*(E*V) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _=(U*E).conjTranspose*(U*E) := by rw [h]
    _=E.conjTranspose*(U.conjTranspose*U)*E := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _=1 := by rw [hU,Matrix.mul_one,hE]

private theorem intertwine_adjoint {A I : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (U : Matrix A A ℂ) (E : Matrix A I ℂ) (V : Matrix I I ℂ)
    (hU : U.conjTranspose*U=1) (hV : V*V.conjTranspose=1) (h : U*E=E*V) :
    U.conjTranspose*E=E*V.conjTranspose := by
  calc
    U.conjTranspose*E=U.conjTranspose*E*(V*V.conjTranspose) := by rw [hV,Matrix.mul_one]
    _=U.conjTranspose*(E*V)*V.conjTranspose := by simp only [Matrix.mul_assoc]
    _=U.conjTranspose*(U*E)*V.conjTranspose := by rw [h]
    _=E*V.conjTranspose := by rw [← Matrix.mul_assoc U.conjTranspose U E,hU,Matrix.one_mul]



noncomputable def smallH (b : ℕ) (j : Fin b) : Matrix (Reg b × Bool) (Reg b × Bool) ℂ :=
  fun r v => ∑ u : Bool, Hadamard u (v.1 j) * if r=(Function.update v.1 j u,v.2) then 1 else 0

theorem smallH_ket (b : ℕ) (j : Fin b) (v : Reg b × Bool) :
    smallH b j *ᵥ Qatlib.Foundations.PureStateMath.Ket v=∑ u : Bool, Hadamard u (v.1 j) • Qatlib.Foundations.PureStateMath.Ket (Function.update v.1 j u,v.2) := by
  funext r
  simp only [mulVec_ket_apply,smallH,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]

theorem h_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) (j : Fin b) :
    finiteCodeWordMatrix (width w b hb) [.h (selector w b hb j).val]*columns w b hb x z=
      columns w b hb x z*smallH b j := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,columns_ket,smallH_ket,
    Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,columns_ket]
  simpa only [pack_selector, pack_update_selector, ApplyGate] using
    Dyadic.nativeH_action (selector w b hb j) (pack w b hb x z v.1 v.2)

noncomputable def smallHs (b : ℕ) : List (Fin b) → Matrix (Reg b × Bool) (Reg b × Bool) ℂ
  | [] => 1
  | j::js => smallHs b js*smallH b j

theorem hs_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) (js : List (Fin b)) :
    finiteCodeWordMatrix (width w b hb) (js.map (fun j => .h (selector w b hb j).val))*columns w b hb x z=
      columns w b hb x z*smallHs b js := by
  induction js with
  | nil => simp [smallHs,show finiteCodeWordMatrix (width w b hb) []=1 from rfl]
  | cons j js ih =>
    have hc : (j::js).map (fun j => FiniteGateCode.h (selector w b hb j).val)=
        [.h (selector w b hb j).val]++js.map (fun j => .h (selector w b hb j).val) := rfl
    rw [hc,finiteWordMatrix_append,Matrix.mul_assoc,h_columns,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
    rfl

theorem fair_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) :
    finiteCodeWordMatrix (width w b hb) (FixedAngle.labelFairWord (selector w b hb))*columns w b hb x z=
      columns w b hb x z*smallHs b (List.finRange b) := hs_columns w b hb x z _



def workSlot (w b : ℕ) (hb : 0<b) (j : Fin (RegisteredCompare.nodes (b+1))) : Fin (width w b hb) :=
  compareEmbedding w b hb ⟨dataWidth b+j.val,by have := j.isLt; omega⟩
def work (w b : ℕ) (hb : 0<b) : List (Fin (width w b hb)) :=
  (List.finRange (RegisteredCompare.nodes (b+1))).map (workSlot w b hb)
def flagSlot (w b : ℕ) (hb : 0<b) : Fin (width w b hb) :=
  RegisteredCompare.flag (compareEmbedding w b hb)

theorem selector_injective (w b : ℕ) (hb : 0<b) : Function.Injective (selector w b hb) := by
  intro i j h
  have hv := congrArg Fin.val ((compareEmbedding w b hb).injective h)
  apply Fin.ext
  change outputWidth b+i.val=outputWidth b+j.val at hv
  omega

theorem layout (w b : ℕ) (hb : 0<b) :
    (target w b hb :: flagSlot w b hb :: ((List.finRange b).map (selector w b hb)++work w b hb)).Nodup := by
  have hfw (i : Fin (RegisteredCompare.nodes (b+1))) : flagSlot w b hb≠workSlot w b hb i := by
    intro h
    have hv := congrArg Fin.val ((compareEmbedding w b hb).injective h)
    have hi := i.isLt
    change dataWidth b+RegisteredCompare.nodes (b+1)=dataWidth b+i.val at hv
    omega
  have hfl (i : Fin b) : flagSlot w b hb≠selector w b hb i := by
    intro h
    have hv := congrArg Fin.val ((compareEmbedding w b hb).injective h)
    have hi := i.isLt
    change dataWidth b+RegisteredCompare.nodes (b+1)=outputWidth b+i.val at hv
    dsimp only [dataWidth] at hv
    omega
  have hlw (i : Fin b) (j : Fin (RegisteredCompare.nodes (b+1))) :
      selector w b hb i≠workSlot w b hb j := by
    intro h
    have hv := congrArg Fin.val ((compareEmbedding w b hb).injective h)
    have hi := i.isLt
    change outputWidth b+i.val=dataWidth b+j.val at hv
    dsimp only [dataWidth] at hv
    omega
  have hw : Function.Injective (workSlot w b hb) := by
    intro i j h
    have hv := congrArg Fin.val ((compareEmbedding w b hb).injective h)
    apply Fin.ext
    change dataWidth b+i.val=dataWidth b+j.val at hv
    omega
  have htail : (((List.finRange b).map (selector w b hb))++work w b hb).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange b).map (selector_injective w b hb),
      (List.nodup_finRange _).map hw,?_⟩
    intro a ha c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact hlw i j
  have hf : flagSlot w b hb ∉ (List.finRange b).map (selector w b hb)++work w b hb := by
    intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      exact hfl i hi.symm
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      exact hfw i hi.symm
  have ht : ∀ a ∈ flagSlot w b hb :: ((List.finRange b).map (selector w b hb)++work w b hb),
      a≠target w b hb := by
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a
      exact target_compare_outside w b hb _
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        exact target_compare_outside w b hb _
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        exact target_compare_outside w b hb _
  exact List.nodup_cons.mpr ⟨fun h => ht _ h rfl,List.nodup_cons.mpr ⟨hf,htail⟩⟩

theorem work_capacity (w b : ℕ) (hb : 0<b) : b-1≤(work w b hb).length := by
  simp only [work,List.length_map,List.length_finRange]
  dsimp [RegisteredCompare.nodes]
  omega

theorem pack_work (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) (j : Fin (RegisteredCompare.nodes (b+1))) :
    pack w b hb x z y t (workSlot w b hb j)=false := by
  rw [workSlot,pack_compare]
  have hi := j.isLt
  simp [booleanDAGInput,show ¬dataWidth b+j.val<dataWidth b from by omega,
    show dataWidth b+j.val<dataWidth b+RegisteredCompare.nodes (b+1) from by omega]

theorem pack_flag (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) : pack w b hb x z y t (flagSlot w b hb)=false := by
  rw [flagSlot,RegisteredCompare.flag,pack_compare]
  simp [booleanDAGInput]

theorem pack_clean (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) : Dyadic.CleanWorkFrame (flagSlot w b hb) (work w b hb) (pack w b hb x z y t) := by
  refine ⟨pack_flag w b hb x z y t,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact pack_work w b hb x z y t i

noncomputable def smallReflection (b : ℕ) : Matrix (Reg b × Bool) (Reg b × Bool) ℂ :=
  Matrix.diagonal (fun v => if v.1=(fun _ => false) then (-1 : ℂ) else 1)

theorem smallReflection_ket (b : ℕ) (v : Reg b × Bool) :
    smallReflection b *ᵥ Qatlib.Foundations.PureStateMath.Ket v=(if v.1=(fun _ => false) then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket v := by
  funext r
  simp only [mulVec_ket_apply,smallReflection,Matrix.diagonal_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  by_cases h : r=v <;> simp [h]

theorem reflection_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) :
    finiteCodeWordMatrix (width w b hb)
      (Dyadic.reflectionCode (selector w b hb) (flagSlot w b hb) (work w b hb))*columns w b hb x z=
      columns w b hb x z*smallReflection b := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,columns_ket,smallReflection_ket,
    Matrix.mulVec_smul,columns_ket]
  have hz : FixedAngle.labelValue (selector w b hb) (pack w b hb x z v.1 v.2)=0 ↔
      v.1=(fun _ => false) := by
    rw [Dyadic.labelValue_zero_iff]
    simp only [pack_selector]
    exact ⟨fun h => funext h,fun h j => congrFun h j⟩
  simpa only [hz, ApplyGate] using Dyadic.reflectionCode_action (selector w b hb) (selector_injective w b hb)
    (flagSlot w b hb) (work w b hb) (layout w b hb).of_cons (work_capacity w b hb)
    (pack w b hb x z v.1 v.2) (pack_clean w b hb x z v.1 v.2)

-- Both source decoders describe exactly the same little-endian labels.
private theorem listLE_value (b : ℕ) (y : Reg b) :
    (BitVec.ofBoolListLE (List.ofFn y)).toNat=booleanWordLSBValue b y := by
  induction b with
  | zero => rw [List.ofFn_zero]; simp [boolean_word_lsb_value,BitVec.ofBoolListLE]
  | succ b ih =>
    rw [List.ofFn_succ]
    change (BitVec.concat (BitVec.ofBoolListLE (List.ofFn (fun i => y i.succ))) (y 0)).toNat=_
    rw [BitVec.toNat_concat,ih,boolean_word_lsb_value,boolean_word_lsb_value,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,← Nat.mul_assoc,Finset.sum_mul]
    cases hy : y 0
    all_goals simp [Bool.toNat]
    all_goals omega

theorem pack_labelValue (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) :
    FixedAngle.labelValue (selector w b hb) (pack w b hb x z y t)=booleanWordLSBValue b y := by
  have h : (fun i => pack w b hb x z y t (selector w b hb i))=y := by funext i; exact pack_selector _ _ _ _ _ _ _ _
  rw [FixedAngle.labelValue,h]
  exact listLE_value b y



private theorem mul_columns {A I : Type} [Fintype A] [Fintype I]
    (U W : Matrix A A ℂ) (E : Matrix A I ℂ) (V Z : Matrix I I ℂ)
    (hU : U*E=E*V) (hW : W*E=E*Z) : (U*W)*E=E*(V*Z) := by
  rw [Matrix.mul_assoc,hW,← Matrix.mul_assoc,hU,Matrix.mul_assoc]

def middleBlock (w b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  FixedAngle.labelFairWord (selector w b hb)++select w b hb++FixedAngle.labelFairWord (selector w b hb)

noncomputable def smallBlock (b : ℕ) (p : ℚ) : Matrix (Reg b × Bool) (Reg b × Bool) ℂ :=
  smallHs b (List.finRange b)*(smallSelect b p*smallHs b (List.finRange b))

theorem block_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let E := columns w b hb x ((arithmetic w b hb).value x ∘ address b)
    finiteCodeWordMatrix (width w b hb) (middleBlock w b hb)*E=E*smallBlock b (probability w x) := by
  dsimp only
  have hh := fair_columns w b hb x ((arithmetic w b hb).value x ∘ address b)
  have hs := select_columns w b hb x hv hu
  have h := mul_columns _ _ _ _ _ hh (mul_columns _ _ _ _ _ hs hh)
  simpa only [middleBlock,finiteWordMatrix_append,smallBlock] using h

theorem block_legal (w b : ℕ) (hb : 0<b) : finiteWordLegal (width w b hb) (middleBlock w b hb)=true := by
  have hh := FixedAngle.labelFairWord_legal (selector w b hb)
  have hs := (RegisteredCompare.word_resources (label b) (fun j => field b (.boundary0 j))
    (fun j => field b (.boundary1 j)) (fun j => field b (.scale j)) (compareEmbedding w b hb)
    (target w b hb) (target_compare_outside w b hb)).1
  simpa only [middleBlock,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨hh,hs⟩,hh⟩

def amplify (w b : ℕ) (hb : 0<b) (B : List FiniteGateCode) : List FiniteGateCode :=
  B++Dyadic.reflectionCode (selector w b hb) (flagSlot w b hb) (work w b hb)++finiteWordAdjoint B++
    Dyadic.reflectionCode (selector w b hb) (flagSlot w b hb) (work w b hb)++B++Dyadic.minusCode (target w b hb)

noncomputable def smallOAA (b : ℕ) (V : Matrix (Reg b × Bool) (Reg b × Bool) ℂ) :
    Matrix (Reg b × Bool) (Reg b × Bool) ℂ :=
  -(V*(smallReflection b*(V.conjTranspose*(smallReflection b*V))))

theorem amplify_matrix (w b : ℕ) (hb : 0<b) (B : List FiniteGateCode)
    (hl : finiteWordLegal (width w b hb) B=true) :
    let U := finiteCodeWordMatrix (width w b hb) B
    let R := finiteCodeWordMatrix (width w b hb)
      (Dyadic.reflectionCode (selector w b hb) (flagSlot w b hb) (work w b hb))
    finiteCodeWordMatrix (width w b hb) (amplify w b hb B)=-(U*(R*(U.conjTranspose*(R*U)))) := by
  simp only [amplify,finiteWordMatrix_append,finiteWordMatrix_adjoint _ _ hl,Dyadic.minusCode_matrix]
  simp only [neg_one_mul]

theorem amplify_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (B : List FiniteGateCode) (V : Matrix (Reg b × Bool) (Reg b × Bool) ℂ)
    (hl : finiteWordLegal (width w b hb) B=true)
    (hB : finiteCodeWordMatrix (width w b hb) B*columns w b hb x z=columns w b hb x z*V) :
    finiteCodeWordMatrix (width w b hb) (amplify w b hb B)*columns w b hb x z=
      columns w b hb x z*smallOAA b V := by
  let U := finiteCodeWordMatrix (width w b hb) B
  let R := finiteCodeWordMatrix (width w b hb)
    (Dyadic.reflectionCode (selector w b hb) (flagSlot w b hb) (work w b hb))
  let E := columns w b hb x z
  have hU : U.conjTranspose*U=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have hV := intertwine_unitary U E V hU (columns_gram w b hb x z) hB
  have hVr : V*V.conjTranspose=1 := Unitary.mul_star_self_of_mem hV
  have hBi := intertwine_adjoint U E V hU hVr hB
  have hR : R*E=E*smallReflection b := reflection_columns w b hb x z
  have h1 := mul_columns _ _ _ _ _ hR hB
  have h2 := mul_columns _ _ _ _ _ hBi h1
  have h3 := mul_columns _ _ _ _ _ hR h2
  have h4 := mul_columns _ _ _ _ _ hB h3
  rw [amplify_matrix w b hb B hl,Matrix.neg_mul,h4]
  exact (Matrix.mul_neg E _).symm

def full (w b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  load w b hb++amplify w b hb (middleBlock w b hb)++finiteWordAdjoint (load w b hb)

theorem full_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    finiteCodeWordMatrix (width w b hb) (full w b hb)*columns w b hb x (fun _ => false)=
      columns w b hb x (fun _ => false)*smallOAA b (smallBlock b (probability w x)) := by
  have hl := (RegisteredArithmetic.resources w b hb (sourceEmbedding w b hb)).1
  have hA : (finiteCodeWordMatrix (width w b hb) (load w b hb)).conjTranspose*
      finiteCodeWordMatrix (width w b hb) (load w b hb)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have hload := source_columns w b hb x
  have hunload : (finiteCodeWordMatrix (width w b hb) (load w b hb)).conjTranspose*
      columns w b hb x ((arithmetic w b hb).value x ∘ address b)=columns w b hb x (fun _ => false) := by
    rw [← hload,← Matrix.mul_assoc,hA,Matrix.one_mul]
  rw [full,finiteWordMatrix_append,finiteWordMatrix_append,
    finiteWordMatrix_adjoint (width w b hb) (load w b hb) hl]
  simp only [Matrix.mul_assoc]
  rw [hload,
    amplify_columns w b hb x _ _ _ (block_legal w b hb) (block_columns w b hb x hv hu),
    ← Matrix.mul_assoc,hunload]

theorem probability_range (w : ℕ) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    0≤probability w x ∧ probability w x≤1 := by
  have hvQ : (0 : ℚ)<booleanWordLSBValue w (booleanWordAdderRight w x) := by exact_mod_cast hv
  exact ⟨by dsimp [probability]; positivity,
    (div_le_iff₀ hvQ).mpr (by simpa using (show
      (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)≤
        (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ) from by exact_mod_cast hu))⟩

theorem static_select_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p := probability w x
    finiteCodeWordMatrix (width w b hb)
      (Dyadic.selectCode (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb)
        (Dyadic.rationalE0 p b false false) (Dyadic.rationalE1 p b false false)
        (Dyadic.rationalE2 p b false false) (2^b))*columns w b hb x z=
      columns w b hb x z*smallSelect b p := by
  dsimp only
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,columns_ket,smallSelect_ket,
    Matrix.mulVec_smul,columns_ket]
  have hp := probability_range w x hv hu
  have he := Dyadic.rational_endpoints (probability w x) hp.1 hp.2 b (by omega) false false
  simpa only [pack_labelValue, pack_target, pack_update_target, ApplyGate] using
    Dyadic.selectCode_action (selector w b hb) (selector_injective w b hb) (flagSlot w b hb)
      (target w b hb) (work w b hb) (layout w b hb) (work_capacity w b hb)
      (Dyadic.rationalE0 (probability w x) b false false) (Dyadic.rationalE1 (probability w x) b false false)
      (Dyadic.rationalE2 (probability w x) b false false) he.1 he.2.1 he.2.2
      (pack w b hb x z v.1 v.2) (pack_flag w b hb x z v.1 v.2)
      (pack_clean w b hb x z v.1 v.2).2

theorem static_block_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p := probability w x
    finiteCodeWordMatrix (width w b hb)
      (Dyadic.blockCode (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb)
        (Dyadic.rationalE0 p b false false) (Dyadic.rationalE1 p b false false)
        (Dyadic.rationalE2 p b false false))*columns w b hb x z=
      columns w b hb x z*smallBlock b p := by
  dsimp only
  have hh := fair_columns w b hb x z
  have hs := static_select_columns w b hb x z hv hu
  have h := mul_columns _ _ _ _ _ hh (mul_columns _ _ _ _ _ hs hh)
  simpa only [Dyadic.blockCode,finiteWordMatrix_append,smallBlock] using h

theorem actual_eq_static_columns (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    finiteCodeWordMatrix (width w b hb) (full w b hb)*columns w b hb x (fun _ => false)=
      finiteCodeWordMatrix (width w b hb)
        (Dyadic.rationalOAACode (probability w x) false false (selector w b hb) (flagSlot w b hb)
          (target w b hb) (work w b hb))*columns w b hb x (fun _ => false) := by
  let p := probability w x
  let B := Dyadic.blockCode (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb)
    (Dyadic.rationalE0 p b false false) (Dyadic.rationalE1 p b false false) (Dyadic.rationalE2 p b false false)
  have hl := Dyadic.blockCode_legal (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb)
    (layout w b hb) (work_capacity w b hb) (Dyadic.rationalE0 p b false false)
    (Dyadic.rationalE1 p b false false) (Dyadic.rationalE2 p b false false)
  have hm : finiteCodeWordMatrix (width w b hb)
      (Dyadic.rationalOAACode p false false (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb))=
      finiteCodeWordMatrix (width w b hb) (amplify w b hb B) := by
    rw [amplify_matrix w b hb B hl]
    exact Dyadic.oaaCode_matrix (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb)
      (layout w b hb) (work_capacity w b hb) _ _ _
  rw [full_columns w b hb x hv hu,hm,
    amplify_columns w b hb x _ B _ hl (static_block_columns w b hb x _ hv hu)]



noncomputable def inputColumns (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    Matrix (Reg (width w b hb)) Bool ℂ :=
  fun r t => if r=pack w b hb x (fun _ => false) (fun _ => false) t then 1 else 0

noncomputable def initialWork (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (t : Bool) :
    Dyadic.WorkBasis (flagSlot w b hb) (work w b hb) :=
  ⟨pack w b hb x (fun _ => false) (fun _ => false) t,pack_clean w b hb x _ _ t⟩

noncomputable def workInput (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    Matrix (Dyadic.WorkBasis (flagSlot w b hb) (work w b hb)) Bool ℂ :=
  fun r t => if r=initialWork w b hb x t then 1 else 0

theorem workInput_gram (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    (workInput w b hb x).conjTranspose*workInput w b hb x=1 := by
  have hf : Function.Injective (initialWork w b hb x) := by
    intro t u h
    simpa only [initialWork,pack_target] using congrArg (fun r => r.val (target w b hb)) h
  ext t u
  simp [workInput,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

theorem workInput_project (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    Dyadic.workZeroProjector (selector w b hb) (flagSlot w b hb) (work w b hb)*workInput w b hb x=
      workInput w b hb x := by
  ext r t
  simp only [Dyadic.workZeroProjector,Matrix.diagonal_mul]
  by_cases hr : r=initialWork w b hb x t
  · subst r
    simp [workInput,initialWork,pack_labelValue,boolean_word_lsb_value]
  · simp [workInput,hr]

theorem workInput_multiply (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (D : Matrix (Reg (width w b hb)) (Reg (width w b hb)) ℂ) :
    Dyadic.workColumns (flagSlot w b hb) (work w b hb) D*workInput w b hb x=D*inputColumns w b hb x := by
  ext r t
  simp [Dyadic.workColumns,workInput,inputColumns,initialWork,Matrix.mul_apply]

theorem inputColumns_ket (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (t : Bool) :
    inputColumns w b hb x *ᵥ Qatlib.Foundations.PureStateMath.Ket t=Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) (fun _ => false) t) := by
  funext r
  simp [inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem actual_eq_static_input (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    finiteCodeWordMatrix (width w b hb) (full w b hb)*inputColumns w b hb x=
      finiteCodeWordMatrix (width w b hb)
        (Dyadic.rationalOAACode (probability w x) false false (selector w b hb) (flagSlot w b hb)
          (target w b hb) (work w b hb))*inputColumns w b hb x := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro t
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,inputColumns_ket]
  have h := congrArg (fun M => M *ᵥ Qatlib.Foundations.PureStateMath.Ket ((fun _ : Fin b => false),t)) (actual_eq_static_columns w b hb x hv hu)
  simpa only [← Matrix.mulVec_mulVec,columns_ket] using h

attribute [local irreducible] width full

open scoped Matrix.Norms.L2Operator Kronecker

private theorem gram_contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (hF : F.conjTranspose*F=1) : ‖F‖≤1 := by
  have hp : IsStarProjection (1 : Matrix J J ℂ) := by rw [isStarProjection_iff']; simp
  have hn : ‖F‖*‖F‖≤1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hF]
    exact IsStarProjection.norm_le _ hp
  nlinarith [norm_nonneg F]

/-- Fixed valid raw input; arbitrary target/reference input and every physical
output row. No success projection or approximate cleanup premise is supplied.
A uniform coherent-parameter error is a separate direct-sum obligation. -/
theorem full_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (w b : ℕ) (hb : 0<b) (hb2 : 2≤b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p := probability w x
    ‖(((finiteCodeWordMatrix (width w b hb) (full w b hb)-
      wireGate (width w b hb) (target w b hb)
        (Dyadic.realRotation (Dyadic.signedRoot false (1-p)) (Dyadic.signedRoot false p)))*inputColumns w b hb x) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12/((2^b : ℕ) : ℝ) := by
  let p := probability w x
  let U := wireGate (width w b hb) (target w b hb)
    (Dyadic.realRotation (Dyadic.signedRoot false (1-p)) (Dyadic.signedRoot false p))
  let M := finiteCodeWordMatrix (width w b hb)
    (Dyadic.rationalOAACode p false false (selector w b hb) (flagSlot w b hb) (target w b hb) (work w b hb))
  let E := Dyadic.workColumns (flagSlot w b hb) (work w b hb) (M-U)*
    Dyadic.workZeroProjector (selector w b hb) (flagSlot w b hb) (work w b hb)
  let F := workInput w b hb x
  have heq : (finiteCodeWordMatrix (width w b hb) (full w b hb)-U)*inputColumns w b hb x=E*F := by
    calc
      _ = (M-U)*inputColumns w b hb x := by
        rw [Matrix.sub_mul,Matrix.sub_mul,actual_eq_static_input w b hb x hv hu]
      _ = E*F := by
        dsimp only [E,F]
        rw [Matrix.mul_assoc,workInput_project,workInput_multiply]
  have hg : (F ⊗ₖ (1 : Matrix R R ℂ)).conjTranspose*(F ⊗ₖ (1 : Matrix R R ℂ))=1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,
      workInput_gram,Matrix.one_mul,Matrix.one_kronecker_one]
  have hn := gram_contraction (F ⊗ₖ (1 : Matrix R R ℂ)) hg
  have hk : (E*F) ⊗ₖ (1 : Matrix R R ℂ)=
      (E ⊗ₖ (1 : Matrix R R ℂ))*(F ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hp := probability_range w x hv hu
  have hold := Dyadic.rationalOAA_physical_reference_error (R:=R) p hp.1 hp.2 hb2 false false
    (selector w b hb) (selector_injective w b hb) (flagSlot w b hb) (target w b hb) (work w b hb)
    (layout w b hb) (work_capacity w b hb)
  change ‖((finiteCodeWordMatrix (width w b hb) (full w b hb)-U)*inputColumns w b hb x) ⊗ₖ
    (1 : Matrix R R ℂ)‖≤_
  calc
    _ = ‖(E ⊗ₖ (1 : Matrix R R ℂ))*(F ⊗ₖ (1 : Matrix R R ℂ))‖ := by rw [heq,hk]
    _ ≤ ‖E ⊗ₖ (1 : Matrix R R ℂ)‖ :=
      (Matrix.l2_opNorm_mul (E ⊗ₖ (1 : Matrix R R ℂ)) (F ⊗ₖ (1 : Matrix R R ℂ))).trans
        (mul_le_of_le_one_right (norm_nonneg (E ⊗ₖ (1 : Matrix R R ℂ))) hn)
    _ ≤ 12/((2^b : ℕ) : ℝ) := hold



theorem width_exact (w b : ℕ) (hb : 0<b) :
    width w b hb=2*w+scratch w b hb+16*b+19 := by
  simp only [width,sourceSize,tailSize,outputWidth,RegisteredCompare.nodes]
  omega

theorem amplify_resources (w b : ℕ) (hb : 0<b) (B : List FiniteGateCode)
    (hl : finiteWordLegal (width w b hb) B=true) :
    finiteWordLegal (width w b hb) (amplify w b hb B)=true ∧
      (amplify w b hb B).length=3*B.length+8*b+4*Dyadic.mcxCost b+18 := by
  have hr := Dyadic.reflectionCode_legal (selector w b hb) (flagSlot w b hb) (work w b hb)
    (layout w b hb).of_cons (work_capacity w b hb)
  have hi := finite_gate_word_paid_adjoint_semantics (width w b hb) B
    (Qatlib.Foundations.PureStateMath.Ket (pack w b hb (fun _ => false) (fun _ => false) (fun _ => false) false)) hl
  have hm : finiteWordLegal (width w b hb) (Dyadic.minusCode (target w b hb))=true := by
    simp [Dyadic.minusCode,Dyadic.zCode,finiteWordLegal,finiteCodeLegal,(target w b hb).isLt]
  constructor
  · simpa only [amplify,finiteWordLegal,List.all_append,Bool.and_eq_true] using
      ⟨⟨⟨⟨⟨hl,hr⟩,hi.1⟩,hr⟩,hl⟩,hm⟩
  · rw [amplify,List.length_append,List.length_append,List.length_append,List.length_append,
      List.length_append,hi.2.1,Dyadic.minusCode_length,
      Dyadic.reflectionCode_length _ _ _ (work_capacity w b hb)]
    omega

theorem full_resources (w b : ℕ) (hb : 0<b) :
    finiteWordLegal (width w b hb) (full w b hb)=true ∧
      QueryCount (finiteCodeCircuit (width w b hb) (full w b hb))=0 ∧
      GateCount (finiteCodeCircuit (width w b hb) (full w b hb))=(full w b hb).length ∧
      (full w b hb).length=2*(load w b hb).length+3*(select w b hb).length+14*b+4*Dyadic.mcxCost b+18 ∧
      (full w b hb).length≤2*(30*(256*b*(w+b+3)^2+10*w+65*b+65)+5*b+3)+
        3*(2400*(b+1)+736)+134*b+78 := by
  have ha := RegisteredArithmetic.resources w b hb (sourceEmbedding w b hb)
  have hs := RegisteredCompare.word_resources (label b) (fun j => field b (.boundary0 j))
    (fun j => field b (.boundary1 j)) (fun j => field b (.scale j))
    (compareEmbedding w b hb) (target w b hb) (target_compare_outside w b hb)
  have hi := finite_gate_word_paid_adjoint_semantics (width w b hb) (load w b hb)
    (Qatlib.Foundations.PureStateMath.Ket (pack w b hb (fun _ => false) (fun _ => false) (fun _ => false) false)) ha.1
  have hm := amplify_resources w b hb (middleBlock w b hb) (block_legal w b hb)
  have hB : (middleBlock w b hb).length=2*b+(select w b hb).length := by
    simp only [middleBlock,List.length_append,FixedAngle.labelFairWord_length]
    omega
  have hl : finiteWordLegal (width w b hb) (full w b hb)=true := by
    simpa only [full,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,hm.1⟩,hi.1⟩
  have he : (full w b hb).length=2*(load w b hb).length+3*(select w b hb).length+14*b+4*Dyadic.mcxCost b+18 := by
    rw [full,List.length_append,List.length_append,hi.2.1,hm.2,hB]
    omega
  have hA : (load w b hb).length≤30*(256*b*(w+b+3)^2+10*w+65*b+65)+5*b+3 := ha.2.2.2
  have hS : (select w b hb).length≤2400*(b+1)+736 := hs.2.2.2.2
  have hM : Dyadic.mcxCost b≤30*b+15 := by unfold Dyadic.mcxCost; split_ifs <;> omega
  exact ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,he,by rw [he]; omega⟩



/-- Exact coherent action across varying legal raw parameters, arbitrary finite
families and arbitrary selector/target vectors. This is an action identity;
the fixed-parameter quantitative error is not silently summed over sectors. -/
theorem full_coherent (w b : ℕ) (hb : 0<b) (T : Type) [Fintype T]
    (x : T → Reg (2*w)) (a : T → ℂ) (ψ : T → Qatlib.Foundations.PureStateMath.QState (Reg b × Bool))
    (hv : ∀ t, 0<booleanWordLSBValue w (booleanWordAdderRight w (x t)))
    (hu : ∀ t, booleanWordLSBValue w (booleanWordAdderLeft w (x t))≤
      booleanWordLSBValue w (booleanWordAdderRight w (x t))) :
    ApplyGate (finiteCodeWordMatrix (width w b hb) (full w b hb))
      (∑ t, a t • (columns w b hb (x t) (fun _ => false) *ᵥ ψ t)) =
      ∑ t, a t • (columns w b hb (x t) (fun _ => false) *ᵥ
        (smallOAA b (smallBlock b (probability w (x t))) *ᵥ ψ t)) := by
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mulVec_mulVec,full_columns w b hb (x t) (hv t) (hu t),← Matrix.mulVec_mulVec]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
