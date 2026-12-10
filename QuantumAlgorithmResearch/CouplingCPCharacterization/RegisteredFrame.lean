import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredArithmeticWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredNodeCounts
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSelectAdjoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRationalOAA
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual RR field loading, full registered SELECT, and paid field unloading
on one canonical overlapping physical layout. All selectors and both target
columns retain their phases. The complete H/OAA transport is separate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredArithmetic
open scoped BigOperators

def index (b : ℕ) : Field b → Fin (outputWidth b)
  | .cosine i => (((i.castAdd b).castAdd (b+1)).castAdd (b+1)).castAdd (b+1)
  | .sine i => (((Fin.natAdd b i).castAdd (b+1)).castAdd (b+1)).castAdd (b+1)
  | .boundary0 i => ((Fin.natAdd (b+b) i).castAdd (b+1)).castAdd (b+1)
  | .boundary1 i => (Fin.natAdd (b+b+(b+1)) i).castAdd (b+1)
  | .scale i => Fin.natAdd (b+b+(b+1)+(b+1)) i

@[simp] theorem address_index (b : ℕ) (f : Field b) : address b (index b f)=f := by
  cases f <;> simp only [index,address,Fin.addCases_left,Fin.addCases_right]

def dataWidth (b : ℕ) : ℕ := outputWidth b+(b+1)

def field (b : ℕ) (f : Field b) : Fin (dataWidth b) := (index b f).castAdd (b+1)

def label (b : ℕ) : Fin (b+1) → Fin (dataWidth b) := Fin.natAdd (outputWidth b)

def returned (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) : Reg (dataWidth b) :=
  Fin.addCases ((arithmetic w b hb).value x ∘ address b) (Fin.addCases y (fun _ : Fin 1 => false))

@[simp] theorem returned_field (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) (f : Field b) :
    returned w b hb x y (field b f)=(arithmetic w b hb).value x f := by
  simp [returned,field,Function.comp_def]

@[simp] theorem returned_label (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) :
    booleanWordLSBValue (b+1) (returned w b hb x y ∘ label b)=booleanWordLSBValue b y := by
  have hf : returned w b hb x y ∘ label b=Fin.addCases y (fun _ : Fin 1 => false) := by
    funext i
    simp [returned,label,Function.comp_def]
  rw [hf,boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value]
  simp

noncomputable def frame (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin L)
    (bg : Reg L) (x : Reg (2*w)) (y : Reg b) : Reg L :=
  wireContextExtend e bg (booleanDAGInput (dataWidth b) (RegisteredCompare.nodes (b+1)) 1
    (returned w b hb x y) (fun _ => false))

@[simp] theorem frame_data (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin L)
    (bg : Reg L) (x : Reg (2*w)) (y : Reg b) :
    RegisteredCompare.data e (frame w b hb e bg x y)=returned w b hb x y := by
  funext i
  rw [RegisteredCompare.data,frame,(wire_context_extend _ _ e bg).1]
  simp [booleanDAGInput,i.isLt]

theorem frame_clean (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin L)
    (bg : Reg L) (x : Reg (2*w)) (y : Reg b) :
    RegisteredCompare.Clean e (frame w b hb e bg x y) := by
  intro i
  rw [frame,(wire_context_extend _ _ e bg).1]
  have h0 : ¬dataWidth b+i.val<dataWidth b := by omega
  have h1 : dataWidth b+i.val<dataWidth b+RegisteredCompare.nodes (b+1) := by have := i.isLt; omega
  simp [booleanDAGInput,h0,h1]

@[simp] theorem frame_flag (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin L)
    (bg : Reg L) (x : Reg (2*w)) (y : Reg b) :
    frame w b hb e bg x y (RegisteredCompare.flag e)=false := by
  rw [RegisteredCompare.flag,frame,(wire_context_extend _ _ e bg).1]
  simp [booleanDAGInput]

def probability (w : ℕ) (x : Reg (2*w)) : ℚ :=
  (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
    (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)

theorem positive_scale (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    Dyadic.rationalE2 (probability w x) b false false=2^b := by
  have hp : 0≤probability w x := by dsimp [probability]; positivity
  have hvQ : (0 : ℚ)<booleanWordLSBValue w (booleanWordAdderRight w x) := by exact_mod_cast hv
  have hp1 : probability w x≤1 := (div_le_iff₀ hvQ).mpr (by
    simpa using (show (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)≤
      (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ) from by exact_mod_cast hu))
  have hpair := value_coefficients w b hb x hv hu
  change _=Dyadic.rationalPair (probability w x) b false false at hpair
  have hs : (0 : ℤ)≤(Dyadic.rationalPair (probability w x) b false false).2 := by
    rw [← hpair]
    positivity
  have hsum := Dyadic.countBins_sum (2^b)
    (Dyadic.rationalPair (probability w x) b false false).1
    (Dyadic.rationalPair (probability w x) b false false).2
    (Dyadic.dyadic_scale_even b (by omega))
    (Dyadic.rationalPair_abs_le _ hp hp1 b (by omega) false false)
    (Dyadic.rationalPair_even _ b false false)
  have hz : Dyadic.countBin3 (Dyadic.rationalPair (probability w x) b false false).2=0 :=
    Int.toNat_eq_zero.mpr (neg_nonpos.mpr hs)
  simpa only [Dyadic.rationalE2,hz,Nat.add_zero] using hsum

-- Actual graph-returned fields, all selector states and both target columns.
-- No expected-boundary/output certificate is an input.
theorem select_action (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin L)
    (bg : Reg L) (x : Reg (2*w)) (y : Reg b) (target : Fin L)
    (ht : RegisteredCompare.Outside e target)
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p := probability w x
    let k := Dyadic.selectKind (Dyadic.rationalE0 p b false false)
      (Dyadic.rationalE1 p b false false) (Dyadic.rationalE2 p b false false) (booleanWordLSBValue b y)
    ApplyGate (finiteCodeWordMatrix L (RegisteredCompare.word (label b)
      (fun j => field b (.boundary0 j)) (fun j => field b (.boundary1 j))
      (fun j => field b (.scale j)) e target)) (Qatlib.Foundations.PureStateMath.Ket (frame w b hb e bg x y)) =
      Dyadic.phaseSign k true (frame w b hb e bg x y target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update (frame w b hb e bg x y) target
          (frame w b hb e bg x y target ^^ decide (2≤k.val))) := by
  have he := value_boundaries w b hb x hv hu
  dsimp only at he
  have h0 : booleanWordLSBValue (b+1) (returned w b hb x y ∘ (fun j => field b (.boundary0 j)))=
      Dyadic.rationalE0 (probability w x) b false false := by simpa only [Function.comp_def,returned_field,probability] using he.1
  have h1 : booleanWordLSBValue (b+1) (returned w b hb x y ∘ (fun j => field b (.boundary1 j)))=
      Dyadic.rationalE1 (probability w x) b false false := by simpa only [Function.comp_def,returned_field,probability] using he.2.1
  have h2 : booleanWordLSBValue (b+1) (returned w b hb x y ∘ (fun j => field b (.scale j)))=
      Dyadic.rationalE2 (probability w x) b false false := by simpa only [Function.comp_def,returned_field,probability] using he.2.2
  have hp : 0≤probability w x := by dsimp [probability]; positivity
  have hvQ : (0 : ℚ)<booleanWordLSBValue w (booleanWordAdderRight w x) := by exact_mod_cast hv
  have hp1 : probability w x≤1 := (div_le_iff₀ hvQ).mpr (by
    simpa using (show (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)≤
      (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ) from by exact_mod_cast hu))
  have hord := Dyadic.rational_endpoints _ hp hp1 b (by omega) false false
  have hlt : booleanWordLSBValue b y<2^b := (bitVecEquiv b (fun j => y (Fin.rev j))).isLt
  have h := RegisteredCompare.word_kind_action (label b)
    (fun j => field b (.boundary0 j)) (fun j => field b (.boundary1 j)) (fun j => field b (.scale j))
    e target ht (frame w b hb e bg x y) (frame_clean w b hb e bg x y) (frame_flag w b hb e bg x y)
    (by simpa only [frame_data,h0,h1] using hord.1)
    (by simpa only [frame_data,returned_label,h2,positive_scale w b hb x hv hu] using hlt)
  simpa only [frame_data,h0,h1,h2,returned_label] using h



attribute [local irreducible] arithmetic

private def join {m n : ℕ} (a : Reg m) (d : Reg n) : Reg (m+n) := fun i =>
  if h : i.val < m then a ⟨i.val,h⟩ else d ⟨i.val-m,by have := i.isLt; omega⟩
private theorem join_left {m n : ℕ} (a : Reg m) (d : Reg n) (i : Fin m) :
    join a d (i.castAdd n)=a i := by simp [join,i.isLt]
private theorem join_right {m n : ℕ} (a : Reg m) (d : Reg n) (i : Fin n) :
    join a d (Fin.natAdd m i)=d i := by simp [join]
private theorem join_eq {m n : ℕ} (a : Reg m) (d : Reg n) : join a d=Fin.addCases a d := by
  funext i
  exact Fin.addCases (fun j => by simp only [join_left,Fin.addCases_left])
    (fun j => by simp only [join_right,Fin.addCases_right]) i

-- Canonical overlap: A output fields are exactly the comparator input fields.
def scratch (w b : ℕ) (hb : 0<b) : ℕ := (arithmetic w b hb).nodes

/-- Exact layout metadata, evaluated without constructing either root graph.
This does not change the graph or its word, whose construction is still paid. -/
def scratchNodes (w b : ℕ) : ℕ :=
  2*RegisteredNodeCounts.rootNodes (2+w) b+10*w+65*b+61

theorem scratch_eq_nodes (w b : ℕ) (hb : 0<b) :
    scratch w b hb=scratchNodes w b := by
  rw [scratch,nodes_arithmetic,RegisteredNodeCounts.rootProgram_nodes]
  rfl

private def scratchImpl (w b : ℕ) (_hb : 0<b) : ℕ := scratchNodes w b

@[csimp] private theorem scratch_compiler_eq : @scratch=@scratchImpl := by
  funext w b hb
  exact scratch_eq_nodes w b hb

def sourceSize (w b : ℕ) (hb : 0<b) : ℕ := 2*w+scratch w b hb+outputWidth b
def tailSize (b : ℕ) : ℕ := (b+1)+RegisteredCompare.nodes (b+1)+2
def width (w b : ℕ) (hb : 0<b) : ℕ := sourceSize w b hb+tailSize b

def sourceEmbedding (w b : ℕ) (hb : 0<b) : Fin (sourceSize w b hb) ↪ Fin (width w b hb) :=
  ⟨Fin.castAdd (tailSize b),Fin.castAdd_injective (sourceSize w b hb) (tailSize b)⟩

def compareEmbedding (w b : ℕ) (hb : 0<b) :
    Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin (width w b hb) :=
  ⟨fun i => ⟨2*w+scratch w b hb+i.val,by
    have := i.isLt
    dsimp [width,sourceSize,tailSize,dataWidth] at *
    omega⟩,by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    change 2*w+scratch w b hb+i.val=2*w+scratch w b hb+j.val at h
    omega⟩

/-- Compute the original comparator offset before creating its address
closure. Every address is unchanged; bounds and injectivity are inherited
from the original embedding and are erased during execution. -/
def compareEmbeddingFast (w b : ℕ) (hb : 0<b) :
    Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1) ↪ Fin (width w b hb) :=
  let offset := 2*w+scratch w b hb
  ⟨fun i => ⟨offset+i.val,by
    change 2*w+scratch w b hb+i.val < width w b hb
    exact (compareEmbedding w b hb i).isLt⟩,by
    intro i j hij
    apply (compareEmbedding w b hb).injective
    apply Fin.ext
    change 2*w+scratch w b hb+i.val = 2*w+scratch w b hb+j.val
    have hv := congrArg Fin.val hij
    change 2*w+scratch w b hb+i.val = 2*w+scratch w b hb+j.val at hv
    exact hv⟩

theorem compareEmbeddingFast_eq (w b : ℕ) (hb : 0<b) :
    compareEmbeddingFast w b hb = compareEmbedding w b hb := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  rfl

/-- Safe compiler replacement by equality of the complete dependent function;
the original definition, FQN and generated equations remain available. -/
@[csimp] theorem compareEmbedding_csimp : @compareEmbedding = @compareEmbeddingFast := by
  funext w b hb
  exact (compareEmbeddingFast_eq w b hb).symm

def target (w b : ℕ) (hb : 0<b) : Fin (width w b hb) :=
  ⟨width w b hb-1,by dsimp [width,tailSize]; omega⟩

def pack (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) : Reg (width w b hb) :=
  join (booleanDAGInput (2*w) (scratch w b hb) (outputWidth b) x z)
    (join (m:=(b+1)+RegisteredCompare.nodes (b+1)+1) (n:=1) (booleanDAGInput (b+1) (RegisteredCompare.nodes (b+1)) 1
      (join y (fun _ : Fin 1 => false)) (fun _ => false)) (fun _ : Fin 1 => t))

theorem source_extend (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z z' : Reg (outputWidth b))
    (y : Reg b) (t : Bool) :
    wireContextExtend (sourceEmbedding w b hb) (pack w b hb x z y t)
      (booleanDAGInput (2*w) (scratch w b hb) (outputWidth b) x z')=pack w b hb x z' y t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (sourceEmbedding w b hb) _ _ ((sourceEmbedding w b hb) j)=_
    rw [(wire_context_extend _ _ (sourceEmbedding w b hb) (pack w b hb x z y t)).1]
    simp only [pack,join_left]
  · rw [(wire_context_extend _ _ (sourceEmbedding w b hb) (pack w b hb x z y t)).2.1]
    · simp only [pack,join_right]
    · rintro ⟨k,hk⟩
      have he := congrArg Fin.val hk
      have hk' := k.isLt
      change k.val=sourceSize w b hb+j.val at he
      omega

theorem source_load (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width w b hb)
      (RegisteredArithmetic.code w b hb (sourceEmbedding w b hb))) (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) y t)) =
      Qatlib.Foundations.PureStateMath.Ket (pack w b hb x ((arithmetic w b hb).value x ∘ address b) y t) := by
  have h := grandBooleanCode_basis (arithmetic w b hb).graph
    ((arithmetic w b hb).out ∘ address b) (sourceEmbedding w b hb)
    (pack w b hb x (fun _ => false) y t) x (fun _ => false)
  have ho : booleanDAGOutput (arithmetic w b hb).graph ((arithmetic w b hb).out ∘ address b) x
      (fun _ => false)=(arithmetic w b hb).value x ∘ address b := by
    funext j
    exact Bool.false_xor _
  rw [ho] at h
  change ApplyGate (finiteCodeWordMatrix (width w b hb)
    (RegisteredArithmetic.code w b hb (sourceEmbedding w b hb)))
    (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (sourceEmbedding w b hb) (pack w b hb x (fun _ => false) y t)
      (booleanDAGInput (2*w) (scratch w b hb) (outputWidth b) x (fun _ => false)))) =
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (sourceEmbedding w b hb) (pack w b hb x (fun _ => false) y t)
      (booleanDAGInput (2*w) (scratch w b hb) (outputWidth b) x
        ((arithmetic w b hb).value x ∘ address b))) at h
  rw [source_extend,source_extend] at h
  exact h

theorem pack_compare (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) (i : Fin (dataWidth b+RegisteredCompare.nodes (b+1)+1)) :
    pack w b hb x z y t (compareEmbedding w b hb i)=
      booleanDAGInput (dataWidth b) (RegisteredCompare.nodes (b+1)) 1
        (Fin.addCases z (Fin.addCases y (fun _ : Fin 1 => false))) (fun _ => false) i := by
  have hi : i.val<outputWidth b+(b+1)+RegisteredCompare.nodes (b+1)+1 := i.isLt
  change pack w b hb x z y t ⟨2*w+scratch w b hb+i.val,_⟩=_
  rw [← join_eq,← join_eq]
  dsimp only [pack,join,booleanDAGInput,Fin.val_mk,sourceSize,dataWidth,tailSize]
  split_ifs
  all_goals first | omega | rfl | (congr 1; apply Fin.ext; dsimp; omega)



theorem target_compare_outside (w b : ℕ) (hb : 0<b) :
    RegisteredCompare.Outside (compareEmbedding w b hb) (target w b hb) := by
  intro i h
  have he := congrArg Fin.val h
  change 2*w+scratch w b hb+i.val=width w b hb-1 at he
  have hi := i.isLt
  dsimp only [width,sourceSize,tailSize,dataWidth] at he hi
  omega

theorem target_source_outside (w b : ℕ) (hb : 0<b) :
    ∀ i, sourceEmbedding w b hb i≠target w b hb := by
  intro i h
  have he := congrArg Fin.val h
  change i.val=width w b hb-1 at he
  have hi := i.isLt
  dsimp only [width,tailSize] at he
  omega

theorem pack_target (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) : pack w b hb x z y t (target w b hb)=t := by
  have he : target w b hb=Fin.natAdd (sourceSize w b hb)
      (Fin.natAdd ((b+1)+RegisteredCompare.nodes (b+1)+1) (0 : Fin 1)) := by
    apply Fin.ext
    dsimp only [target,width,tailSize,Fin.val_mk,Fin.val_natAdd]
    omega
  rw [he]
  simp only [pack,sourceSize,tailSize,join_right]

theorem pack_update_target (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t t' : Bool) :
    Function.update (pack w b hb x z y t) (target w b hb) t'=pack w b hb x z y t' := by
  classical
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · calc
      _ = pack w b hb x z y t (Fin.castAdd (tailSize b) j) :=
        Function.update_of_ne (target_source_outside w b hb j) _ _
      _ = _ := by simp only [pack,sourceSize,tailSize,join_left]
  · refine Fin.addCases (m:=(b+1)+RegisteredCompare.nodes (b+1)+1) (n:=1) (fun k => ?_) (fun k => ?_) j
    · have hn : Fin.natAdd (sourceSize w b hb) (k.castAdd 1)≠target w b hb := by
        intro h
        have he := congrArg Fin.val h
        change sourceSize w b hb+k.val=width w b hb-1 at he
        have hk := k.isLt
        dsimp only [width,tailSize] at he
        omega
      calc
        _ = pack w b hb x z y t (Fin.natAdd (sourceSize w b hb) (k.castAdd 1)) :=
          Function.update_of_ne hn _ _
        _ = _ := by simp only [pack,sourceSize,tailSize,join_right,join_left]
    · have he : Fin.natAdd (sourceSize w b hb)
          (Fin.natAdd ((b+1)+RegisteredCompare.nodes (b+1)+1) k)=target w b hb := by
        apply Fin.ext
        have hk := k.isLt
        dsimp only [target,width,tailSize,Fin.val_mk,Fin.val_natAdd]
        omega
      calc
        _ = Function.update (pack w b hb x z y t) (target w b hb) t' (target w b hb) :=
          congrArg (Function.update (pack w b hb x z y t) (target w b hb) t') he
        _ = t' := Function.update_self _ _ _
        _ = pack w b hb x z y t' (target w b hb) := (pack_target w b hb x z y t').symm
        _ = _ := congrArg (pack w b hb x z y t') he.symm

theorem frame_pack (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) (t : Bool) :
    let z := (arithmetic w b hb).value x ∘ address b
    frame w b hb (compareEmbedding w b hb) (pack w b hb x z y t) x y=pack w b hb x z y t := by
  dsimp only
  funext i
  by_cases hi : ∃ j, compareEmbedding w b hb j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [frame,(wire_context_extend _ _ (compareEmbedding w b hb) _).1,pack_compare]
    rfl
  · exact (wire_context_extend _ _ (compareEmbedding w b hb) _).2.1 _ i hi

-- Real A prefix, no field certificate: after source_load, SELECT reads exactly
-- those copied outputs, while target is outside both physical banks.
theorem select_loaded (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) (t : Bool)
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let z := (arithmetic w b hb).value x ∘ address b
    let p := probability w x
    let k := Dyadic.selectKind (Dyadic.rationalE0 p b false false)
      (Dyadic.rationalE1 p b false false) (Dyadic.rationalE2 p b false false) (booleanWordLSBValue b y)
    ApplyGate (finiteCodeWordMatrix (width w b hb) (RegisteredCompare.word (label b)
      (fun j => field b (.boundary0 j)) (fun j => field b (.boundary1 j)) (fun j => field b (.scale j))
      (compareEmbedding w b hb) (target w b hb))) (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x z y t)) =
      Dyadic.phaseSign k true t • Qatlib.Foundations.PureStateMath.Ket (pack w b hb x z y (t ^^ decide (2≤k.val))) := by
  have h := select_action w b hb (compareEmbedding w b hb)
    (pack w b hb x ((arithmetic w b hb).value x ∘ address b) y t) x y (target w b hb)
    (target_compare_outside w b hb) hv hu
  simpa only [frame_pack,pack_target,pack_update_target] using h



def load (w b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  RegisteredArithmetic.code w b hb (sourceEmbedding w b hb)

def select (w b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  RegisteredCompare.word (label b) (fun j => field b (.boundary0 j))
    (fun j => field b (.boundary1 j)) (fun j => field b (.scale j))
    (compareEmbedding w b hb) (target w b hb)

def word (w b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  load w b hb ++ select w b hb ++ finiteWordAdjoint (load w b hb)

theorem source_unload (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width w b hb) (finiteWordAdjoint (load w b hb)))
      (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x ((arithmetic w b hb).value x ∘ address b) y t)) =
      Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) y t) := by
  have hl := (RegisteredArithmetic.resources w b hb (sourceEmbedding w b hb)).1
  have hu : (finiteCodeWordMatrix (width w b hb) (load w b hb)).conjTranspose *
      finiteCodeWordMatrix (width w b hb) (load w b hb)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have h := congrArg (ApplyGate (finiteCodeWordMatrix (width w b hb) (load w b hb)).conjTranspose)
    (source_load w b hb x y t)
  change ApplyGate (finiteCodeWordMatrix (width w b hb) (load w b hb)).conjTranspose
    (ApplyGate (finiteCodeWordMatrix (width w b hb) (load w b hb))
      (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) y t)))=_ at h
  rw [← applyGate_mul,hu,applyGate_one] at h
  rw [finiteWordMatrix_adjoint (width w b hb) (load w b hb) hl]
  exact h.symm

theorem basis (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (y : Reg b) (t : Bool)
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p := probability w x
    let k := Dyadic.selectKind (Dyadic.rationalE0 p b false false)
      (Dyadic.rationalE1 p b false false) (Dyadic.rationalE2 p b false false) (booleanWordLSBValue b y)
    ApplyGate (finiteCodeWordMatrix (width w b hb) (word w b hb))
      (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) y t)) =
      Dyadic.phaseSign k true t • Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) y (t ^^ decide (2≤k.val))) := by
  rw [word,finiteWordMatrix_append,finiteWordMatrix_append,applyGate_mul,applyGate_mul]
  rw [show ApplyGate (finiteCodeWordMatrix (width w b hb) (load w b hb))
    (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x (fun _ => false) y t))=_ from source_load w b hb x y t]
  rw [show ApplyGate (finiteCodeWordMatrix (width w b hb) (select w b hb))
    (Qatlib.Foundations.PureStateMath.Ket (pack w b hb x ((arithmetic w b hb).value x ∘ address b) y t))=_ from
      select_loaded w b hb x y t hv hu]
  rw [reflectionApplyGate_smul,source_unload]

theorem word_resources (w b : ℕ) (hb : 0<b) :
    finiteWordLegal (width w b hb) (word w b hb)=true ∧
      QueryCount (finiteCodeCircuit (width w b hb) (word w b hb))=0 ∧
      GateCount (finiteCodeCircuit (width w b hb) (word w b hb))=(word w b hb).length ∧
      (word w b hb).length=2*(load w b hb).length+(select w b hb).length ∧
      (word w b hb).length≤
        2*(30*(256*b*(w+b+3)^2+10*w+65*b+65)+5*b+3)+2400*(b+1)+736 := by
  have ha := RegisteredArithmetic.resources w b hb (sourceEmbedding w b hb)
  have hs := RegisteredCompare.word_resources (label b) (fun j => field b (.boundary0 j))
    (fun j => field b (.boundary1 j)) (fun j => field b (.scale j))
    (compareEmbedding w b hb) (target w b hb) (target_compare_outside w b hb)
  have hi := finite_gate_word_paid_adjoint_semantics (width w b hb) (load w b hb)
    (Qatlib.Foundations.PureStateMath.Ket (pack w b hb (fun _ => false) (fun _ => false) (fun _ => false) false)) ha.1
  have hl : finiteWordLegal (width w b hb) (word w b hb)=true := by
    simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,hs.1⟩,hi.1⟩
  have he : (word w b hb).length=2*(load w b hb).length+(select w b hb).length := by
    simp only [word,List.length_append,hi.2.1]
    omega
  have hA : (load w b hb).length≤30*(256*b*(w+b+3)^2+10*w+65*b+65)+5*b+3 := ha.2.2.2
  have hS : (select w b hb).length≤2400*(b+1)+736 := hs.2.2.2.2
  exact ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,he,by
    rw [he]
    omega⟩


def selector (w b : ℕ) (hb : 0<b) (j : Fin b) : Fin (width w b hb) :=
  compareEmbedding w b hb ((Fin.natAdd (outputWidth b) (j.castAdd 1)).castAdd (RegisteredCompare.nodes (b+1)+1))

theorem pack_selector (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t : Bool) (j : Fin b) : pack w b hb x z y t (selector w b hb j)=y j := by
  rw [selector,pack_compare]
  have hj : outputWidth b+j.val<dataWidth b := by dsimp [dataWidth]; have := j.isLt; omega
  simp only [booleanDAGInput,Fin.val_castAdd,Fin.val_natAdd,dif_pos hj]
  change Fin.addCases z (Fin.addCases y (fun _ : Fin 1 => false))
    (Fin.natAdd (outputWidth b) (j.castAdd 1))=y j
  rw [Fin.addCases_right,Fin.addCases_left]

theorem pack_injective (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b)) :
    Function.Injective (fun v : Reg b × Bool => pack w b hb x z v.1 v.2) := by
  intro v r h
  apply Prod.ext
  · funext j
    simpa only [pack_selector] using congrFun h (selector w b hb j)
  · simpa only [pack_target] using congrFun h (target w b hb)


theorem pack_update_selector (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) (z : Reg (outputWidth b))
    (y : Reg b) (t v : Bool) (j : Fin b) :
    Function.update (pack w b hb x z y t) (selector w b hb j) v=
      pack w b hb x z (Function.update y j v) t := by
  classical
  have hv : (selector w b hb j).val=sourceSize w b hb+j.val := by
    dsimp [selector,compareEmbedding,sourceSize]
    omega
  funext i
  by_cases hi : i=selector w b hb j
  · subst i
    rw [Function.update_self,pack_selector,Function.update_self]
  · rw [Function.update_of_ne hi]
    dsimp only [pack,join,booleanDAGInput,Fin.val_mk,sourceSize,tailSize]
    split_ifs
    all_goals
      first
      | rfl
      | symm
        apply Function.update_of_ne
        intro he
        apply hi
        apply Fin.ext
        have h := congrArg Fin.val he
        change i.val-sourceSize w b hb=j.val at h
        dsimp only [sourceSize] at hv h
        omega


end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
