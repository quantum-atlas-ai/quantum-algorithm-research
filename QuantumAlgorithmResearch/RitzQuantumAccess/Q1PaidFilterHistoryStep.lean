import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterSquare
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPositivePower
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! single history step. Only graph nodes start zero;
the complete raw data and every history flag are arbitrary. FreshPositivePower
is used solely for mathematical freshLift semantics, never its macro fees. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterHistoryStep
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false
abbrev width {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) := W+p.nodes+d
def address {W d : ℕ} (p : BooleanDAGWord W 1) (z : Reg d × Reg W) : Reg (width p d) :=
  booleanDAGInput W p.nodes d z.2 z.1
def dataWires {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) : Fin W ↪ Fin (width p d) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; dsimp only [width]; omega⟩,
    by intro i j h; exact Fin.ext (congrArg (fun z : Fin (width p d) => z.val) h)⟩
def flagWire {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) : Fin (width p d) :=
  ⟨W+p.nodes+j.val,by have := j.isLt; dsimp only [width]; omega⟩
def checkerWires {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) :
    Fin (W+p.nodes+1) ↪ Fin (width p d) :=
  ⟨(fun i => if hi : i.val<W+p.nodes then ⟨i.val,by have := j.isLt; dsimp only [width]; omega⟩
    else flagWire p j),by
    intro a b h; apply Fin.ext
    have hv := congrArg (fun z : Fin (width p d) => z.val) h
    have ha := a.isLt; have hb := b.isLt
    dsimp only at hv
    by_cases ha0 : a.val<W+p.nodes <;> by_cases hb0 : b.val<W+p.nodes
    · simpa only [dif_pos ha0,dif_pos hb0] using hv
    · simp only [dif_pos ha0,dif_neg hb0,flagWire] at hv; omega
    · simp only [dif_neg ha0,dif_pos hb0,flagWire] at hv; omega
    · omega⟩
noncomputable def H {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) :
    Matrix (Reg (width p d)) (Reg d × Reg W) ℂ := finiteBasisPadding (address p)
noncomputable def oldSteps {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p d)) := gs.map (knownWireGateMap (dataWires p d))
noncomputable def checkSteps {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) :
    List (ReflectionGate (width p d)) :=
  (PaidFilterSquare.checkSteps p).map (knownWireGateMap (checkerWires p j))
noncomputable def steps {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p d)) := oldSteps p d gs ++ checkSteps p j
noncomputable def V {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) :
    Matrix (Bool × Reg W) (Bool × Reg W) ℂ := fun y x =>
  if y.1 = (x.1 ^^ PaidFilterSquare.bit p y.2) then reflectionProgramMatrix gs y.2 x.2 else 0

theorem address_data {W d : ℕ} (p : BooleanDAGWord W 1) (h : Reg d) (x : Reg W) (i : Fin W) :
    address p (h,x) (dataWires p d i)=x i := by
  simp [address,booleanDAGInput,dataWires,i.isLt]
theorem address_flag {W d : ℕ} (p : BooleanDAGWord W 1) (h : Reg d) (x : Reg W) (j : Fin d) :
    address p (h,x) (flagWire p j)=h j := by
  have h0 : ¬W+p.nodes+j.val<W := by omega
  have h1 : ¬W+p.nodes+j.val<W+p.nodes := by omega
  simp [address,booleanDAGInput,flagWire,h0,h1]
theorem address_injective {W d : ℕ} (p : BooleanDAGWord W 1) : Function.Injective (address (d:=d) p) := by
  rintro ⟨h,x⟩ ⟨h',x'⟩ he
  have hx : x=x' := by funext i; simpa only [address_data] using congrFun he (dataWires p d i)
  have hh : h=h' := by funext i; simpa only [address_flag] using congrFun he (flagWire p i)
  exact Prod.ext hh hx
theorem H_isometry {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) : (H p d)ᴴ*H p d=1 :=
  finiteBasisPadding_isometry (address p) (address_injective p)

private theorem extend_read {a L : ℕ} (f : Fin a ↪ Fin L) (s : Reg L) :
    wireContextExtend f s (fun i => s (f i))=s := by
  funext z; by_cases hz : ∃ i, f i=z
  · obtain ⟨i,rfl⟩ := hz; exact (wire_context_extend a L f s).1 _ i
  · exact (wire_context_extend a L f s).2.1 _ z hz
private theorem data_extend {W d : ℕ} (p : BooleanDAGWord W 1) (h : Reg d) (x : Reg W) :
    wireContextExtend (dataWires p d) (address p (h,fun _ => false)) x=address p (h,x) := by
  funext z
  by_cases hz : z.val<W
  · let i : Fin W := ⟨z.val,hz⟩
    have he : dataWires p d i=z := Fin.ext rfl
    rw [←he,(wire_context_extend _ _ _ _).1,address_data]
  · have ho : ¬∃ i, dataWires p d i=z := by
      rintro ⟨i,hi⟩; have hv := congrArg Fin.val hi; have := i.isLt; change i.val=z.val at hv; omega
    rw [(wire_context_extend _ _ _ _).2.1 _ z ho]
    simp [address,booleanDAGInput,hz]
private theorem read_checker {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) (h : Reg d) (x : Reg W) :
    (fun i => address p (h,x) (checkerWires p j i))=booleanDAGInput W p.nodes 1 x (fun _ => h j) := by
  funext i
  by_cases hi : i.val<W+p.nodes
  · simp only [checkerWires,Function.Embedding.coeFn_mk,dif_pos hi,address,booleanDAGInput]
  · have h0 : ¬i.val<W := by omega
    have ha : ¬W+p.nodes+j.val<W := by omega
    have hb : ¬W+p.nodes+j.val<W+p.nodes := by omega
    simp [checkerWires,hi,address,booleanDAGInput,flagWire,h0,ha,hb]
private theorem address_update {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (h : Reg d) (x : Reg W) (b : Bool) :
    Function.update (address p (h,x)) (flagWire p j) b=address p (Function.update h j b,x) := by
  funext z; by_cases hz : z=flagWire p j
  · subst z; simp only [Function.update_self,address_flag]
  · have hn : z.val≠W+p.nodes+j.val := by intro hv; apply hz; exact Fin.ext hv
    rw [Function.update_of_ne hz]
    by_cases h0 : z.val<W
    · simp [address,booleanDAGInput,h0]
    · by_cases h1 : z.val<W+p.nodes
      · simp [address,booleanDAGInput,h0,h1]
      · have hne : (⟨z.val-(W+p.nodes),by have := z.isLt; dsimp only [width] at this; omega⟩ : Fin d)≠j := by
          intro he
          have hv : z.val-(W+p.nodes)=j.val := congrArg (fun r : Fin d => r.val) he
          have heq : z.val=W+p.nodes+j.val := by omega
          exact hn heq
        simp [address,booleanDAGInput,h0,h1,Function.update_of_ne hne]
private theorem input_update {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) (a b : Bool) :
    Function.update (booleanDAGInput W p.nodes 1 x (fun _ => a)) (Fin.last (W+p.nodes)) b=
      booleanDAGInput W p.nodes 1 x (fun _ => b) := by
  funext i; by_cases hi : i=Fin.last (W+p.nodes)
  · subst i; have hn : ¬W+p.nodes<W := by omega
    simp [booleanDAGInput,hn]
  · have h1 : i.val<W+p.nodes := by
      have := i.isLt
      by_contra hh
      apply hi
      apply Fin.ext
      change i.val=W+p.nodes
      omega
    rw [Function.update_of_ne hi]
    by_cases h0 : i.val<W
    · simp [booleanDAGInput,h0]
    · simp [booleanDAGInput,h0,h1]

theorem checker_basis {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) (h : Reg d) (x : Reg W) :
    reflectionProgramMatrix (checkSteps p j) *ᵥ Qatlib.Foundations.PureStateMath.Ket (address p (h,x))=
      Qatlib.Foundations.PureStateMath.Ket (address p (Function.update h j (h j ^^ PaidFilterSquare.bit p x),x)) := by
  let f := checkerWires p j
  let a := booleanDAGInput W p.nodes 1 x (fun _ => h j)
  let b := h j ^^ PaidFilterSquare.bit p x
  have he : wireContextExtend f (address p (h,x)) a=address p (h,x) := by
    change wireContextExtend (checkerWires p j) (address p (h,x))
      (booleanDAGInput W p.nodes 1 x (fun _ => h j))=address p (h,x)
    rw [←read_checker p j h x]; exact extend_read f _
  have ho : f (Fin.last (W+p.nodes))=flagWire p j := by simp [f,checkerWires]
  have ht : wireContextExtend f (address p (h,x)) (booleanDAGInput W p.nodes 1 x (fun _ => b))=
      address p (Function.update h j b,x) := by
    rw [←input_update p x (h j) b,←wire_context_update,he,ho,address_update]
  have hr := boolean_dag_basis p.graph p.output x (fun _ => h j)
  have hh : booleanDAGOutput p.graph p.output x (fun _ => h j)=(fun _ => b) := by
    funext k; have hk : k=0 := Subsingleton.elim _ _; subst k; rfl
  rw [hh] at hr
  change Run 1 (reflectionCompile (PaidFilterSquare.checkSteps p)) (Qatlib.Foundations.PureStateMath.Ket a)=
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes 1 x (fun _ => b)) at hr
  have hm := wire_context_program (W+p.nodes+1) (width p d) f (address p (h,x))
    (PaidFilterSquare.checkSteps p) (boolean_dag_resources p.graph p.output).1 (Qatlib.Foundations.PureStateMath.Ket a)
  rw [wire_context_ket,he,hr,wire_context_ket,ht] at hm
  simpa only [checkSteps,f,run_reflectionCompile,ApplyGate,b] using hm

theorem old_basis {W d : ℕ} (p : BooleanDAGWord W 1) (h : Reg d) (x : Reg W)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (oldSteps p d gs) *ᵥ Qatlib.Foundations.PureStateMath.Ket (address p (h,x))=
      ∑ y : Reg W, reflectionProgramMatrix gs y x • Qatlib.Foundations.PureStateMath.Ket (address p (h,y)) := by
  have hm := wire_context_program W (width p d) (dataWires p d) (address p (h,fun _ => false)) gs hgs (Qatlib.Foundations.PureStateMath.Ket x)
  rw [wire_context_ket,data_extend] at hm
  simpa [oldSteps,run_reflectionCompile,ApplyGate,wireContextEmbed,data_extend,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hm

private theorem fresh_entry {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (h g : Reg d) (x y : Reg W) :
    Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (V p gs) (g,y) (h,x)=
      if g=Function.update h j (h j ^^ PaidFilterSquare.bit p y) then reflectionProgramMatrix gs y x else 0 := by
  by_cases hg : g=Function.update h j (h j ^^ PaidFilterSquare.bit p y)
  · subst g
    have hs : ∀ k : Fin d, k≠j → Function.update h j (h j ^^ PaidFilterSquare.bit p y) k=h k := by
      intro k hk; exact Function.update_of_ne hk _ _
    simp [Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift,V]
    intro k hk hne
    exact False.elim (hne (hs k hk))
  · have hn : ¬((∀ k : Fin d, k≠j → g k=h k) ∧ g j = (h j ^^ PaidFilterSquare.bit p y)) := by
      rintro ⟨hs,hj⟩; apply hg; funext k
      by_cases hk : k=j
      · subst k; simp only [Function.update_self]; exact hj
      · rw [Function.update_of_ne hk]; exact hs k hk
    by_cases hs : ∀ k : Fin d, k≠j → g k=h k
    · by_cases hj : g j = (h j ^^ PaidFilterSquare.bit p y)
      · exact False.elim (hn ⟨hs,hj⟩)
      · simp [Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift,V,hj,hg]
    · simp [Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift,hs,hg]

theorem step_basis {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (h : Reg d) (x : Reg W) :
    reflectionProgramMatrix (steps p j gs) *ᵥ Qatlib.Foundations.PureStateMath.Ket (address p (h,x))=
      ∑ y : Reg W, reflectionProgramMatrix gs y x •
        Qatlib.Foundations.PureStateMath.Ket (address p (Function.update h j (h j ^^ PaidFilterSquare.bit p y),y)) := by
  rw [steps,reflectionProgramMatrix_append,←Matrix.mulVec_mulVec,old_basis p h x gs hgs,Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul,checker_basis]

/-- Complete graph-clean frame intertwining, with every history flag and
every original raw data/work bit arbitrary. No oracle/corner is supplied. -/
theorem step_intertwine {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (steps p j gs)*H p d=H p d*Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (V p gs) := by
  ext z hx
  rcases hx with ⟨h,x⟩
  have hl : (reflectionProgramMatrix (steps p j gs)*H p d) z (h,x)=
      (reflectionProgramMatrix (steps p j gs) *ᵥ Qatlib.Foundations.PureStateMath.Ket (address p (h,x))) z := by
    simp [H,finiteBasisPadding,Matrix.mul_apply,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [hl,step_basis p j gs hgs h x]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [fresh_entry,H,finiteBasisPadding]
  rw [Finset.sum_eq_single (Function.update h j (h j ^^ PaidFilterSquare.bit p y))]
  · simp [mul_comm]
  · intro g _ hg; simp [hg]
  · simp

theorem resources {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionLegal (steps p j gs) ∧ (steps p j gs).length=gs.length+(PaidFilterSquare.checkSteps p).length ∧
      (steps p j gs).length ≤ gs.length+30*p.nodes+1 ∧
      QueryCount (reflectionCompile (steps p j gs))=0 ∧
      GateCount (reflectionCompile (steps p j gs))=(steps p j gs).length ∧
      reflectionProgramMatrix (steps p j gs) ∈ Matrix.unitaryGroup (Reg (width p d)) ℂ := by
  have hc := boolean_dag_resources p.graph p.output
  have hl : reflectionLegal (steps p j gs) := by
    simp only [steps,reflectionLegal_append]
    exact ⟨knownWireMapList_legal _ _ hgs,knownWireMapList_legal _ _ hc.1⟩
  have hn : (steps p j gs).length=gs.length+(PaidFilterSquare.checkSteps p).length := by
    simp only [steps,oldSteps,checkSteps,List.length_append,List.length_map]
  refine ⟨hl,hn,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,reflectionProgramMatrix_unitary _ hl⟩
  have hb : (PaidFilterSquare.checkSteps p).length ≤ 30*p.nodes+1 := hc.2.1
  omega

end QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterHistoryStep
