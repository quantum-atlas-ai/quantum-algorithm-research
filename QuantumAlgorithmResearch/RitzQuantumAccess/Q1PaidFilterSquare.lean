import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.WalkFind.SearchAlgorithm.FiniteBasisPadding
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! elementary paid-filter square. The actual checker's
invalid-bit specification is a GENERIC premise, not a completed Ritz code
predicate. Only the successful clean-frame corner is squared. The entire
shared U register and all failure branches are retained. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterSquare
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

abbrev width {W : ℕ} (p : BooleanDAGWord W 1) : ℕ := W+p.nodes+1
def oldWires {W : ℕ} (p : BooleanDAGWord W 1) : Fin W ↪ Fin (width p) :=
  ⟨fun j => ⟨j.val,by have := j.isLt; unfold width; omega⟩,
    by intro i j h; exact Fin.ext (congrArg (fun z : Fin (width p) => z.val) h)⟩
def pad {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) : Reg (width p) :=
  booleanDAGInput W p.nodes 1 x (fun _ => false)
noncomputable def padFrame {W : ℕ} (p : BooleanDAGWord W 1) :
    Matrix (Reg (width p)) (Reg W) ℂ := finiteBasisPadding (pad p)
def bit {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) : Bool :=
  booleanDAGValue p.graph x (p.output 0)
noncomputable def oldSteps {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p)) :=
  gs.map (knownWireGateMap (oldWires p))
noncomputable def checkSteps {W : ℕ} (p : BooleanDAGWord W 1) :
    List (ReflectionGate (width p)) :=
  booleanDAGSteps p.graph p.output
noncomputable def steps {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p)) :=
  oldSteps p gs ++ checkSteps p ++ oldSteps p gs
noncomputable def codeFrame {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) : Matrix (Reg (width p)) I ℂ :=
  padFrame p*finiteBasisPadding e

private theorem pad_injective {W : ℕ} (p : BooleanDAGWord W 1) : Function.Injective (pad p) := by
  intro x y h
  funext i
  have hi := congrFun h ⟨i.val,by have := i.isLt; unfold width; omega⟩
  simpa only [pad,booleanDAGInput,dite_eq_left i.isLt] using hi

private theorem pad_known {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) :
    knownWireExtend (oldWires p) x=pad p x := by
  funext j
  by_cases hj : j.val<W
  · let i : Fin W := ⟨j.val,hj⟩
    have he : j=oldWires p i := Fin.ext rfl
    rw [he,knownWireExtend_at]
    change x i = if hx : i.val < W then x ⟨i.val, hx⟩ else _
    rw [dite_eq_left i.isLt]
  · have hout : ¬∃ i, oldWires p i=j := by
      rintro ⟨i,hi⟩
      have hv := congrArg Fin.val hi
      have := i.isLt
      change i.val=j.val at hv
      omega
    rw [knownWireExtend,Function.extend_apply' _ _ j hout]
    simp [pad,booleanDAGInput,hj]

private theorem pad_mulVec {W : ℕ} (p : BooleanDAGWord W 1) (psi : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    padFrame p *ᵥ psi=knownWireEmbed (oldWires p) psi := by
  funext z
  simp [padFrame,finiteBasisPadding,Matrix.mulVec,dotProduct,knownWireEmbed,
    Qatlib.Foundations.PureStateMath.Ket,pad_known,mul_comm]

private theorem old_frame {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (oldSteps p gs)*padFrame p=
      padFrame p*reflectionProgramMatrix gs := by
  apply Matrix.ext_iff_mulVec.mpr
  intro psi
  simp only [←Matrix.mulVec_mulVec]
  rw [pad_mulVec,pad_mulVec]
  simpa only [oldSteps,run_reflectionCompile,ApplyGate] using
    knownWireProgram_embed (oldWires p) gs hgs psi

/-- The real mapped old word acts on every old input state. -/
theorem old_word_frame {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (oldSteps p gs)*padFrame p=
      padFrame p*reflectionProgramMatrix gs := old_frame p gs hgs

private theorem left_intertwine {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (A : Matrix H H ℂ) (U : Matrix I I ℂ) (P : Matrix H I ℂ)
    (hA : A ∈ Matrix.unitaryGroup H ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (h : A*P=P*U) : Pᴴ*A=U*Pᴴ := by
  have ht := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul] at ht
  have hu : U*Uᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have ha : Aᴴ*A=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  calc
    Pᴴ*A=U*(Uᴴ*Pᴴ)*A := by rw [←Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]
    _ = U*(Pᴴ*Aᴴ)*A := by rw [ht]
    _ = U*Pᴴ := by simp only [Matrix.mul_assoc,ha,Matrix.mul_one]

/-- Unitarity transports the adjoint frame without a dirty-background claim. -/
theorem unitary_frame_left {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (A : Matrix H H ℂ) (U : Matrix I I ℂ) (P : Matrix H I ℂ)
    (hA : A ∈ Matrix.unitaryGroup H ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (h : A*P=P*U) : Pᴴ*A=U*Pᴴ := left_intertwine A U P hA hU h

private theorem padding_entry {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (e : I → Reg W) (A : Matrix (Reg W) (Reg W) ℂ) (i j : I) :
    ((finiteBasisPadding e)ᴴ*A*finiteBasisPadding e) i j=A (e i) (e j) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,finiteBasisPadding]

private theorem padding_projector {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (e : I → Reg W) (he : Function.Injective e) :
    finiteBasisPadding e*(finiteBasisPadding e)ᴴ=
      Matrix.diagonal (fun x => if ∃ i, e i=x then (1:ℂ) else 0) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,finiteBasisPadding]
  by_cases hx : ∃ i, e i=x
  · obtain ⟨i,rfl⟩ := hx
    rw [Finset.sum_eq_single i]
    · have hex : ∃ j, e j=e i := ⟨i,rfl⟩
      by_cases hiy : e i=y
      · subst y; simp [hex]
      · simp [hiy,Ne.symm hiy]
    · intro j _ hji
      have hne : e i≠e j := fun h => hji (he h).symm
      simp [hne]
    · simp
  · have hz : ∀ i, x≠e i := by intro i h; exact hx ⟨i,h.symm⟩
    simp [hz,Matrix.diagonal_apply,hx]

/-- The full raw code-image projector, not a free checking gate. -/
theorem padding_image_projector {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (e : I → Reg W) (he : Function.Injective e) :
    finiteBasisPadding e*(finiteBasisPadding e)ᴴ=
      Matrix.diagonal (fun x => if ∃ i, e i=x then (1:ℂ) else 0) :=
  padding_projector e he

private theorem input_eq {W : ℕ} (p : BooleanDAGWord W 1) (x y : Reg W) (b : Bool) :
    pad p x=booleanDAGInput W p.nodes 1 y (fun _ => b) ↔ x=y ∧ b=false := by
  constructor
  · intro h
    have hxy : x=y := by
      funext i
      have hi := congrFun h ⟨i.val,by have := i.isLt; unfold width; omega⟩
      simpa only [pad,booleanDAGInput,dite_eq_left i.isLt] using hi
    have hb := congrFun h ⟨W+p.nodes,by unfold width; omega⟩
    have hn : ¬W+p.nodes<W := by omega
    simp only [pad,booleanDAGInput,dite_eq_right hn,dite_eq_right (Nat.lt_irrefl (W+p.nodes))] at hb
    exact ⟨hxy,hb.symm⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem check_corner {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (hbit : ∀ x, bit p x=decide (¬∃ i, e i=x)) :
    (padFrame p)ᴴ*reflectionProgramMatrix (checkSteps p)*padFrame p=
      finiteBasisPadding e*(finiteBasisPadding e)ᴴ := by
  rw [padding_projector e he]
  ext x y
  rw [padFrame,padding_entry]
  have hr := boolean_dag_basis p.graph p.output y (fun _ => false)
  have ho : booleanDAGOutput p.graph p.output y (fun _ => false)=(fun _ => bit p y) := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp only [booleanDAGOutput,bit,Bool.false_xor]
  rw [ho,run_reflectionCompile] at hr
  have hc : reflectionProgramMatrix (checkSteps p) (pad p x) (pad p y)=
      if x=y ∧ bit p y=false then 1 else 0 := by
    change reflectionProgramMatrix (checkSteps p) *ᵥ Ket (pad p y) = _ at hr
    have hv' := congrFun hr (pad p x)
    simpa [checkSteps,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,input_eq] using hv'
  rw [hc,hbit y]
  by_cases hxy : x=y
  · subst y; simp
  · simp [hxy]

theorem frame_isometry {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (codeFrame p e) := by
  have hp := finiteBasisPadding_isometry (pad p) (pad_injective p)
  change (padFrame p)ᴴ*padFrame p=1 at hp
  have he' := finiteBasisPadding_isometry e he
  change (padFrame p*finiteBasisPadding e)ᴴ*(padFrame p*finiteBasisPadding e)=1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (finiteBasisPadding e)ᴴ*((padFrame p)ᴴ*padFrame p)*finiteBasisPadding e := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hp,Matrix.mul_one,he']

/-- Actual elementary U;CHECK_INVALID;U, with one shared U bank and a
separate clean checker bank plus one history flag. The premise must still be
proved from a real code-image predicate in a later Ritz consumer. -/
theorem square_corner {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, bit p x=decide (¬∃ i, e i=x)) :
    (codeFrame p e)ᴴ*reflectionProgramMatrix (steps p gs)*codeFrame p e=
      ((finiteBasisPadding e)ᴴ*reflectionProgramMatrix gs*finiteBasisPadding e)^2 := by
  let A := reflectionProgramMatrix (oldSteps p gs)
  let U := reflectionProgramMatrix gs
  let C := reflectionProgramMatrix (checkSteps p)
  let P := padFrame p
  let E := finiteBasisPadding e
  have hR : A*P=P*U := old_frame p gs hgs
  have hL : Pᴴ*A=U*Pᴴ := left_intertwine A U P
    (reflectionProgramMatrix_unitary _ (knownWireMapList_legal (oldWires p) gs hgs))
    (reflectionProgramMatrix_unitary gs hgs) hR
  have hC : Pᴴ*C*P=E*Eᴴ := check_corner p e he hbit
  change (P*E)ᴴ*reflectionProgramMatrix (steps p gs)*(P*E)=(Eᴴ*U*E)^2
  have hm : reflectionProgramMatrix (steps p gs)=A*C*A := by
    simp only [steps,reflectionProgramMatrix_append,A,C,Matrix.mul_assoc]
  rw [hm,Matrix.conjTranspose_mul]
  calc
    _ = Eᴴ*(Pᴴ*A)*C*(A*P)*E := by simp only [Matrix.mul_assoc]
    _ = Eᴴ*U*(Pᴴ*C*P)*U*E := by rw [hL,hR]; simp only [Matrix.mul_assoc]
    _ = (Eᴴ*U*E)^2 := by rw [hC,pow_two]; simp only [Matrix.mul_assoc]

theorem resources {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionLegal (steps p gs) ∧
      (steps p gs).length=2*gs.length+(checkSteps p).length ∧
      (steps p gs).length≤2*gs.length+30*p.nodes+1 ∧
      QueryCount (reflectionCompile (steps p gs))=0 ∧
      GateCount (reflectionCompile (steps p gs))=(steps p gs).length ∧
      reflectionProgramMatrix (steps p gs) ∈ Matrix.unitaryGroup (Reg (width p)) ℂ ∧
      width p=W+p.nodes+1 := by
  have ho := knownWireMapList_legal (oldWires p) gs hgs
  have hc := boolean_dag_resources p.graph p.output
  have hl : reflectionLegal (steps p gs) := by
    simp only [steps,reflectionLegal_append]
    exact ⟨⟨ho,hc.1⟩,ho⟩
  have hlen : (steps p gs).length=2*gs.length+(checkSteps p).length := by
    simp only [steps,oldSteps,List.length_append,List.length_map]; omega
  refine ⟨hl,hlen,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ hl,rfl⟩
  have hb : (checkSteps p).length≤30*p.nodes+1 := hc.2.1
  omega

end QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterSquare
