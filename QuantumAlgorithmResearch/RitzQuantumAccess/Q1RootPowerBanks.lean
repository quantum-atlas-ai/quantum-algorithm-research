import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Concepts.WalkFind.SearchAlgorithm.FiniteBasisPadding
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterSquare
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! bounded root/power/root banking probe.
The actual word and its fees below are physical ReflectionGate lists.
The independent-ancilla lemma is mathematical semantics only: its macro
gates are never used as the fee of the physical word.

The physical whole_corner uses the actual mapped programs and two retained
work banks. No theorem assumes its desired corner or that power preserves
the original code. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.RootPowerBanks
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

abbrev width (V A : ℕ) := V+2*A

def powerWires (V A : ℕ) : Fin V ↪ Fin (width V A) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; dsimp only [width]; omega⟩,
    by intro i j h; exact Fin.ext (congrArg (fun z : Fin (width V A) => z.val) h)⟩

/-- The two roots share only the first I data wires. Their complete tails
are [V,V+A) and [V+A,V+2A), outside the entire power register. -/
def rootWires (I A V : ℕ) (hIV : I≤V) (j : Fin 2) :
    Fin (I+A) ↪ Fin (width V A) :=
  ⟨fun i => ⟨if i.val<I then i.val else V+j.val*A+(i.val-I),by
      have hi := i.isLt
      have hj : j.val≤1 := by have := j.isLt; omega
      have hm : j.val*A≤A := by
        calc j.val*A ≤ 1*A := Nat.mul_le_mul_right A hj
             _ = A := one_mul A
      dsimp only [width]
      split_ifs <;> omega⟩,
    by
      intro a b h
      apply Fin.ext
      have hv := congrArg Fin.val h
      have ha := a.isLt
      have hb := b.isLt
      change (if a.val<I then a.val else V+j.val*A+(a.val-I))=
        (if b.val<I then b.val else V+j.val*A+(b.val-I)) at hv
      split_ifs at hv <;> omega⟩

theorem root_prefix (I A V : ℕ) (hIV : I≤V) (j : Fin 2) (i : Fin (I+A))
    (hi : i.val<I) : (rootWires I A V hIV j i).val=i.val := by
  simp only [rootWires,Function.Embedding.coeFn_mk,if_pos hi]

theorem root_power_overlap (I A V : ℕ) (hIV : I≤V) (j : Fin 2)
    (r : Fin (I+A)) (v : Fin V) :
    rootWires I A V hIV j r=powerWires V A v ↔ r.val<I ∧ v.val=r.val := by
  rw [Fin.ext_iff]
  change (if r.val<I then r.val else V+j.val*A+(r.val-I))=v.val ↔ _
  have hv := v.isLt
  by_cases hr : r.val<I
  · rw [if_pos hr]
    simp only [hr,true_and]
    exact eq_comm
  · rw [if_neg hr]
    have hbase : V≤V+j.val*A+(r.val-I) :=
      Nat.le_trans (Nat.le_add_right V _) (Nat.le_add_right _ _)
    constructor
    · intro he
      exfalso
      omega
    · intro h
      exact False.elim (hr h.1)

theorem root_banks_overlap (I A V : ℕ) (hIV : I≤V)
    (r s : Fin (I+A)) :
    rootWires I A V hIV 0 r=rootWires I A V hIV 1 s ↔
      r.val<I ∧ s.val<I ∧ r.val=s.val := by
  rw [Fin.ext_iff]
  change (if r.val<I then r.val else V+0*A+(r.val-I))=
    (if s.val<I then s.val else V+1*A+(s.val-I)) ↔ _
  have hr := r.isLt
  have hs := s.isLt
  simp only [zero_mul,one_mul]
  by_cases h0 : r.val<I
  · by_cases h1 : s.val<I
    · rw [if_pos h0,if_pos h1]
      exact ⟨fun h => ⟨h0,h1,h⟩,fun h => h.2.2⟩
    · rw [if_pos h0,if_neg h1]
      constructor
      · intro h; omega
      · intro h; exact False.elim (h1 h.2.1)
  · by_cases h1 : s.val<I
    · rw [if_neg h0,if_pos h1]
      constructor
      · intro h; omega
      · intro h; exact False.elim (h0 h.1)
    · rw [if_neg h0,if_neg h1]
      have hd : r.val-I<A := by omega
      constructor
      · intro h; omega
      · intro h; exact False.elim (h0 h.1)

noncomputable def wholeWord (I A V : ℕ) (hIV : I≤V)
    (root : List (ReflectionGate (I+A))) (power : List (ReflectionGate V)) :
    List (ReflectionGate (width V A)) :=
  root.map (knownWireGateMap (rootWires I A V hIV 0)) ++
    power.map (knownWireGateMap (powerWires V A)) ++
    root.map (knownWireGateMap (rootWires I A V hIV 1))

def zeroPad {a b : ℕ} (_h : a≤b) (x : Reg a) : Reg b := fun j =>
  if hj : j.val<a then x ⟨j.val,hj⟩ else false

theorem zeroPad_injective {a b : ℕ} (h : a≤b) : Function.Injective (zeroPad h) := by
  intro x y hxy
  funext i
  have hi : i.val<b := i.isLt.trans_le h
  have he := congrFun hxy (⟨i.val,hi⟩ : Fin b)
  simpa only [zeroPad,dif_pos i.isLt] using he

/-- Every power wire is retained; both complete root work banks start zero. -/
noncomputable def frame (V A : ℕ) : Matrix (Reg (width V A)) (Reg V) ℂ :=
  finiteBasisPadding (zeroPad (show V≤width V A by dsimp only [width]; omega))

theorem frame_isometry (V A : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame V A) :=
  finiteBasisPadding_isometry _ (zeroPad_injective _)

/-- Actual mapped elementary gates intertwine the complete local register
in every outside background. The background need not be clean. -/
theorem mapped_program_frame {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) *
        finiteBasisPadding (wireContextExtend e s) =
      finiteBasisPadding (wireContextExtend e s) * reflectionProgramMatrix gs := by
  ext y x
  have h := wire_context_program a L e s gs hgs (Qatlib.Foundations.PureStateMath.Ket x)
  rw [wire_context_ket,run_reflectionCompile,run_reflectionCompile] at h
  have hy := congrFun h y
  simpa [ApplyGate,Matrix.mulVec,dotProduct,wireContextEmbed,Qatlib.Foundations.PureStateMath.Ket,
    finiteBasisPadding,Matrix.mul_apply,mul_comm] using hy

noncomputable def rawDiagonal (I V : ℕ) (hIV : I≤V) (f : Reg I → ℂ) :
    Matrix (Reg V) (Reg V) ℂ :=
  Matrix.diagonal (fun x => f (fun i => x ⟨i.val,i.isLt.trans_le hIV⟩))

/-- Same physical word: both actual root calls are charged, with the
entire power list in between. No source, inverse or failed bank is dropped. -/
theorem resources (I A V : ℕ) (hIV : I≤V)
    (root : List (ReflectionGate (I+A))) (power : List (ReflectionGate V))
    (hr : reflectionLegal root) (hp : reflectionLegal power) :
    reflectionLegal (wholeWord I A V hIV root power) ∧
      (wholeWord I A V hIV root power).length=power.length+2*root.length ∧
      QueryCount (reflectionCompile (wholeWord I A V hIV root power))=0 ∧
      GateCount (reflectionCompile (wholeWord I A V hIV root power))=
        power.length+2*root.length ∧
      reflectionProgramMatrix (wholeWord I A V hIV root power) ∈
        Matrix.unitaryGroup (Reg (width V A)) ℂ := by
  have hl : reflectionLegal (wholeWord I A V hIV root power) := by
    simp only [wholeWord,reflectionLegal_append]
    exact ⟨⟨knownWireMapList_legal _ _ hr,knownWireMapList_legal _ _ hp⟩,
      knownWireMapList_legal _ _ hr⟩
  have hn : (wholeWord I A V hIV root power).length=power.length+2*root.length := by
    simp only [wholeWord,List.length_append,List.length_map]
    omega
  refine ⟨hl,hn,queryCount_reflectionCompile _,?_,reflectionProgramMatrix_unitary _ hl⟩
  rw [gateCount_reflectionCompile,hn]

section IndependentSemantics
variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]

/-- Absorb a data-only middle operator into the first root bank. This is
an identity of full complex amplitudes, with no invariant-code hypothesis. -/
theorem middle_corner (seed : K) (R : Matrix (K×D) (K×D) ℂ) (U : Matrix D D ℂ) :
    compress (encodingFiber seed) (TensorGate (1 : Matrix K K ℂ) U * R)
      (encodingFiber seed) = U * compress (encodingFiber seed) R (encodingFiber seed) := by
  ext i k
  rw [compress_encodingFiber_eq,Matrix.mul_apply,Matrix.mul_apply]
  simp only [TensorGate,Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,
    compress_encodingFiber_eq]
  simp

/-- Reuse the frozen independent-ancilla product law. This is NOT yet a
representation theorem for wholeWord, and is not its gate-cost model. -/
theorem independent_middle_corner (seed : K)
    (Rpre Rpost : Matrix (K×D) (K×D) ℂ) (U : Matrix D D ℂ) :
    compress (jointEncodingFiber seed seed)
      (independentLiftLeft Rpost *
        independentLiftRight (TensorGate (1 : Matrix K K ℂ) U * Rpre))
      (jointEncodingFiber seed seed) =
        compress (encodingFiber seed) Rpost (encodingFiber seed) * U *
          compress (encodingFiber seed) Rpre (encodingFiber seed) := by
  rw [(independent_ancilla_lift_laws seed seed Rpost
    (TensorGate (1 : Matrix K K ℂ) U * Rpre)).2.2.2.2,middle_corner]
  exact (Matrix.mul_assoc _ _ _).symm

end IndependentSemantics

def rawInput (I V : ℕ) (hIV : I≤V) (x : Reg V) : Reg I :=
  fun i => x ⟨i.val,i.isLt.trans_le hIV⟩
noncomputable def rootFrame (I A : ℕ) : Matrix (Reg (I+A)) (Reg I) ℂ :=
  finiteBasisPadding (zeroPad (Nat.le_add_right I A))

private theorem extend_read {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L) :
    wireContextExtend e s (fun i => s (e i))=s := by
  funext z
  by_cases hz : ∃ i,e i=z
  · obtain ⟨i,rfl⟩ := hz
    exact (wire_context_extend a L e s).1 _ i
  · exact (wire_context_extend a L e s).2.1 _ z hz

theorem root_frame_read (I A V : ℕ) (hIV : I≤V) (j : Fin 2) (x : Reg V) :
    (fun r => zeroPad (show V≤width V A by dsimp only [width]; omega) x
      (rootWires I A V hIV j r)) =
      zeroPad (Nat.le_add_right I A) (rawInput I V hIV x) := by
  funext r
  by_cases hr : r.val<I
  · have hv : r.val<V := hr.trans_le hIV
    simp only [rootWires,Function.Embedding.coeFn_mk,if_pos hr,zeroPad,
      dif_pos hr,dif_pos hv,rawInput]
  · have hb : V≤V+j.val*A+(r.val-I) :=
      Nat.le_trans (Nat.le_add_right V _) (Nat.le_add_right _ _)
    have hn : ¬V+j.val*A+(r.val-I)<V := by omega
    simp only [rootWires,Function.Embedding.coeFn_mk,if_neg hr,zeroPad,dif_neg hr,dif_neg hn]

theorem root_input_context (I A V : ℕ) (hIV : I≤V) (j : Fin 2) (x : Reg V) :
    let c := zeroPad (show V≤width V A by dsimp only [width]; omega)
    wireContextExtend (rootWires I A V hIV j) (c x)
      (zeroPad (Nat.le_add_right I A) (rawInput I V hIV x))=c x := by
  dsimp only
  rw [←root_frame_read I A V hIV j x]
  exact extend_read _ _

private theorem same_outside_extend {a L : ℕ} (e : Fin a ↪ Fin L) (s t : Reg L)
    (h : ∀ z,(¬∃ i,e i=z) → s z=t z) (u : Reg a) :
    wireContextExtend e s u=wireContextExtend e t u := by
  funext z
  by_cases hz : ∃ i,e i=z
  · obtain ⟨i,rfl⟩ := hz
    rw [(wire_context_extend a L e s).1,(wire_context_extend a L e t).1]
  · rw [(wire_context_extend a L e s).2.1 _ z hz,
      (wire_context_extend a L e t).2.1 _ z hz]
    exact h z hz

/-- The actual mapped root word has its all-V diagonal corner. Every
unused power wire is retained, and no invariant-code premise is imposed. -/
theorem single_root_corner (I A V : ℕ) (hIV : I≤V) (j : Fin 2)
    (root : List (ReflectionGate (I+A))) (hr : reflectionLegal root)
    (f : Reg I → ℂ)
    (hc : (rootFrame I A)ᴴ * reflectionProgramMatrix root * rootFrame I A =
      Matrix.diagonal f) :
    (frame V A)ᴴ * reflectionProgramMatrix
      (root.map (knownWireGateMap (rootWires I A V hIV j))) * frame V A =
      rawDiagonal I V hIV f := by
  let c : Reg V → Reg (width V A) :=
    zeroPad (show V≤width V A by dsimp only [width]; omega)
  let e := rootWires I A V hIV j
  let r : Reg V → Reg (I+A) := fun x =>
    zeroPad (Nat.le_add_right I A) (rawInput I V hIV x)
  have hk (x : Reg V) : Qatlib.Foundations.PureStateMath.Ket (c x)=wireContextEmbed e (c x) (Qatlib.Foundations.PureStateMath.Ket (r x)) := by
    rw [wire_context_ket]
    exact congrArg Qatlib.Foundations.PureStateMath.Ket (root_input_context I A V hIV j x).symm
  have hcxy (x y : Reg V) :
      Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (r x)) (Run 1 (reflectionCompile root) (Qatlib.Foundations.PureStateMath.Ket (r y))) =
        if rawInput I V hIV x=rawInput I V hIV y then f (rawInput I V hIV x) else 0 := by
    have h := congrFun (congrFun hc (rawInput I V hIV x)) (rawInput I V hIV y)
    rw [Matrix.mul_assoc] at h
    rw [run_reflectionCompile]
    change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (r x)) (ApplyGate (reflectionProgramMatrix root) (Qatlib.Foundations.PureStateMath.Ket (r y)))=_ at h
    simpa only [Matrix.diagonal_apply] using h
  ext x y
  rw [Matrix.mul_assoc]
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (c x)) (ApplyGate (reflectionProgramMatrix
    (root.map (knownWireGateMap e))) (Qatlib.Foundations.PureStateMath.Ket (c y)))=
      if x=y then f (rawInput I V hIV x) else 0
  rw [←run_reflectionCompile,hk x,hk y,wire_context_program _ _ e (c y) root hr]
  by_cases hs : ∀ z,(¬∃ i,e i=z) → c x z=c y z
  · have he (u : Reg (I+A)) : wireContextExtend e (c x) u=
        wireContextExtend e (c y) u := same_outside_extend e (c x) (c y) hs u
    have hl : wireContextEmbed e (c x) (Qatlib.Foundations.PureStateMath.Ket (r x))=
        wireContextEmbed e (c y) (Qatlib.Foundations.PureStateMath.Ket (r x)) := by
      simp only [wireContextEmbed,he]
    rw [hl,wire_context_inner,hcxy]
    have heq : rawInput I V hIV x=rawInput I V hIV y ↔ x=y := by
      constructor
      · intro hxy
        apply zeroPad_injective (show V≤width V A by dsimp only [width]; omega)
        change c x=c y
        calc
          c x = wireContextExtend e (c x) (r x) :=
            (root_input_context I A V hIV j x).symm
          _ = wireContextExtend e (c y) (r y) := by
            rw [he]
            exact congrArg (wireContextExtend e (c y)) (congrArg
              (zeroPad (Nat.le_add_right I A)) hxy)
          _ = c y := root_input_context I A V hIV j y
      · intro hxy; subst y; rfl
    simp only [heq]
  · obtain ⟨z,hz⟩ := not_forall.mp hs
    have hout : ¬∃ i,e i=z := (Classical.not_imp.mp hz).1
    have hne : c x z≠c y z := (Classical.not_imp.mp hz).2
    have hxy : x≠y := by intro h; subst y; exact hne rfl
    rw [wire_context_orthogonal _ _ e (c x) (c y) z hout hne,if_neg hxy]

abbrev bankWires (V A : ℕ) (j : Fin 2) := rootWires 0 A V (Nat.zero_le V) j
noncomputable def zeroProjector {a L : ℕ} (b : Fin a ↪ Fin L) : Matrix (Reg L) (Reg L) ℂ :=
  Matrix.diagonal (fun x => if ∀ i,x (b i)=false then (1:ℂ) else 0)

private theorem clean_bank (V A : ℕ) (j : Fin 2) (x : Reg V) (a : Fin (0+A)) :
    zeroPad (show V≤width V A by dsimp only [width]; omega) x (bankWires V A j a)=false := by
  have h := congrFun (root_frame_read 0 A V (Nat.zero_le V) j x) a
  simpa only [bankWires,zeroPad,Nat.not_lt_zero,↓reduceDIte] using h

theorem outside_entry_zero {a L : ℕ} (e : Fin a ↪ Fin L)
    (gs : List (ReflectionGate a)) (hg : reflectionLegal gs) (x y : Reg L)
    (z : Fin L) (hz : ¬∃ i,e i=z) (hne : x z≠y z) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) x y=0 := by
  have hk (s : Reg L) : Qatlib.Foundations.PureStateMath.Ket s=wireContextEmbed e s (Qatlib.Foundations.PureStateMath.Ket (fun i => s (e i))) := by
    rw [wire_context_ket,extend_read]
  have h := wire_context_orthogonal a L e x y z hz hne
    (Qatlib.Foundations.PureStateMath.Ket (fun i => x (e i))) (Run 1 (reflectionCompile gs) (Qatlib.Foundations.PureStateMath.Ket (fun i => y (e i))))
  rw [←wire_context_program a L e y gs hg,←hk y,←hk x,run_reflectionCompile] at h
  simpa [Qatlib.Foundations.PureStateMath.Inner,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using h

theorem zeroProjector_commutes {a b L : ℕ} (e : Fin a ↪ Fin L) (w : Fin b ↪ Fin L)
    (hd : ∀ j i,w j≠e i) (gs : List (ReflectionGate a)) (hg : reflectionLegal gs) :
    zeroProjector w * reflectionProgramMatrix (gs.map (knownWireGateMap e))=
      reflectionProgramMatrix (gs.map (knownWireGateMap e)) * zeroProjector w := by
  ext x y
  simp only [zeroProjector,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hs : ∀ j,x (w j)=y (w j)
  · have he : (∀ j,x (w j)=false) ↔ (∀ j,y (w j)=false) := by simp only [hs]
    simp only [he,mul_comm]
  · obtain ⟨j,hj⟩ := not_forall.mp hs
    have ho : ¬∃ i,e i=w j := by rintro ⟨i,hi⟩; exact hd j i hi.symm
    rw [outside_entry_zero e gs hg x y (w j) ho hj,mul_zero,zero_mul]

private theorem bank_root_disjoint (I A V : ℕ) (hIV : I≤V) (j k : Fin 2) (hne : j≠k) :
    ∀ a r,bankWires V A j a≠rootWires I A V hIV k r := by
  fin_cases j <;> fin_cases k
  all_goals try exact False.elim (hne rfl)
  all_goals
    intro a r he
    have hv := congrArg (fun z : Fin (width V A) => z.val) he
    have ha := a.isLt
    have hr := r.isLt
    norm_num [bankWires,rootWires,Function.Embedding.coeFn_mk] at hv
    split_ifs at hv <;> omega

private theorem bank_power_disjoint (V A : ℕ) (j : Fin 2) :
    ∀ a i,bankWires V A j a≠powerWires V A i := by
  intro a i he
  have hv := congrArg (fun z : Fin (width V A) => z.val) he
  have hi := i.isLt
  norm_num [bankWires,rootWires,powerWires,Function.Embedding.coeFn_mk] at hv
  omega

private theorem clean_image (V A : ℕ) (x : Reg (width V A)) :
    (∃ v,zeroPad (show V≤width V A by dsimp only [width]; omega) v=x) ↔
      (∀ a,x (bankWires V A 0 a)=false) ∧ (∀ a,x (bankWires V A 1 a)=false) := by
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨clean_bank V A 0 v,clean_bank V A 1 v⟩
  · rintro ⟨h0,h1⟩
    refine ⟨fun i => x ⟨i.val,by have := i.isLt; dsimp only [width]; omega⟩,?_⟩
    funext z
    by_cases hz : z.val<V
    · simp only [zeroPad,dif_pos hz]
    · rw [zeroPad,dif_neg hz]
      by_cases ht : z.val<V+A
      · let a : Fin (0+A) := ⟨z.val-V,by omega⟩
        have he : bankWires V A 0 a=z := by
          apply Fin.ext; dsimp only [a]
          norm_num [bankWires,rootWires,Function.Embedding.coeFn_mk]; omega
        exact (he ▸ h0 a).symm
      · let a : Fin (0+A) := ⟨z.val-(V+A),by have := z.isLt; dsimp only [width] at this; omega⟩
        have he : bankWires V A 1 a=z := by
          apply Fin.ext; dsimp only [a]
          norm_num [bankWires,rootWires,Function.Embedding.coeFn_mk]; omega
        exact (he ▸ h1 a).symm

theorem projector_product (V A : ℕ) :
    zeroProjector (bankWires V A 0) * zeroProjector (bankWires V A 1)=frame V A*(frame V A)ᴴ := by
  rw [zeroProjector,zeroProjector,Matrix.diagonal_mul_diagonal,frame,
    PaidFilterSquare.padding_image_projector _ (zeroPad_injective _)]
  apply congrArg Matrix.diagonal
  funext x
  by_cases h0 : ∀ a,x (bankWires V A 0 a)=false <;>
    by_cases h1 : ∀ a,x (bankWires V A 1 a)=false <;> simp [clean_image,h0,h1]

theorem projector_frame (V A : ℕ) (j : Fin 2) :
    zeroProjector (bankWires V A j)*frame V A=frame V A := by
  ext y x
  simp only [zeroProjector,Matrix.diagonal_mul,frame,finiteBasisPadding]
  by_cases hy : y=zeroPad (show V≤width V A by dsimp only [width]; omega) x
  · subst y; simp [clean_bank]
  · simp only [if_neg hy,mul_zero]

private theorem power_frame (V A : ℕ) :
    finiteBasisPadding (wireContextExtend (powerWires V A) (fun _ => false))=frame V A := by
  change finiteBasisPadding (wireContextExtend (powerWires V A) (fun _ => false))=
    finiteBasisPadding (zeroPad (show V≤width V A by dsimp only [width]; omega))
  congr 1
  funext x z
  by_cases hz : z.val<V
  · let i : Fin V := ⟨z.val,hz⟩
    have he : powerWires V A i=z := Fin.ext rfl
    rw [←he,(wire_context_extend _ _ _ _).1]
    simp only [zeroPad,powerWires,Function.Embedding.coeFn_mk,dif_pos i.isLt]
  · have ho : ¬∃ i,powerWires V A i=z := by
      rintro ⟨i,hi⟩; have hv := congrArg Fin.val hi; have := i.isLt; change i.val=z.val at hv; omega
    rw [(wire_context_extend _ _ _ _).2.1 _ z ho]
    simp only [zeroPad,dif_neg hz]

/-- The literal two-root, one-power physical word's successful corner.
The only supplied corner is the original root word on ALL raw I inputs. -/
theorem whole_corner (I A V : ℕ) (hIV : I≤V)
    (root : List (ReflectionGate (I+A))) (power : List (ReflectionGate V))
    (hr : reflectionLegal root) (hp : reflectionLegal power) (f : Reg I → ℂ)
    (hc : (rootFrame I A)ᴴ*reflectionProgramMatrix root*rootFrame I A=Matrix.diagonal f) :
    (frame V A)ᴴ*reflectionProgramMatrix (wholeWord I A V hIV root power)*frame V A=
      rawDiagonal I V hIV f * reflectionProgramMatrix power * rawDiagonal I V hIV f := by
  let C := frame V A
  let Q0 := zeroProjector (bankWires V A 0)
  let Q1 := zeroProjector (bankWires V A 1)
  let R0 := reflectionProgramMatrix (root.map (knownWireGateMap (rootWires I A V hIV 0)))
  let R1 := reflectionProgramMatrix (root.map (knownWireGateMap (rootWires I A V hIV 1)))
  let U := reflectionProgramMatrix (power.map (knownWireGateMap (powerWires V A)))
  have h01 : Q0*Q1=C*Cᴴ := projector_product V A
  have h1C : Q1*C=C := projector_frame V A 1
  have h0C : Cᴴ*Q0=Cᴴ := by
    have hQ : Q0ᴴ=Q0 := by
      change (zeroProjector (bankWires V A 0))ᴴ=zeroProjector (bankWires V A 0)
      ext x y
      simp only [zeroProjector,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
      by_cases hxy : x=y
      · subst y
        by_cases hb : ∀ i,x (bankWires V A 0 i)=false <;> simp [hb]
      · simp [hxy,Ne.symm hxy]
    have h := congrArg Matrix.conjTranspose (projector_frame V A 0)
    rw [Matrix.conjTranspose_mul] at h
    change Cᴴ*Q0ᴴ=Cᴴ at h
    simpa only [hQ] using h
  have hR0 : Q1*R0=R0*Q1 := zeroProjector_commutes _ _
    (bank_root_disjoint I A V hIV 1 0 (by decide)) root hr
  have hR1 : Q0*R1=R1*Q0 := zeroProjector_commutes _ _
    (bank_root_disjoint I A V hIV 0 1 (by decide)) root hr
  have hU : Q0*U=U*Q0 := zeroProjector_commutes _ _ (bank_power_disjoint V A 0) power hp
  have hUC : U*C=C*reflectionProgramMatrix power := by
    have h := mapped_program_frame (powerWires V A) (fun _ => false) power hp
    rw [power_frame] at h
    exact h
  have hpre : Cᴴ*R0*C=rawDiagonal I V hIV f := single_root_corner I A V hIV 0 root hr f hc
  have hpost : Cᴴ*R1*C=rawDiagonal I V hIV f := single_root_corner I A V hIV 1 root hr f hc
  change Cᴴ*reflectionProgramMatrix (wholeWord I A V hIV root power)*C=_
  rw [wholeWord,reflectionProgramMatrix_append,reflectionProgramMatrix_append]
  change Cᴴ*(R1*(U*R0))*C=_
  calc
    _ = (Cᴴ*Q0)*(R1*(U*R0))*(Q1*C) := by rw [h0C,h1C]
    _ = Cᴴ*R1*U*(Q0*Q1)*R0*C := by
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc Q0 R1,hR1,Matrix.mul_assoc,←Matrix.mul_assoc Q0 U,hU]
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc R0 Q1,←hR0]
      simp only [Matrix.mul_assoc]
    _ = (Cᴴ*R1*C)*reflectionProgramMatrix power*(Cᴴ*R0*C) := by
      rw [h01]
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc U C,hUC]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hpre,hpost]

end QuantumAlgorithmResearch.RitzQuantumAccess.RootPowerBanks
