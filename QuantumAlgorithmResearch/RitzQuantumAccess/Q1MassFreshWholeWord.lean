import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshBankData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Whole-space semantics of the actual mass-amplitude word in fresh physical banks. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

private def mfRead {a L : ℕ} (e : Fin a ↪ Fin L) (x : Reg L) : Reg a := fun i => x (e i)
private def mfOutside {a L : ℕ} (e : Fin a ↪ Fin L) (x y : Reg L) : Prop :=
  ∀ j, (¬ ∃ i, e i=j) → x j=y j

private theorem mf_column {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (x y : I) : ApplyGate U (Qatlib.Foundations.PureStateMath.Ket y) x=U x y := by
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem mf_extend_iff {a L : ℕ} (e : Fin a ↪ Fin L)
    (x y : Reg L) (z : Reg a) :
    x=wireContextExtend e y z ↔ z=mfRead e x ∧ mfOutside e x y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (e i)
      rw [(wire_context_extend a L e y).1] at hi
      exact hi.symm
    · intro j hj
      rw [h,(wire_context_extend a L e y).2.1 z j hj]
  · rintro ⟨rfl,ho⟩
    funext j
    by_cases hj : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := hj
      rw [(wire_context_extend a L e y).1]
      rfl
    · rw [(wire_context_extend a L e y).2.1 _ j hj]
      exact ho j hj

private theorem mf_context_eval {a L : ℕ} (e : Fin a ↪ Fin L)
    (y : Reg L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) (x : Reg L) :
    wireContextEmbed e y ψ x = if mfOutside e x y then ψ (mfRead e x) else 0 := by
  classical
  simp only [wireContextEmbed,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,mf_extend_iff]
  by_cases ho : mfOutside e x y <;> simp [ho]

private theorem mf_reconstruct {a L : ℕ} (e : Fin a ↪ Fin L) (y : Reg L) :
    wireContextExtend e y (mfRead e y)=y := by
  exact ((mf_extend_iff e y y (mfRead e y)).mpr ⟨rfl,fun _ _ => rfl⟩).symm

private theorem mf_mapped_kernel {a L : ℕ} (e : Fin a ↪ Fin L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) (x y : Reg L) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) x y =
      (if mfOutside e x y then (1:ℂ) else 0) *
        reflectionProgramMatrix gs (mfRead e x) (mfRead e y) := by
  have hk : wireContextEmbed e y (Qatlib.Foundations.PureStateMath.Ket (mfRead e y)) = Qatlib.Foundations.PureStateMath.Ket y := by
    rw [wire_context_ket,mf_reconstruct]
  have ht := wire_context_program a L e y gs hgs (Qatlib.Foundations.PureStateMath.Ket (mfRead e y))
  rw [hk,run_reflectionCompile,run_reflectionCompile] at ht
  have hx := congrFun ht x
  simpa only [mf_column,mf_context_eval,ite_mul,one_mul,zero_mul] using hx


private def mfKeeps {L : ℕ} (j : Fin L) (U : Matrix (Reg L) (Reg L) ℂ) : Prop :=
  ∀ x y, x j ≠ y j → U x y=0

private theorem mf_keeps_one {L : ℕ} (j : Fin L) : mfKeeps j 1 := by
  intro x y h
  exact if_neg (fun he => h (congrFun he j))

private theorem mf_keeps_mul {L : ℕ} {j : Fin L}
    {U V : Matrix (Reg L) (Reg L) ℂ} (hU : mfKeeps j U) (hV : mfKeeps j V) :
    mfKeeps j (U*V) := by
  intro x y h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hx : x j=z j
  · rw [hV z y (fun hy => h (hx.trans hy)),mul_zero]
  · rw [hU x z hx,zero_mul]

private theorem mf_keeps_adjoint {L : ℕ} {j : Fin L}
    {U : Matrix (Reg L) (Reg L) ℂ} (hU : mfKeeps j U) : mfKeeps j Uᴴ := by
  intro x y h
  simp only [Matrix.conjTranspose_apply,hU y x (Ne.symm h),star_zero]

private theorem mf_update_keeps {L : ℕ} (U : Matrix (Reg L) (Reg L) ℂ)
    (t : Fin L) (f : Reg L → Bool)
    (hU : ∀ y, ApplyGate U (Qatlib.Foundations.PureStateMath.Ket y)=Qatlib.Foundations.PureStateMath.Ket (Function.update y t (f y)))
    (j : Fin L) (hjt : j ≠ t) : mfKeeps j U := by
  intro x y hxy
  have ht := congrFun (hU y) x
  rw [mf_column] at ht
  have hn : x ≠ Function.update y t (f y) := by
    intro he
    apply hxy
    have hh := congrFun he j
    simpa only [Function.update_of_ne hjt] using hh
  simpa only [Qatlib.Foundations.PureStateMath.Ket,if_neg hn] using ht

private theorem mf_node_keeps {n L : ℕ} (node : BooleanNode n) (h : n<L)
    (j : Fin L) (hjt : j ≠ (⟨n,h⟩ : Fin L)) :
    mfKeeps j (reflectionProgramMatrix (booleanNodeSteps node h)) := by
  apply mf_update_keeps _ (⟨n,h⟩ : Fin L)
    (fun y => y ⟨n,h⟩ ^^ booleanNodeValue node (fun i => y (Fin.castLE h.le i))) _ j hjt
  intro y
  rw [←run_reflectionCompile]
  exact boolean_node_basis node h y

private theorem mf_compute_keeps {M n L : ℕ} (g : BooleanDAG M n) (h : M+n≤L) :
    reflectionLegal (booleanDAGComputeInto g h) ∧
    ∀ j : Fin L, j.val<M → mfKeeps j (reflectionProgramMatrix (booleanDAGComputeInto g h)) := by
  induction g generalizing L with
  | nil =>
    refine ⟨?_,?_⟩
    · simp only [booleanDAGComputeInto,reflectionLegal]
      intro g hg
      exact False.elim (List.not_mem_nil hg)
    · intro j _
      exact mf_keeps_one j
  | @snoc n g node ih =>
    have hp : M+n≤L := by omega
    have ht : M+n<L := by omega
    have hh := ih hp
    constructor
    · change reflectionLegal (booleanDAGComputeInto g hp ++ booleanNodeSteps node ht)
      rw [reflectionLegal_append]
      exact ⟨hh.1,(boolean_node_resources node ht).1⟩
    · intro j hj
      change mfKeeps j (reflectionProgramMatrix (booleanDAGComputeInto g hp ++ booleanNodeSteps node ht))
      rw [reflectionProgramMatrix_append]
      apply mf_keeps_mul (mf_node_keeps node ht j _) (hh.2 j hj)
      intro he
      have hv := congrArg Fin.val he
      change j.val=M+n at hv
      omega

private theorem mf_list_keeps {L : ℕ} (j : Fin L) (gs : List (ReflectionGate L))
    (hg : ∀ g ∈ gs, mfKeeps j (reflectionGateMatrix g)) :
    mfKeeps j (reflectionProgramMatrix gs) := by
  induction gs with
  | nil => exact mf_keeps_one j
  | cons g gs ih =>
    change mfKeeps j (reflectionProgramMatrix gs*reflectionGateMatrix g)
    exact mf_keeps_mul (ih (fun t ht => hg t (List.mem_cons_of_mem g ht)))
      (hg g List.mem_cons_self)

private theorem mf_copy_keeps (M n o : ℕ) (out : Fin o → Fin (M+n))
    (j : Fin (M+n+o)) (hj : j.val<M) :
    mfKeeps j (reflectionProgramMatrix (booleanDAGCopy M n o out)) := by
  apply mf_list_keeps
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  let c : Fin (M+n+o) := Fin.castLE (by omega) (out i)
  let t : Fin (M+n+o) := ⟨M+n+i.val,by have := i.isLt; omega⟩
  have hct : c ≠ t := by
    intro he
    have hv := congrArg Fin.val he
    have hc := (out i).isLt
    change (out i).val=M+n+i.val at hv
    omega
  have hjt : j ≠ t := by
    intro he
    have hv := congrArg Fin.val he
    change j.val=M+n+i.val at hv
    omega
  apply mf_update_keeps _ t (fun y => y t ^^ y c) _ j hjt
  intro y
  exact applyGate_cnotGate_ket _ c t hct y

private theorem mf_dag_keeps {M n o : ℕ} (g : BooleanDAG M n)
    (out : Fin o → Fin (M+n)) (j : Fin (M+n+o)) (hj : j.val<M) :
    mfKeeps j (reflectionProgramMatrix (booleanDAGSteps g out)) := by
  have h := mf_compute_keeps g (show M+n≤M+n+o by omega)
  have hc : reflectionLegal (booleanDAGCompute g o) := h.1
  have hk : mfKeeps j (reflectionProgramMatrix (booleanDAGCompute g o)) := h.2 j hj
  rw [booleanDAGSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,
    reflectionAdjoint_matrix _ hc]
  exact mf_keeps_mul (mf_keeps_adjoint hk) (mf_keeps_mul (mf_copy_keeps M n o out j hj) hk)


private theorem mf_mapped_keeps {a L : ℕ} (e : Fin a ↪ Fin L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) (i : Fin a)
    (hi : mfKeeps i (reflectionProgramMatrix gs)) :
    mfKeeps (e i) (reflectionProgramMatrix (gs.map (knownWireGateMap e))) := by
  intro x y h
  rw [mf_mapped_kernel e gs hgs x y,hi (mfRead e x) (mfRead e y) h,mul_zero]

private theorem mf_mapped_outside {a L : ℕ} (e : Fin a ↪ Fin L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) (j : Fin L)
    (hj : ¬ ∃ i, e i=j) :
    mfKeeps j (reflectionProgramMatrix (gs.map (knownWireGateMap e))) := by
  intro x y h
  have ho : ¬mfOutside e x y := fun hh => h (hh j hj)
  rw [mf_mapped_kernel e gs hgs x y,if_neg ho,zero_mul]

private theorem mf_mean_keeps {M m : ℕ} (P : BooleanDAGWord M m)
    (j : Fin (q1ComputedMeanWires P)) (hj : j.val<M) :
    mfKeeps j (reflectionProgramMatrix (q1ComputedMeanSteps P)) := by
  have hd := (boolean_dag_resources P.graph P.output).1
  have hal : reflectionLegal (q1ComputedMeanArithSteps P) :=
    knownWireMapList_legal (q1ComputedMeanArithInject P) _ hd
  have ha : mfKeeps j (reflectionProgramMatrix (q1ComputedMeanArithSteps P)) := by
    let i : Fin (M+P.nodes+m) := ⟨j.val,by omega⟩
    have he : q1ComputedMeanArithInject P i=j := Fin.ext rfl
    have hk := mf_mapped_keeps (q1ComputedMeanArithInject P)
      (booleanDAGSteps P.graph P.output) hd i (mf_dag_keeps P.graph P.output i hj)
    unfold q1ComputedMeanArithSteps
    simpa only [he] using hk
  have hc : mfKeeps j (reflectionProgramMatrix (q1ComputedMeanCompareSteps P)) := by
    apply mf_mapped_outside (q1ComputedMeanCompareInject P) (q1ComparisonMeanSteps m)
      (q1_comparison_mean_resources m).1 j
    rintro ⟨i,he⟩
    have hv := congrArg Fin.val he
    change M+P.nodes+i.val=j.val at hv
    omega
  rw [q1ComputedMeanSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,
    reflectionAdjoint_matrix _ hal]
  exact mf_keeps_mul (mf_keeps_adjoint ha) (mf_keeps_mul hc ha)

private theorem mf_mass_keeps (N r : ℕ) (j : Fin (q1MassAmplitudeAccessWidth N r))
    (hj : j.val<2*N.size+2) :
    mfKeeps j (reflectionProgramMatrix (q1MassAmplitudeAccessSteps N r)) :=
  mf_mean_keeps (q1MassAmplitudeProgram N r) j hj


private theorem mf_map_val (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin banks)
    (i : Fin (q1MassAmplitudeAccessWidth N r)) :
    (q1MassFreshMassMap N r W0 banks h0 bank i).val =
      if i.val<2*N.size then i.val
      else if i.val=2*N.size then 2*N.size+2
      else if i.val=2*N.size+1 then 2*N.size+3
      else W0+bank.val*q1MassFreshAux N r+(i.val-(2*N.size+2)) := by
  simp only [q1MassFreshMassMap,Function.Embedding.coeFn_mk]
  split_ifs <;> rfl

private theorem mf_map_rows (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin banks)
    (i : Fin (q1MassAmplitudeAccessWidth N r)) :
    (q1MassFreshMassMap N r W0 banks h0 bank i).val ≠ 2*N.size ∧
    (q1MassFreshMassMap N r W0 banks h0 bank i).val ≠ 2*N.size+1 := by
  rw [mf_map_val]
  split_ifs <;> constructor <;> omega

private theorem mf_map_oldwork (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin banks)
    (j : Fin W0) (hj : 2*N.size+4≤j.val) :
    ¬ ∃ i : Fin (q1MassAmplitudeAccessWidth N r),
      (q1MassFreshMassMap N r W0 banks h0 bank i).val=j.val := by
  rintro ⟨i,hi⟩
  rw [mf_map_val] at hi
  have hlt := j.isLt
  split_ifs at hi <;> omega

private theorem mf_map_fresh (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0)
    (bank other : Fin banks) (hbo : bank ≠ other)
    (i j : Fin (q1MassAmplitudeAccessWidth N r))
    (hi : 2*N.size+2 ≤ i.val) (hj : 2*N.size+2 ≤ j.val) :
    q1MassFreshMassMap N r W0 banks h0 bank i ≠
      q1MassFreshMassMap N r W0 banks h0 other j := by
  intro he
  have hv := congrArg Fin.val he
  rw [mf_map_val,mf_map_val] at hv
  simp only [if_neg (show ¬i.val<2*N.size by omega),
    if_neg (show ¬i.val=2*N.size by omega),if_neg (show ¬i.val=2*N.size+1 by omega),
    if_neg (show ¬j.val<2*N.size by omega),
    if_neg (show ¬j.val=2*N.size by omega),if_neg (show ¬j.val=2*N.size+1 by omega)] at hv
  let A := q1MassFreshAux N r
  have hir : i.val-(2*N.size+2)<A := by
    have h := i.isLt
    change i.val < (2*N.size+2)+(q1MassAmplitudeProgram N r).nodes+
      (4*q1MassAmplitudeThresholdBits r+1) at h
    dsimp only [A,q1MassFreshAux]
    omega
  have hjr : j.val-(2*N.size+2)<A := by
    have h := j.isLt
    change j.val < (2*N.size+2)+(q1MassAmplitudeProgram N r).nodes+
      (4*q1MassAmplitudeThresholdBits r+1) at h
    dsimp only [A,q1MassFreshAux]
    omega
  have hbv : bank.val ≠ other.val := fun h => hbo (Fin.ext h)
  change W0+bank.val*A+(i.val-(2*N.size+2)) = W0+other.val*A+(j.val-(2*N.size+2)) at hv
  rcases lt_or_gt_of_ne hbv with hlt | hgt
  · have hb := Nat.mul_le_mul_right A (show bank.val+1≤other.val by omega)
    rw [add_mul,one_mul] at hb
    omega
  · have hb := Nat.mul_le_mul_right A (show other.val+1≤bank.val by omega)
    rw [add_mul,one_mul] at hb
    omega

/-- Full mapped-matrix semantics, dirty raw-input conservation, and genuinely fresh auxiliary banks. -/
theorem q1_mass_fresh_whole_word :
  ∀ (N r W0 banks : ℕ) (h0 : 2*N.size+4 ≤ W0) (bank : Fin banks),
  let e := q1MassFreshMassMap N r W0 banks h0 bank
  let gs := (q1MassAmplitudeAccessSteps N r).map (knownWireGateMap e)
  (∀ x y : Reg (q1MassFreshWidth N r W0 banks),
    reflectionProgramMatrix gs x y =
      (if ∀ j : Fin (q1MassFreshWidth N r W0 banks),
        (¬ ∃ i, e i=j) → x j=y j then (1:ℂ) else 0) *
      reflectionProgramMatrix (q1MassAmplitudeAccessSteps N r)
        (fun i => x (e i)) (fun i => y (e i))) ∧
  (∀ x y : Reg (q1MassFreshWidth N r W0 banks),
    (∃ i : Fin (q1MassAmplitudeAccessWidth N r),
      i.val<2*N.size+2 ∧ x (e i) ≠ y (e i)) → reflectionProgramMatrix gs x y=0) ∧
  (∀ i : Fin (q1MassAmplitudeAccessWidth N r),
    (e i).val ≠ 2*N.size ∧ (e i).val ≠ 2*N.size+1) ∧
  (∀ (j : Fin W0), 2*N.size+4 ≤ j.val →
    ¬ ∃ i : Fin (q1MassAmplitudeAccessWidth N r), (e i).val=j.val) ∧
  (∀ (other : Fin banks), bank ≠ other →
    ∀ i j : Fin (q1MassAmplitudeAccessWidth N r),
      2*N.size+2 ≤ i.val → 2*N.size+2 ≤ j.val →
      e i ≠ q1MassFreshMassMap N r W0 banks h0 other j) := by
  intro N r W0 banks h0 bank
  classical
  dsimp only
  have hl := (q1_mass_amplitude_access_resources N r).1
  refine ⟨?_,?_,mf_map_rows N r W0 banks h0 bank,mf_map_oldwork N r W0 banks h0 bank,?_⟩
  · intro x y
    have hm := mf_mapped_kernel (q1MassFreshMassMap N r W0 banks h0 bank)
      (q1MassAmplitudeAccessSteps N r) hl x y
    unfold mfRead at hm
    by_cases ho : mfOutside (q1MassFreshMassMap N r W0 banks h0 bank) x y
    · simp only [mfOutside] at ho
      simpa only [mfOutside,mfRead,if_pos ho,one_mul] using hm
    · simp only [mfOutside] at ho
      simpa only [mfOutside,mfRead,if_neg ho,zero_mul] using hm
  · intro x y h
    obtain ⟨i,hi,hxy⟩ := h
    exact mf_mapped_keeps _ _ hl i (mf_mass_keeps N r i hi) x y hxy
  · intro other hbo i j hi hj
    exact mf_map_fresh N r W0 banks h0 bank other hbo i j hi hj

end QuantumAlgorithmResearch.RitzQuantumAccess
