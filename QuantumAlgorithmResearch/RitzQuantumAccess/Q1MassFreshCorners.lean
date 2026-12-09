import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshWholeWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshGeneralData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeAccess
import Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPositivePower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPreserves
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Exact corners of the literal fresh-bank mass words. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram
  q1NodalNewNodeEntryFullProgram q1NodalDirectEntryPrefix q1FrequencyRitzPrefix q1FrequencyRitzPrefix0

private def fcRead {a L : ℕ} (e : Fin a ↪ Fin L) (x : Reg L) : Reg a := fun i => x (e i)
private def fcOutside {a L : ℕ} (e : Fin a ↪ Fin L) (x y : Reg L) : Prop :=
  ∀ j, (¬ ∃ i, e i=j) → x j=y j
private def fcLocal {M m W0 : ℕ} (P : BooleanDAGWord M m) (e : Fin M ↪ Fin W0)
    (x : Reg (P.nodes+(4*m+1)) × Reg W0) : Reg (q1ComputedMeanWires P) :=
  fun i => if hi : i.val<M then x.2 (e ⟨i.val,hi⟩)
    else x.1 ⟨i.val-M,by have := i.isLt; dsimp only [q1ComputedMeanWires] at *; omega⟩
private noncomputable def fcBody {M m W0 : ℕ} (P : BooleanDAGWord M m)
    (e : Fin M ↪ Fin W0) :
    Matrix (Reg (P.nodes+(4*m+1)) × Reg W0) (Reg (P.nodes+(4*m+1)) × Reg W0) ℂ :=
  fun x y => (if fcOutside e x.2 y.2 then (1:ℂ) else 0) *
    reflectionProgramMatrix (q1ComputedMeanSteps P) (fcLocal P e x) (fcLocal P e y)
private noncomputable def fcDiagonal {M m W0 : ℕ} (P : BooleanDAGWord M m)
    (e : Fin M ↪ Fin W0) : Matrix (Reg W0) (Reg W0) ℂ :=
  Matrix.diagonal (fun s => (q1ComparisonValue m (q1ComputedMeanWord P (fcRead e s)) : ℂ))

private theorem fc_clean {M m W0 : ℕ} (P : BooleanDAGWord M m)
    (e : Fin M ↪ Fin W0) (s : Reg W0) :
    fcLocal P e ((fun _ => false),s)=q1ComputedMeanInput P (fcRead e s) := by
  funext i
  simp only [fcLocal,q1ComputedMeanInput,fcRead]

private theorem fc_mean_entry {M m : ℕ} (P : BooleanDAGWord M m) (x y : Reg M) :
    reflectionProgramMatrix (q1ComputedMeanSteps P) (q1ComputedMeanInput P x)
      (q1ComputedMeanInput P y) =
      if x=y then (q1ComparisonValue m (q1ComputedMeanWord P x) : ℂ) else 0 := by
  have h := congrFun (congrFun (q1_computed_mean_corner M m P) x) y
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,q1ComputedMeanFrame,
    Matrix.diagonal_apply] using h

private theorem fc_body_corner {M m W0 : ℕ} (P : BooleanDAGWord M m)
    (e : Fin M ↪ Fin W0) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber (fun _ : Fin (P.nodes+(4*m+1)) => false))
      (fcBody P e) (encodingFiber (fun _ => false)) = fcDiagonal P e := by
  ext x y
  rw [compress_encodingFiber_eq]
  simp only [fcBody,fc_clean,fc_mean_entry,fcDiagonal,Matrix.diagonal_apply]
  by_cases h : x=y
  · subst y
    simp [fcOutside]
  · have hn : ¬ (fcOutside e x y ∧ fcRead e x=fcRead e y) := by
      rintro ⟨ho,hr⟩
      apply h
      funext j
      by_cases hj : ∃ i,e i=j
      · obtain ⟨i,rfl⟩ := hj
        exact congrFun hr i
      · exact ho j hj
    by_cases ho : fcOutside e x y <;> by_cases hr : fcRead e x=fcRead e y <;>
      simp_all


private noncomputable def fcBankEquiv (A b : ℕ) : (Fin b → Reg A) ≃ Reg (b*A) :=
  (Equiv.curry (Fin b) (Fin A) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
private noncomputable def fcJoin (A W0 b : ℕ) :
    ((Fin b → Reg A) × Reg W0) ≃ Reg (W0+b*A) :=
  ((Equiv.prodCongr (fcBankEquiv A b) (Equiv.refl (Reg W0))).trans
    (Equiv.prodComm (Reg (b*A)) (Reg W0))).trans (regAppendEquiv W0 (b*A)).symm
private def fcOld (A W0 b : ℕ) (i : Fin W0) : Fin (W0+b*A) := Fin.castAdd (b*A) i
private def fcAux (A W0 b : ℕ) (j : Fin b) (i : Fin A) : Fin (W0+b*A) :=
  Fin.natAdd W0 (finProdFinEquiv (j,i))
private theorem fc_join_old (A W0 b : ℕ) (x : (Fin b → Reg A) × Reg W0) (i : Fin W0) :
    fcJoin A W0 b x (fcOld A W0 b i)=x.2 i := by
  have h := regAppendEquiv_apply_fst W0 (b*A) (fcJoin A W0 b x) i
  simpa [fcJoin,fcOld] using h.symm
private theorem fc_join_aux (A W0 b : ℕ) (x : (Fin b → Reg A) × Reg W0)
    (j : Fin b) (i : Fin A) : fcJoin A W0 b x (fcAux A W0 b j i)=x.1 j i := by
  have h := regAppendEquiv_apply_snd W0 (b*A) (fcJoin A W0 b x) (finProdFinEquiv (j,i))
  simpa [fcJoin,fcAux,fcBankEquiv,Equiv.arrowCongr] using h.symm


private theorem fc_column {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (x y : I) : ApplyGate U (Qatlib.Foundations.PureStateMath.Ket y) x=U x y := by
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem fc_extend_iff {a L : ℕ} (e : Fin a ↪ Fin L)
    (x y : Reg L) (z : Reg a) :
    x=wireContextExtend e y z ↔ z=fcRead e x ∧ fcOutside e x y := by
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

private theorem fc_context_eval {a L : ℕ} (e : Fin a ↪ Fin L)
    (y : Reg L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) (x : Reg L) :
    wireContextEmbed e y ψ x = if fcOutside e x y then ψ (fcRead e x) else 0 := by
  classical
  simp only [wireContextEmbed,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,fc_extend_iff]
  by_cases ho : fcOutside e x y <;> simp [ho]

private theorem fc_reconstruct {a L : ℕ} (e : Fin a ↪ Fin L) (y : Reg L) :
    wireContextExtend e y (fcRead e y)=y := by
  exact ((fc_extend_iff e y y (fcRead e y)).mpr ⟨rfl,fun _ _ => rfl⟩).symm

private theorem fc_mapped_kernel {a L : ℕ} (e : Fin a ↪ Fin L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) (x y : Reg L) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) x y =
      (if fcOutside e x y then (1:ℂ) else 0) *
        reflectionProgramMatrix gs (fcRead e x) (fcRead e y) := by
  have hk : wireContextEmbed e y (Qatlib.Foundations.PureStateMath.Ket (fcRead e y)) = Qatlib.Foundations.PureStateMath.Ket y := by
    rw [wire_context_ket,fc_reconstruct]
  have ht := wire_context_program a L e y gs hgs (Qatlib.Foundations.PureStateMath.Ket (fcRead e y))
  rw [hk,run_reflectionCompile,run_reflectionCompile] at ht
  have hx := congrFun ht x
  simpa only [fc_column,fc_context_eval,ite_mul,one_mul,zero_mul] using hx


private def fcInput {M m : ℕ} (P : BooleanDAGWord M m) (i : Fin M) :
    Fin (q1ComputedMeanWires P) := ⟨i.val,by have := i.isLt; dsimp [q1ComputedMeanWires]; omega⟩
private def fcLocalAux {M m : ℕ} (P : BooleanDAGWord M m) (i : Fin (P.nodes+(4*m+1))) :
    Fin (q1ComputedMeanWires P) := ⟨M+i.val,by have := i.isLt; dsimp [q1ComputedMeanWires]; omega⟩
private theorem fc_index_cases (A W0 b : ℕ) (j : Fin (W0+b*A)) :
    (∃ i,fcOld A W0 b i=j) ∨ ∃ k i,fcAux A W0 b k i=j := by
  by_cases h : j.val<W0
  · exact Or.inl ⟨⟨j.val,h⟩,Fin.ext rfl⟩
  · let t : Fin (b*A) := ⟨j.val-W0,by have := j.isLt; omega⟩
    obtain ⟨⟨k,i⟩,hk⟩ := finProdFinEquiv.surjective t
    refine Or.inr ⟨k,i,?_⟩
    apply Fin.ext
    have hv := congrArg Fin.val hk
    change W0+(finProdFinEquiv (k,i)).val=j.val
    dsimp only [t] at hv
    omega
private theorem fc_old_aux_ne (A W0 b : ℕ) (i : Fin W0) (k : Fin b) (j : Fin A) :
    fcOld A W0 b i ≠ fcAux A W0 b k j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val=W0+(finProdFinEquiv (k,j)).val at hv
  have := i.isLt
  omega
private theorem fc_aux_inj (A W0 b : ℕ) (k l : Fin b) (i j : Fin A)
    (h : fcAux A W0 b k i=fcAux A W0 b l j) : k=l ∧ i=j := by
  have hv := congrArg Fin.val h
  change W0+(finProdFinEquiv (k,i)).val=W0+(finProdFinEquiv (l,j)).val at hv
  have ht : finProdFinEquiv (k,i)=finProdFinEquiv (l,j) := Fin.ext (by omega)
  exact Prod.mk.inj (finProdFinEquiv.injective ht)

private theorem fc_mass_read {M m W0 b : ℕ} (P : BooleanDAGWord M m)
    (σ : Fin M ↪ Fin W0) (bank : Fin b)
    (e : Fin (q1ComputedMeanWires P) ↪ Fin (W0+b*(P.nodes+(4*m+1))))
    (hr : ∀ i,e (fcInput P i)=fcOld _ W0 b (σ i))
    (ha : ∀ i,e (fcLocalAux P i)=fcAux _ W0 b bank i)
    (x : (Fin b → Reg (P.nodes+(4*m+1))) × Reg W0) :
    fcRead e (fcJoin _ W0 b x)=fcLocal P σ (x.1 bank,x.2) := by
  funext i
  dsimp only [fcRead,fcLocal]
  split_ifs with hi
  · have he : e i=e (fcInput P ⟨i.val,hi⟩) := congrArg e (Fin.ext rfl)
    rw [he,hr,fc_join_old]
  · let j : Fin (P.nodes+(4*m+1)) := ⟨i.val-M,by
      have := i.isLt; dsimp only [q1ComputedMeanWires] at *; omega⟩
    have he : i=fcLocalAux P j := by apply Fin.ext; change i.val=M+(i.val-M); omega
    have hh : e i=e (fcLocalAux P j) := congrArg e he
    rw [hh,ha,fc_join_aux]

private theorem fc_mass_outside {M m W0 b : ℕ} (P : BooleanDAGWord M m)
    (σ : Fin M ↪ Fin W0) (bank : Fin b)
    (e : Fin (q1ComputedMeanWires P) ↪ Fin (W0+b*(P.nodes+(4*m+1))))
    (hr : ∀ i,e (fcInput P i)=fcOld _ W0 b (σ i))
    (ha : ∀ i,e (fcLocalAux P i)=fcAux _ W0 b bank i)
    (x y : (Fin b → Reg (P.nodes+(4*m+1))) × Reg W0) :
    fcOutside e (fcJoin _ W0 b x) (fcJoin _ W0 b y) ↔
      (∀ k : Fin b,k ≠ bank → x.1 k=y.1 k) ∧ fcOutside σ x.2 y.2 := by
  have hc (i : Fin (q1ComputedMeanWires P)) :
      (∃ j,i=fcInput P j) ∨ ∃ j,i=fcLocalAux P j := by
    by_cases hi : i.val<M
    · exact Or.inl ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · refine Or.inr ⟨⟨i.val-M,by have := i.isLt; dsimp only [q1ComputedMeanWires] at *; omega⟩,?_⟩
      apply Fin.ext
      change i.val=M+(i.val-M)
      omega
  constructor
  · intro h
    constructor
    · intro k hk
      funext i
      have hout : ¬ ∃ j,e j=fcAux _ W0 b k i := by
        rintro ⟨j,hj⟩
        rcases hc j with ⟨t,rfl⟩ | ⟨t,rfl⟩
        · rw [hr] at hj
          exact fc_old_aux_ne _ W0 b (σ t) k i hj
        · rw [ha] at hj
          exact hk (fc_aux_inj _ W0 b bank k t i hj).1.symm
      simpa only [fc_join_aux] using h _ hout
    · intro j hj
      have hout : ¬ ∃ i,e i=fcOld _ W0 b j := by
        rintro ⟨i,hi⟩
        rcases hc i with ⟨t,rfl⟩ | ⟨t,rfl⟩
        · rw [hr] at hi
          apply hj
          exact ⟨t,Fin.ext (show (σ t).val=j.val from congrArg (fun z : Fin (W0+b*(P.nodes+(4*m+1))) => z.val) hi)⟩
        · rw [ha] at hi
          exact fc_old_aux_ne _ W0 b j bank t hi.symm
      simpa only [fc_join_old] using h _ hout
  · rintro ⟨hb,hs⟩ j hj
    rcases fc_index_cases (P.nodes+(4*m+1)) W0 b j with ⟨i,rfl⟩ | ⟨k,i,rfl⟩
    · rw [fc_join_old,fc_join_old]
      apply hs
      rintro ⟨t,ht⟩
      apply hj
      exact ⟨fcInput P t,by rw [hr,ht]⟩
    · rw [fc_join_aux,fc_join_aux]
      have hk : k ≠ bank := by
        intro he
        subst k
        exact hj ⟨fcLocalAux P i,ha i⟩
      exact congrFun (hb k hk) i

private theorem fc_mass_matrix {M m W0 b : ℕ} (P : BooleanDAGWord M m)
    (σ : Fin M ↪ Fin W0) (bank : Fin b)
    (e : Fin (q1ComputedMeanWires P) ↪ Fin (W0+b*(P.nodes+(4*m+1))))
    (hr : ∀ i,e (fcInput P i)=fcOld _ W0 b (σ i))
    (ha : ∀ i,e (fcLocalAux P i)=fcAux _ W0 b bank i) :
    reflectionProgramMatrix ((q1ComputedMeanSteps P).map (knownWireGateMap e)) =
      relabelGate (fcJoin _ W0 b) (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift bank (fcBody P σ)) := by
  ext x y
  obtain ⟨x,rfl⟩ := (fcJoin _ W0 b).surjective x
  obtain ⟨y,rfl⟩ := (fcJoin _ W0 b).surjective y
  rw [fc_mapped_kernel e _ (q1_computed_mean_resources M m P).1,
    fc_mass_read P σ bank e hr ha,fc_mass_read P σ bank e hr ha]
  rw [fc_mass_outside P σ bank e hr ha]
  simp only [relabelGate,Matrix.reindex_apply,Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift,fcBody]
  by_cases hb : ∀ k : Fin b,k ≠ bank → x.1 k=y.1 k <;>
    by_cases hs : fcOutside σ x.2 y.2 <;> simp [hb,hs]


private noncomputable def fcOldLift {K I : Type*} [DecidableEq K] (b : ℕ)
    (U : Matrix I I ℂ) : Matrix ((Fin b → K) × I) ((Fin b → K) × I) ℂ :=
  fun x y => (if x.1=y.1 then (1:ℂ) else 0)*U x.2 y.2
private theorem fc_old_read {A W0 b : ℕ}
    (e : Fin W0 ↪ Fin (W0+b*A)) (he : ∀ i,e i=fcOld A W0 b i)
    (x : (Fin b → Reg A) × Reg W0) : fcRead e (fcJoin A W0 b x)=x.2 := by
  funext i
  exact (congrArg (fcJoin A W0 b x) (he i)).trans (fc_join_old A W0 b x i)
private theorem fc_old_outside {A W0 b : ℕ}
    (e : Fin W0 ↪ Fin (W0+b*A)) (he : ∀ i,e i=fcOld A W0 b i)
    (x y : (Fin b → Reg A) × Reg W0) :
    fcOutside e (fcJoin A W0 b x) (fcJoin A W0 b y) ↔ x.1=y.1 := by
  constructor
  · intro h
    funext k i
    have hn : ¬ ∃ j,e j=fcAux A W0 b k i := by
      rintro ⟨j,hj⟩
      rw [he] at hj
      exact fc_old_aux_ne A W0 b j k i hj
    simpa only [fc_join_aux] using h _ hn
  · intro h j hj
    rcases fc_index_cases A W0 b j with ⟨i,rfl⟩ | ⟨k,i,rfl⟩
    · exact False.elim (hj ⟨i,he i⟩)
    · rw [fc_join_aux,fc_join_aux,h]
private theorem fc_old_matrix {A W0 b : ℕ}
    (e : Fin W0 ↪ Fin (W0+b*A)) (he : ∀ i,e i=fcOld A W0 b i)
    (gs : List (ReflectionGate W0)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) =
      relabelGate (fcJoin A W0 b) (fcOldLift (K := Reg A) b (reflectionProgramMatrix gs)) := by
  ext x y
  obtain ⟨x,rfl⟩ := (fcJoin A W0 b).surjective x
  obtain ⟨y,rfl⟩ := (fcJoin A W0 b).surjective y
  rw [fc_mapped_kernel e gs hgs,fc_old_read e he,fc_old_read e he,fc_old_outside e he]
  simp only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,fcOldLift]
  by_cases h : x.1=y.1 <;> simp [h]
private theorem fc_join_zero (A W0 b : ℕ) :
    fcJoin A W0 b ((fun _ _ => false),(fun _ => false))=(fun _ => false) := by
  funext j
  rcases fc_index_cases A W0 b j with ⟨i,rfl⟩ | ⟨k,i,rfl⟩
  · exact fc_join_old A W0 b _ i
  · exact fc_join_aux A W0 b _ k i
private theorem fc_frame_pull {A W0 b : ℕ} {B : Type*}
    (e : Fin W0 ↪ Fin (W0+b*A)) (he : ∀ i,e i=fcOld A W0 b i)
    (F : Matrix (Reg W0) B ℂ) :
    q1MassFreshFrame e F =
      (encodingFiber (I := Reg W0) (fun _ : Fin b => (fun _ : Fin A => false))*F).submatrix
        (fcJoin A W0 b).symm id := by
  ext x c
  obtain ⟨x,rfl⟩ := (fcJoin A W0 b).surjective x
  change wireContextEmbed e (fun _ => false) (fun z => F z c) (fcJoin A W0 b x)=_
  rw [←fc_join_zero A W0 b,fc_context_eval,fc_old_read e he,fc_old_outside e he]
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.mul_apply,
    encodingFiber_apply]
  by_cases h : x.1=(fun _ _ => false)
  · simp [h,Prod.ext_iff]
  · have hn : ∀ z : Reg W0,x ≠ ((fun _ _ => false),z) := fun z hz => h (congrArg Prod.fst hz)
    simp [h,hn]
private theorem fc_compress_reindex {I H B C : Type*} [Fintype I] [Fintype H]
    (e : I ≃ H) (F : Matrix I B ℂ) (G : Matrix I C ℂ) (U : Matrix I I ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (F.submatrix e.symm id) (relabelGate e U) (G.submatrix e.symm id) =
      Qatlib.Concepts.Execution.WorkspaceCP.compress F U G := by
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress,relabelGate,Matrix.reindex_apply,Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl
private theorem fc_iso_reindex {I H B : Type*} [Fintype I] [Fintype H] [DecidableEq B]
    (e : I ≃ H) (F : Matrix I B ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (F.submatrix e.symm id) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at *
  simpa only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    using hF
private theorem fc_frame_iso {A W0 b : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (e : Fin W0 ↪ Fin (W0+b*A)) (he : ∀ i,e i=fcOld A W0 b i)
    (F : Matrix (Reg W0) B ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshFrame e F) := by
  rw [fc_frame_pull e he F]
  apply fc_iso_reindex
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at *
  rw [Matrix.conjTranspose_mul]
  have hE := encodingFiber_isIsometry (I := Reg W0) (fun _ : Fin b => (fun _ : Fin A => false))
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at hE
  calc (Fᴴ*(encodingFiber (I := Reg W0) (fun _ : Fin b => (fun _ : Fin A => false)))ᴴ)*
      (encodingFiber (I := Reg W0) (fun _ : Fin b => (fun _ : Fin A => false))*F) =
      Fᴴ*((encodingFiber (I := Reg W0) (fun _ : Fin b => (fun _ : Fin A => false)))ᴴ*
        encodingFiber (I := Reg W0) (fun _ : Fin b => (fun _ : Fin A => false)))*F := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hE,Matrix.mul_one,hF]


section
variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

omit [Fintype K] [Fintype I] [DecidableEq I] in
private theorem ff_fresh_adjoint {m : ℕ} (j : Fin m)
    (V : Matrix (K × I) (K × I) ℂ) :
    (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j V)ᴴ=Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j Vᴴ := by
  ext x y
  by_cases ho : ∀ k : Fin m, k≠j → x.1 k=y.1 k
  · have hr : ∀ k : Fin m, k≠j → y.1 k=x.1 k := fun k hk => (ho k hk).symm
    simp only [Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift,Matrix.of_apply,Matrix.conjTranspose_apply,
      if_pos ho,if_pos hr,one_mul]
  · have hr : ¬ (∀ k : Fin m, k≠j → y.1 k=x.1 k) := by
      intro hh
      exact ho (fun k hk => (hh k hk).symm)
    simp only [Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift,Matrix.of_apply,Matrix.conjTranspose_apply,
      if_neg ho,if_neg hr,zero_mul,star_zero]

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] in
private theorem ff_preserves_adjoint {m : ℕ} {j : Fin m}
    {T : Matrix ((Fin m → K) × I) ((Fin m → K) × I) ℂ}
    (hT : Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPreserves j T) : Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPreserves j Tᴴ := by
  intro x y h
  simp only [Matrix.conjTranspose_apply,hT y x (Ne.symm h),star_zero]

private theorem ff_fresh_corner_left {m : ℕ} (j : Fin m) (seed : K)
    (T : Matrix ((Fin m → K) × I) ((Fin m → K) × I) ℂ)
    (V : Matrix (K × I) (K × I) ℂ) (hT : Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPreserves j T) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber (fun _ : Fin m => seed))
      (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j V*T)
      (encodingFiber (fun _ : Fin m => seed)) =
      Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber seed) V (encodingFiber seed) *
      Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber (fun _ : Fin m => seed)) T
        (encodingFiber (fun _ : Fin m => seed)) := by
  have hh := congrArg Matrix.conjTranspose
    (Qatlib.Concepts.OperatorAccess.EncodedAccess.fresh_corner_product j seed Tᴴ Vᴴ (ff_preserves_adjoint hT))
  simpa only [Qatlib.Concepts.Execution.WorkspaceCP.compress_adjoint,Matrix.conjTranspose_mul,
    ff_fresh_adjoint,Matrix.conjTranspose_conjTranspose] using hh


end

private theorem fc_old_preserves {K I : Type*} [DecidableEq K] {b : ℕ}
    (j : Fin b) (U : Matrix I I ℂ) : Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPreserves j (fcOldLift (K := K) b U) := by
  intro x y h
  have hn : x.1 ≠ y.1 := fun he => h (congrFun he j)
  simp only [fcOldLift,if_neg hn,zero_mul]
private theorem fc_old_corner {K I : Type*} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (b : ℕ) (seed : K) (U : Matrix I I ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber (fun _ : Fin b => seed)) (fcOldLift (K := K) b U)
      (encodingFiber (fun _ : Fin b => seed)) = U := by
  ext x y
  rw [compress_encodingFiber_eq]
  simp [fcOldLift]
private theorem fc_two_corner {M m W0 b : ℕ} (P : BooleanDAGWord M m)
    (σ : Fin M ↪ Fin W0) (j k : Fin b) (hjk : j ≠ k)
    (U : Matrix (Reg W0) (Reg W0) ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber (fun _ : Fin b => (fun _ : Fin (P.nodes+(4*m+1)) => false)))
      (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift k (fcBody P σ)*fcOldLift b U*Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (fcBody P σ))
      (encodingFiber (fun _ : Fin b => (fun _ : Fin (P.nodes+(4*m+1)) => false))) =
      fcDiagonal P σ * U * fcDiagonal P σ := by
  rw [Qatlib.Concepts.OperatorAccess.EncodedAccess.fresh_corner_product j (fun _ => false) _ _
    ((Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift_preserves j k hjk _).mul (fc_old_preserves j U))]
  rw [ff_fresh_corner_left k (fun _ => false) _ _ (fc_old_preserves k U),
    fc_old_corner,fc_body_corner]
private theorem fc_one_corner {M m W0 b : ℕ} (P : BooleanDAGWord M m)
    (σ : Fin M ↪ Fin W0) (j : Fin b) (U : Matrix (Reg W0) (Reg W0) ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber (fun _ : Fin b => (fun _ : Fin (P.nodes+(4*m+1)) => false)))
      (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (fcBody P σ)*fcOldLift b U)
      (encodingFiber (fun _ : Fin b => (fun _ : Fin (P.nodes+(4*m+1)) => false))) =
      fcDiagonal P σ * U := by
  rw [ff_fresh_corner_left j (fun _ => false) _ _ (fc_old_preserves j U),
    fc_old_corner,fc_body_corner]
private theorem fc_compress_frames {I H B C : Type*} [Fintype I] [Fintype H]
    (E : Matrix H I ℂ) (F : Matrix I B ℂ) (G : Matrix I C ℂ) (U : Matrix H H ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (E*F) U (E*G)=Fᴴ*Qatlib.Concepts.Execution.WorkspaceCP.compress E U E*G := by
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]


private def fcShared (N W0 : ℕ) (h0 : 2*N.size+4≤W0) :
    Fin (2*N.size+2) ↪ Fin W0 where
  toFun i := if hi : i.val<2*N.size then ⟨i.val,by omega⟩
    else if i.val=2*N.size then ⟨2*N.size+2,by omega⟩
    else ⟨2*N.size+3,by omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp only at hv
    split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega

private abbrev fcTailE (M m : ℕ) (P : BooleanDAGWord (M+4) m) :=
  q1TailMatrixLabelInject M m P
private def fcTailB (M m : ℕ) (P : BooleanDAGWord (M+4) m) (s : Reg M) :=
  q1ComputedMeanInput P (q1TailInput M s (fun _ => false))
private theorem fc_tail_at (M m : ℕ) (P : BooleanDAGWord (M+4) m) (s : Reg M)
    (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1ComputedMeanInput P (q1TailInput M s (q1FormedEntryBits i k)) ((fcTailE M m P) j) =
      q1FormedEntryBits i k j := by
  change (if hj : M+j.val < M+4 then
    q1TailInput M s (q1FormedEntryBits i k) ⟨M+j.val,hj⟩ else false) = _
  have hj := j.isLt
  have hn : ¬M+j.val < M := by omega
  simp (disch := omega) [q1TailInput,hn]
private theorem fc_tail_input (M m : ℕ) (P : BooleanDAGWord (M+4) m) (s : Reg M)
    (i k : Fin 2 × Fin 2) :
    q1EntryLabelInput (fcTailE M m P) (fcTailB M m P s) i k =
      q1ComputedMeanInput P (q1TailInput M s (q1FormedEntryBits i k)) := by
  funext j
  by_cases hj : ∃ t, (fcTailE M m P) t=j
  · obtain ⟨t,rfl⟩ := hj
    rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).1,fc_tail_at]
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
      simp [fcTailB,q1ComputedMeanInput,q1TailInput,hm,hb]
    · simp [fcTailB,q1ComputedMeanInput,hm]

private def fcTailBound (N m : ℕ) (P : BooleanDAGWord (2*N.size+4) m) :
    2*N.size+4≤q1ComputedMeanWires P := by dsimp only [q1ComputedMeanWires]; omega

private def fcLiteralInput (N m : ℕ) (P : BooleanDAGWord (2*N.size+4) m)
    (a : Q1AliasCoords N) : Reg (q1ComputedMeanWires P) :=
  q1ComputedMeanInput P (q1TailInput (2*N.size)
    (q1FrequencyRitzMatrixPrefix N a.2.1 a.2.2) (q1FormedEntryBits (0,0) a.1))

private theorem fc_literal_raw (N m : ℕ) (P : BooleanDAGWord (2*N.size+4) m)
    (h0 : 2*N.size+4≤q1ComputedMeanWires P) (a : Q1AliasCoords N) :
    fcRead (fcShared N (q1ComputedMeanWires P) h0) (fcLiteralInput N m P a)=
      q1NodalGreenInput N a.2.1 a.2.2 a.1 := by
  funext i
  have hi := i.isLt
  by_cases hl : i.val<2*N.size
  · have hw : i.val<2*N.size+4 := by omega
    simp (disch := omega) [fcRead,fcShared,hl,fcLiteralInput,q1ComputedMeanInput,
      q1TailInput,q1FrequencyRitzMatrixPrefix,booleanWordAdderInput,q1NodalGreenInput,hw]
  · by_cases he : i.val=2*N.size
    · have hn : ¬2*N.size<N.size := by omega
      simp (disch := omega) [fcRead,fcShared,he,fcLiteralInput,q1ComputedMeanInput,
        q1TailInput,q1FormedEntryBits,q1NodalGreenInput,hn]
    · have he' : i.val=2*N.size+1 := by omega
      have hn : ¬2*N.size+1<N.size := by omega
      simp (disch := omega) [fcRead,fcShared,he',fcLiteralInput,q1ComputedMeanInput,
        q1TailInput,q1FormedEntryBits,q1NodalGreenInput,hn]

private theorem fc_tail_frame_literal (N m : ℕ) (P : BooleanDAGWord (2*N.size+4) m)
    (x : Reg (q1ComputedMeanWires P)) (a : Q1AliasCoords N) :
    q1TailFamilyFrame (2*N.size) m P
      (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2) x a =
        Qatlib.Foundations.PureStateMath.Ket (fcLiteralInput N m P a) x := by
  change (if x=q1EntryLabelInput (fcTailE (2*N.size) m P)
    (fcTailB (2*N.size) m P (q1FrequencyRitzMatrixPrefix N a.2.1 a.2.2)) (0,0) a.1
      then (1:ℂ) else 0)=_
  rw [fc_tail_input]
  rfl

private theorem fc_tail_diagonal_port (N r m : ℕ) (P : BooleanDAGWord (2*N.size+4) m)
    (h0 : 2*N.size+4≤q1ComputedMeanWires P) :
    fcDiagonal (q1MassAmplitudeProgram N r) (fcShared N (q1ComputedMeanWires P) h0)*
      q1TailFamilyFrame (2*N.size) m P
        (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2) =
    q1TailFamilyFrame (2*N.size) m P
      (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2)*
        q1MassFreshMeanDiagonal N r := by
  ext x a
  simp only [fcDiagonal,q1MassFreshMeanDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,
    fc_tail_frame_literal]
  by_cases hx : x=fcLiteralInput N m P a
  · subst x
    simp only [Qatlib.Foundations.PureStateMath.Ket,ite_true,mul_one,one_mul]
    have h := congrArg (fun x : Reg (2*N.size+2) =>
      (q1ComparisonValue (q1MassAmplitudeThresholdBits r)
        (q1ComputedMeanWord (q1MassAmplitudeProgram N r) x):ℂ))
      (fc_literal_raw N m P h0 a)
    exact h
  · simp only [Qatlib.Foundations.PureStateMath.Ket,if_neg hx,mul_zero,zero_mul]

private theorem fc_D_diagonal_port (N p : ℕ)
    (h0 : 2*N.size+4≤q1NodalDirectFrequencyWidth N (p+1)) :
    fcDiagonal (q1MassAmplitudeProgram N (p+6))
      (fcShared N (q1NodalDirectFrequencyWidth N (p+1)) h0)*
        q1NodalDirectFrequencyFrame N (p+1) =
      q1NodalDirectFrequencyFrame N (p+1)*q1MassFreshMeanDiagonal N (p+6) := by
  exact fc_tail_diagonal_port N (p+6) _ (q1NodalDirectEntryProgram N (p+1)) h0

private theorem fc_J_diagonal_port (n p : ℕ)
    (h0 : 2*(2^n).size+4≤q1NodalNewNodeAccessWidth n (p+1)) :
    fcDiagonal (q1MassAmplitudeProgram (2^n) (p+4))
      (fcShared (2^n) (q1NodalNewNodeAccessWidth n (p+1)) h0)*
        q1NodalNewNodeAccessFamilyFrame n (p+1) =
      q1NodalNewNodeAccessFamilyFrame n (p+1)*q1MassFreshMeanDiagonal (2^n) (p+4) := by
  exact fc_tail_diagonal_port (2^n) (p+4) _ (q1NodalNewNodeAccessProgram n (p+1)) h0

private theorem fc_D_family_iso (N : ℕ) [NeZero N] (p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalDirectFrequencyFrame N p) :=
  (q1_nodal_direct_frequency_block_encoding_all_sizes N p).left_isometry
private theorem fc_J_family_iso (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessFamilyFrame n p) :=
  (q1_nodal_new_node_frequency_block_encoding n p).left_isometry
private theorem fc_J_right_iso (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalNewNodeAccessRightFrame n p) :=
  (q1_nodal_new_node_access_block_encoding n p).right_isometry



private theorem fc_mass_raw (N r W0 b : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin b)
    (i : Fin (2*N.size+2)) :
    q1MassFreshMassMap N r W0 b h0 bank (fcInput (q1MassAmplitudeProgram N r) i) =
      fcOld (q1MassFreshAux N r) W0 b (fcShared N W0 h0 i) := by
  apply Fin.ext
  have hi := i.isLt
  simp only [q1MassFreshMassMap,Function.Embedding.coeFn_mk,fcInput,fcShared,fcOld]
  split_ifs <;> simp only [Fin.val_castAdd]
  omega
private theorem fc_mass_aux (N r W0 b : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin b)
    (i : Fin (q1MassFreshAux N r)) :
    q1MassFreshMassMap N r W0 b h0 bank (fcLocalAux (q1MassAmplitudeProgram N r) i) =
      fcAux (q1MassFreshAux N r) W0 b bank i := by
  apply Fin.ext
  have hi := i.isLt
  have hn : ¬2*N.size+2+i.val<2*N.size := by omega
  have he : ¬2*N.size+2+i.val=2*N.size := by omega
  have hf : ¬2*N.size+2+i.val=2*N.size+1 := by omega
  simp only [q1MassFreshMassMap,Function.Embedding.coeFn_mk,fcLocalAux,
    q1NodalGreenInputWidth,dif_neg hn,if_neg he,if_neg hf,fcAux]
  change W0+bank.val*q1MassFreshAux N r+(2*N.size+2+i.val-(2*N.size+2)) =
    W0+(i.val+q1MassFreshAux N r*bank.val)
  rw [Nat.mul_comm (q1MassFreshAux N r) bank.val]
  omega
private theorem fc_mass_actual (N r W0 b : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin b) :
    reflectionProgramMatrix ((q1MassAmplitudeAccessSteps N r).map
      (knownWireGateMap (q1MassFreshMassMap N r W0 b h0 bank))) =
      relabelGate (fcJoin (q1MassFreshAux N r) W0 b)
        (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift bank (fcBody (q1MassAmplitudeProgram N r) (fcShared N W0 h0))) := by
  exact fc_mass_matrix (q1MassAmplitudeProgram N r) (fcShared N W0 h0) bank
    (q1MassFreshMassMap N r W0 b h0 bank) (fc_mass_raw N r W0 b h0 bank)
    (fc_mass_aux N r W0 b h0 bank)
private theorem fc_old_actual (N r W0 b : ℕ) (gs : List (ReflectionGate W0))
    (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (q1MassFreshOldMap N r W0 b))) =
      relabelGate (fcJoin (q1MassFreshAux N r) W0 b)
        (fcOldLift (K := Reg (q1MassFreshAux N r)) b (reflectionProgramMatrix gs)) := by
  apply fc_old_matrix _ _ gs hgs
  intro i
  rfl


private theorem fc_diagonal_adjoint {M m W0 : ℕ} (P : BooleanDAGWord M m)
    (e : Fin M ↪ Fin W0) : (fcDiagonal P e)ᴴ=fcDiagonal P e := by
  simp only [fcDiagonal,Matrix.diagonal_conjTranspose,Pi.star_def,Complex.star_def,Complex.conj_ofReal]
private theorem fc_mean_adjoint (N r : ℕ) :
    (q1MassFreshMeanDiagonal N r)ᴴ=q1MassFreshMeanDiagonal N r := by
  simp only [q1MassFreshMeanDiagonal,Matrix.diagonal_conjTranspose,Pi.star_def,
    Complex.star_def,Complex.conj_ofReal]
private theorem fc_port_left {M m W0 : ℕ} {B : Type*} [Fintype B]
    (P : BooleanDAGWord M m) (e : Fin M ↪ Fin W0) (F : Matrix (Reg W0) B ℂ)
    (Q : Matrix B B ℂ) (hQ : Qᴴ=Q) (h : fcDiagonal P e*F=F*Q) :
    Fᴴ*fcDiagonal P e=Q*Fᴴ := by
  have hh := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul,fc_diagonal_adjoint,hQ] using hh
private theorem fcDBound (N p : ℕ) : 2*N.size+4≤q1NodalDirectFrequencyWidth N (p+1) := by
  dsimp only [q1NodalDirectFrequencyWidth,q1ComputedMeanWires,q1FrequencyRitzInputWidth]
  omega
private theorem fcJBound (n p : ℕ) : 2*(2^n).size+4≤q1NodalNewNodeAccessWidth n (p+1) := by
  dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
  omega
private theorem fc_D_legal (N p : ℕ) :
    reflectionLegal (q1NodalDirectFrequencySteps N (p+1)) := by
  change reflectionLegal (q1TailMatrixSteps (2*N.size)
    (q1NodalDirectEntryThresholdBits (p+1)) (q1NodalDirectEntryProgram N (p+1)))
  exact (q1_tail_matrix_resources (2*N.size) (q1NodalDirectEntryThresholdBits (p+1))
    (q1NodalDirectEntryProgram N (p+1))).1
private theorem fc_J_legal (n p : ℕ) : reflectionLegal (q1MassFreshJOldSteps n p) := by
  have h := (q1_nodal_new_node_access_resources n (p+1)).1
  change reflectionLegal (q1MassFreshJOldSteps n p ++ q1NodalNewNodeAccessFineSteps n (p+1)) at h
  rw [reflectionLegal_append] at h
  exact h.1

private theorem fc_D_word (N p : ℕ) :
    reflectionProgramMatrix (q1MassFreshGeneralSteps N p) =
      relabelGate (fcJoin (q1MassFreshAux N (p+6)) (q1NodalDirectFrequencyWidth N (p+1)) 2)
        (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift (K := Reg (q1MassFreshAux N (p+6)))
          (I := Reg (q1NodalDirectFrequencyWidth N (p+1))) (1 : Fin 2)
          (fcBody (q1MassAmplitudeProgram N (p+6))
            (fcShared N _ (fcDBound N p))) *
        fcOldLift (K := Reg (q1MassFreshAux N (p+6))) 2
          (reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1))) *
        Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift (K := Reg (q1MassFreshAux N (p+6)))
          (I := Reg (q1NodalDirectFrequencyWidth N (p+1))) (0 : Fin 2)
          (fcBody (q1MassAmplitudeProgram N (p+6))
            (fcShared N _ (fcDBound N p)))) := by
  simp only [q1MassFreshGeneralSteps,reflectionProgramMatrix_append,q1MassFreshGeneralMassSteps,
    q1MassFreshGeneralMassMap,q1MassFreshGeneralOldMap]
  have h1 := fc_mass_actual N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (fcDBound N p) (1 : Fin 2)
  have h0 := fc_mass_actual N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (fcDBound N p) (0 : Fin 2)
  have ho := fc_old_actual N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (q1NodalDirectFrequencySteps N (p+1)) (fc_D_legal N p)
  have hp := congrArg₂ (fun (X Y : Matrix (Reg (q1MassFreshGeneralWidth N p))
    (Reg (q1MassFreshGeneralWidth N p)) ℂ) => X*Y) h1
    (congrArg₂ (fun (X Y : Matrix (Reg (q1MassFreshGeneralWidth N p))
      (Reg (q1MassFreshGeneralWidth N p)) ℂ) => X*Y) ho h0)
  exact hp.trans (by
    simp only [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,Matrix.mul_assoc])
private theorem fc_J_word (n p : ℕ) :
    reflectionProgramMatrix (q1MassFreshJSteps n p) =
      relabelGate (fcJoin (q1MassFreshAux (2^n) (p+4)) (q1NodalNewNodeAccessWidth n (p+1)) 1)
        (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift (K := Reg (q1MassFreshAux (2^n) (p+4)))
          (I := Reg (q1NodalNewNodeAccessWidth n (p+1))) (0 : Fin 1)
          (fcBody (q1MassAmplitudeProgram (2^n) (p+4))
            (fcShared (2^n) _ (fcJBound n p))) *
        fcOldLift (K := Reg (q1MassFreshAux (2^n) (p+4))) 1
          (reflectionProgramMatrix (q1MassFreshJOldSteps n p))) := by
  simp only [q1MassFreshJSteps,reflectionProgramMatrix_append,q1MassFreshJMassSteps,
    q1MassFreshJMassMap,q1MassFreshJOldMap]
  have hm := fc_mass_actual (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1
    (fcJBound n p) (0 : Fin 1)
  have ho := fc_old_actual (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1
    (q1MassFreshJOldSteps n p) (fc_J_legal n p)
  have hp := congrArg₂ (fun (X Y : Matrix (Reg (q1MassFreshJWidth n p))
    (Reg (q1MassFreshJWidth n p)) ℂ) => X*Y) hm ho
  exact hp.trans (by
    simp only [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul])

private theorem fc_D_corner (N p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshGeneralFrame N p)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps N p)) (q1MassFreshGeneralFrame N p) =
    q1MassFreshMeanDiagonal N (p+6)*
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N (p+1))
        (reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1)))
        (q1NodalDirectFrequencyFrame N (p+1))*q1MassFreshMeanDiagonal N (p+6) := by
  have hf := fc_frame_pull (A := q1MassFreshAux N (p+6))
    (W0 := q1NodalDirectFrequencyWidth N (p+1)) (b := 2)
    (q1MassFreshOldMap N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2)
    (fun _ => rfl) (q1NodalDirectFrequencyFrame N (p+1))
  have hc := congrArg₂ (fun (L R : Matrix (Reg (q1MassFreshGeneralWidth N p))
    (Q1AliasCoords N) ℂ) => Qatlib.Concepts.Execution.WorkspaceCP.compress L
      (reflectionProgramMatrix (q1MassFreshGeneralSteps N p)) R) hf hf
  refine hc.trans ?_
  rw [fc_D_word]
  refine (fc_compress_reindex
    (fcJoin (q1MassFreshAux N (p+6)) (q1NodalDirectFrequencyWidth N (p+1)) 2)
    (encodingFiber (I := Reg (q1NodalDirectFrequencyWidth N (p+1)))
      (fun _ : Fin 2 => (fun _ : Fin (q1MassFreshAux N (p+6)) => false))*
        q1NodalDirectFrequencyFrame N (p+1))
    (encodingFiber (I := Reg (q1NodalDirectFrequencyWidth N (p+1)))
      (fun _ : Fin 2 => (fun _ : Fin (q1MassFreshAux N (p+6)) => false))*
        q1NodalDirectFrequencyFrame N (p+1)) _).trans ?_
  rw [fc_compress_frames]
  have hk := fc_two_corner (q1MassAmplitudeProgram N (p+6))
    (fcShared N _ (fcDBound N p)) (0 : Fin 2) (1 : Fin 2) (by decide)
    (reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1)))
  have ht := congrArg (fun (X : Matrix (Reg (q1NodalDirectFrequencyWidth N (p+1)))
    (Reg (q1NodalDirectFrequencyWidth N (p+1))) ℂ) =>
    (q1NodalDirectFrequencyFrame N (p+1))ᴴ*X*q1NodalDirectFrequencyFrame N (p+1)) hk
  refine ht.trans ?_
  have hr := fc_D_diagonal_port N p (fcDBound N p)
  have hl := fc_port_left _ _ _ _ (fc_mean_adjoint N (p+6)) hr
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress] at *
  calc _ = ((q1NodalDirectFrequencyFrame N (p+1))ᴴ *
      fcDiagonal (q1MassAmplitudeProgram N (p+6)) (fcShared N _ (fcDBound N p))) *
      reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1)) *
      (fcDiagonal (q1MassAmplitudeProgram N (p+6)) (fcShared N _ (fcDBound N p)) *
        q1NodalDirectFrequencyFrame N (p+1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl,hr]; simp only [Matrix.mul_assoc]
private theorem fc_J_corner (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
      (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p) =
    q1MassFreshMeanDiagonal (2^n) (p+4)*
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
        (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
        (q1NodalNewNodeAccessRightFrame n (p+1)) := by
  have hf := fc_frame_pull (A := q1MassFreshAux (2^n) (p+4))
    (W0 := q1NodalNewNodeAccessWidth n (p+1)) (b := 1)
    (q1MassFreshOldMap (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1)
    (fun _ => rfl) (q1NodalNewNodeAccessFamilyFrame n (p+1))
  have hg := fc_frame_pull (A := q1MassFreshAux (2^n) (p+4))
    (W0 := q1NodalNewNodeAccessWidth n (p+1)) (b := 1)
    (q1MassFreshOldMap (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1)
    (fun _ => rfl) (q1NodalNewNodeAccessRightFrame n (p+1))
  have hc := congrArg₂ (fun (L : Matrix (Reg (q1MassFreshJWidth n p))
    (Q1AliasCoords (2^n)) ℂ) (R : Matrix (Reg (q1MassFreshJWidth n p))
    (Q1NodalNewNodeCoords (2^n)) ℂ) => Qatlib.Concepts.Execution.WorkspaceCP.compress L
      (reflectionProgramMatrix (q1MassFreshJSteps n p)) R) hf hg
  refine hc.trans ?_
  rw [fc_J_word]
  refine (fc_compress_reindex
    (fcJoin (q1MassFreshAux (2^n) (p+4)) (q1NodalNewNodeAccessWidth n (p+1)) 1)
    (encodingFiber (I := Reg (q1NodalNewNodeAccessWidth n (p+1)))
      (fun _ : Fin 1 => (fun _ : Fin (q1MassFreshAux (2^n) (p+4)) => false))*
        q1NodalNewNodeAccessFamilyFrame n (p+1))
    (encodingFiber (I := Reg (q1NodalNewNodeAccessWidth n (p+1)))
      (fun _ : Fin 1 => (fun _ : Fin (q1MassFreshAux (2^n) (p+4)) => false))*
        q1NodalNewNodeAccessRightFrame n (p+1)) _).trans ?_
  rw [fc_compress_frames]
  have hk := fc_one_corner (q1MassAmplitudeProgram (2^n) (p+4))
    (fcShared (2^n) _ (fcJBound n p)) (0 : Fin 1)
    (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
  have ht := congrArg (fun (X : Matrix (Reg (q1NodalNewNodeAccessWidth n (p+1)))
    (Reg (q1NodalNewNodeAccessWidth n (p+1))) ℂ) =>
    (q1NodalNewNodeAccessFamilyFrame n (p+1))ᴴ*X*q1NodalNewNodeAccessRightFrame n (p+1)) hk
  refine ht.trans ?_
  have hr := fc_J_diagonal_port n p (fcJBound n p)
  have hl := fc_port_left _ _ _ _ (fc_mean_adjoint (2^n) (p+4)) hr
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress] at *
  calc _ = ((q1NodalNewNodeAccessFamilyFrame n (p+1))ᴴ *
      fcDiagonal (q1MassAmplitudeProgram (2^n) (p+4)) (fcShared (2^n) _ (fcJBound n p))) *
      reflectionProgramMatrix (q1MassFreshJOldSteps n p)*q1NodalNewNodeAccessRightFrame n (p+1) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl]; simp only [Matrix.mul_assoc]


/-- The actual two independent mass-bank calls enclose the same all-size
frequency word on its entire old workspace, including old failure work. -/
theorem q1_mass_fresh_D_exact_corner_all_sizes (N : ℕ) [NeZero N] (p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshGeneralFrame N p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshGeneralFrame N p)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps N p)) (q1MassFreshGeneralFrame N p) =
      q1MassFreshMeanDiagonal N (p+6) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N (p+1))
          (reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1)))
          (q1NodalDirectFrequencyFrame N (p+1)) * q1MassFreshMeanDiagonal N (p+6) := by
  refine ⟨?_,fc_D_corner N p⟩
  exact fc_frame_iso (A := q1MassFreshAux N (p+6))
    (W0 := q1NodalDirectFrequencyWidth N (p+1)) (b := 2)
    (q1MassFreshGeneralOldMap N p) (fun _ => rfl) _ (fc_D_family_iso N (p+1))


/-- Exact same-word corners with genuinely fresh auxiliary banks. -/
theorem q1_mass_fresh_exact_corners :
  ∀ n p : ℕ,
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshDFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJFamilyFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJRightFrame n p) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshDFrame n p)
    (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassFreshDFrame n p) =
      q1MassFreshMeanDiagonal (2^n) (p+6) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectAccessFamilyFrame n (p+1))
          (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n (p+1)))
          (q1NodalDirectAccessFamilyFrame n (p+1)) *
        q1MassFreshMeanDiagonal (2^n) (p+6) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
    (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p) =
      q1MassFreshMeanDiagonal (2^n) (p+4) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
          (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
          (q1NodalNewNodeAccessRightFrame n (p+1)) := by
  intro n p
  refine ⟨?_,?_,?_,fc_D_corner (2^n) p,fc_J_corner n p⟩
  · exact fc_frame_iso (A := q1MassFreshAux (2^n) (p+6))
      (W0 := q1NodalDirectAccessWidth n (p+1)) (b := 2) (q1MassFreshDOldMap n p) (fun _ => rfl) _ (fc_D_family_iso (2^n) (p+1))
  · exact fc_frame_iso (A := q1MassFreshAux (2^n) (p+4))
      (W0 := q1NodalNewNodeAccessWidth n (p+1)) (b := 1) (q1MassFreshJOldMap n p) (fun _ => rfl) _ (fc_J_family_iso n (p+1))
  · exact fc_frame_iso (A := q1MassFreshAux (2^n) (p+4))
      (W0 := q1NodalNewNodeAccessWidth n (p+1)) (b := 1) (q1MassFreshJOldMap n p) (fun _ => rfl) _ (fc_J_right_iso n (p+1))

end QuantumAlgorithmResearch.RitzQuantumAccess
