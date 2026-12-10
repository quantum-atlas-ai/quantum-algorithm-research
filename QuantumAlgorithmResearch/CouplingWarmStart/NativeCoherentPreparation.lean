import QuantumAlgorithmResearch.CouplingWarmStart.CoherentWarmCertificate
import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeMCX
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreWord
import QuantumAlgorithmResearch.CouplingWarmStart.BasisLoading
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-! Actual fixed local-H preparation words on the original data wires and one
shared clean bank. The legal matrix is connected by full rectangular
intertwining; compression alone is not a semantic guarantee. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

/-- Literal data followed by an explicitly initialized zero work bank. -/
def hcNativeCoherentInput {n : ℕ} (w : ℕ) (x : Reg n) : Reg (n+w) :=
  (regAppendEquiv n w).symm (x, ZeroStr w)

@[simp] private theorem prep_input_data {n : ℕ} (w : ℕ) (x : Reg n) (v : Fin n) :
    hcNativeCoherentInput w x (Fin.castAdd w v) = x v := by
  have h := congrArg (fun z : Reg n × Reg w => z.1 v)
    ((regAppendEquiv n w).apply_symm_apply (x, ZeroStr w))
  exact h

@[simp] private theorem prep_input_work {n : ℕ} (w : ℕ) (x : Reg n) (v : Fin w) :
    hcNativeCoherentInput w x (Fin.natAdd n v) = false := by
  have h := congrArg (fun z : Reg n × Reg w => z.2 v)
    ((regAppendEquiv n w).apply_symm_apply (x, ZeroStr w))
  exact h

private theorem prep_input_injective {n : ℕ} (w : ℕ) :
    Function.Injective (hcNativeCoherentInput (n:=n) w) := by
  intro x y h
  funext v
  simpa using congrFun h (Fin.castAdd w v)

private theorem prep_input_update {n : ℕ} (w : ℕ) (x : Reg n) (v : Fin n) (b : Bool) :
    Function.update (hcNativeCoherentInput w x) (Fin.castAdd w v) b =
      hcNativeCoherentInput w (Function.update x v b) := by
  apply (regAppendEquiv n w).injective
  apply Prod.ext
  · funext u
    change Function.update (hcNativeCoherentInput w x) (Fin.castAdd w v) b (Fin.castAdd w u) =
      hcNativeCoherentInput w (Function.update x v b) (Fin.castAdd w u)
    rw [prep_input_data]
    by_cases h : u=v
    · subst u; simp
    · rw [Function.update_of_ne (by simpa using h), prep_input_data, Function.update_of_ne h]
  · funext u
    change Function.update (hcNativeCoherentInput w x) (Fin.castAdd w v) b (Fin.natAdd n u) =
      hcNativeCoherentInput w (Function.update x v b) (Fin.natAdd n u)
    rw [Function.update_of_ne (by intro he; have := congrArg Fin.val he; simp at this; omega)]
    simp

private def prep_work {n : ℕ} (w d : ℕ) : List (Fin (n+w)) :=
  ((List.finRange w).map (Fin.natAdd n)).take (d-2)

/-- Exactly the original local word, with only its required scratch prefix. -/
def hcNativeCoherentLocalWord {n : ℕ} (w : ℕ) (v : Fin n) (L : List (Fin n)) :
    List FiniteGateCode :=
  hcLocalHadamardWord (Fin.castAdd w v) (L.map (Fin.castAdd w)) (prep_work w L.length)

/-- Every target occurrence executes its complete word in chronological order. -/
def hcNativeCoherentWord {n : ℕ} (w : ℕ) (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) : List FiniteGateCode :=
  vs.flatMap (fun v => hcNativeCoherentLocalWord w v (Ls v))

/-- Actual legal-coordinate injection, with the entire common work bank zero. -/
def hcNativeCoherentFrame {n N : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin N ≃ HCConfig G) (w : ℕ) : Matrix (Reg (n+w)) (Fin N) ℂ :=
  (1 : Matrix (Reg (n+w)) (Reg (n+w)) ℂ).submatrix id
    (fun i => hcNativeCoherentInput w (e i).val)

private theorem prep_frame_apply {n N : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin N ≃ HCConfig G) (w : ℕ) (x : Reg (n+w)) (i : Fin N) :
    hcNativeCoherentFrame G e w x i = if x=hcNativeCoherentInput w (e i).val then 1 else 0 := by
  simp [hcNativeCoherentFrame, Matrix.one_apply]

theorem hcNativeCoherentFrame_isometry {n N : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin N ≃ HCConfig G) (w : ℕ) : (hcNativeCoherentFrame G e w).Isometry := by
  apply Matrix.submatrix_one_id_right_isometry
  intro i j h
  apply e.injective
  apply Subtype.ext
  exact prep_input_injective w h

private theorem prep_layout {n : ℕ} (w : ℕ) (v : Fin n) (L : List (Fin n))
    (hnd : L.Nodup) (hv : v ∉ L) (hw : L.length-2 ≤ w) :
    (L.map (Fin.castAdd w) ++ [Fin.castAdd w v] ++ prep_work w L.length).Nodup ∧
      (L.map (Fin.castAdd w)).length-2 ≤ (prep_work (n:=n) w L.length).length := by
  have hc : (L.map (Fin.castAdd w)).Nodup := hnd.map (Fin.castAdd_injective n w)
  have ht : Fin.castAdd w v ∉ L.map (Fin.castAdd w) := by simpa using hv
  have hb : (prep_work (n:=n) w L.length).Nodup := by
    exact ((List.nodup_finRange w).map (Fin.natAdd_injective w n)).take
  have hd : ∀ a ∈ L.map (Fin.castAdd w) ++ [Fin.castAdd w v],
      ∀ b ∈ prep_work (n:=n) w L.length, a ≠ b := by
    intro a ha b hb he
    have ha' : a.val<n := by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        exact u.isLt
      · have : a = Fin.castAdd w v := by simpa using ha
        rw [this]; exact v.isLt
    have hb' : n ≤ b.val := by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hb)
      simp
    have := congrArg Fin.val he
    omega
  constructor
  · apply List.nodup_append.mpr
    refine ⟨?_, hb, hd⟩
    apply List.nodup_append.mpr
    refine ⟨hc, by simp, ?_⟩
    intro a ha b hb hab
    have hb' : b=Fin.castAdd w v := by simpa using hb
    exact ht ((hab.trans hb') ▸ ha)
  · simp [prep_work, List.length_take, hw]

private theorem prep_local_basis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup) (hw : L.length-2 ≤ w) (x : Reg n) :
    finiteCodeWordMatrix (n+w) (hcNativeCoherentLocalWord w v L) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (hcNativeCoherentInput w x) =
      if hcFree G v x then
        Hadamard false (x v) • Qatlib.Foundations.PureStateMath.Ket (hcNativeCoherentInput w (Function.update x v false)) +
        Hadamard true (x v) • Qatlib.Foundations.PureStateMath.Ket (hcNativeCoherentInput w (Function.update x v true))
      else Qatlib.Foundations.PureStateMath.Ket (hcNativeCoherentInput w x) := by
  have hv : v ∉ L := fun h => G.loopless.irrefl v ((hmem v).mp h)
  obtain ⟨hlayout, hlen⟩ := prep_layout w v L hnd hv hw
  have hb := hcLocalHadamardWord_basis (Fin.castAdd w v) (L.map (Fin.castAdd w))
    (prep_work w L.length) hlayout hlen (hcNativeCoherentInput w x) (by
      intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hz)
      exact prep_input_work w x u)
  rw [finite_phase_word_run] at hb
  simp only [List.all_map, Function.comp_def, prep_input_data] at hb
  rw [← hcNeighborScan_result, hcNeighborScan_eq_free G v L hmem] at hb
  by_cases hf : hcFree G v x
  · simp only [hcFreeBit, hf, decide_true, if_true] at hb ⊢
    rw [applyGate_wireGate_ket, prep_input_data, prep_input_update, prep_input_update] at hb
    exact hb
  · simpa only [hcFreeBit, hf, decide_false, Bool.false_eq_true, if_false,
      hcNativeCoherentLocalWord, ApplyGate] using hb

private def prep_label {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (v : Fin n) (j : Fin N) (b : Bool) : Fin N :=
  e.symm (hcUpdate G v b (e j))

/-- The complete legal-space matrix of one local H, with the same phases.
It is a mathematical description; execution uses the native tag list. -/
noncomputable def hcNativeCoherentLocalMatrix {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (v : Fin n) : Operator N :=
  fun i j => if hcFree G v (e j).val then
    Hadamard false ((e j).val v) * Qatlib.Foundations.PureStateMath.Ket (prep_label G e v j false) i +
      Hadamard true ((e j).val v) * Qatlib.Foundations.PureStateMath.Ket (prep_label G e v j true) i
    else Qatlib.Foundations.PureStateMath.Ket j i

/-- The legal-space product follows the actual chronological target list. -/
noncomputable def hcNativeCoherentMatrix {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) : List (Fin n) → Operator N
  | [] => 1
  | v::vs => hcNativeCoherentMatrix G e vs * hcNativeCoherentLocalMatrix G e v

private theorem prep_frame_ket {n N : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin N ≃ HCConfig G) (w : ℕ) (j : Fin N) :
    hcNativeCoherentFrame G e w *ᵥ Qatlib.Foundations.PureStateMath.Ket j = Qatlib.Foundations.PureStateMath.Ket (hcNativeCoherentInput w (e j).val) := by
  ext x
  simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, prep_frame_apply]

private theorem prep_matrix_column {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (v : Fin n) (j : Fin N) :
    hcNativeCoherentLocalMatrix G e v *ᵥ Qatlib.Foundations.PureStateMath.Ket j =
      if hcFree G v (e j).val then
        Hadamard false ((e j).val v) • Qatlib.Foundations.PureStateMath.Ket (prep_label G e v j false) +
        Hadamard true ((e j).val v) • Qatlib.Foundations.PureStateMath.Ket (prep_label G e v j true)
      else Qatlib.Foundations.PureStateMath.Ket j := by
  ext i
  by_cases hf : hcFree G v (e j).val <;>
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, hcNativeCoherentLocalMatrix, hf]

/-- Full output amplitudes, including every nonlegal/dirty-work physical row.
This equality proves absence of leakage; no output projection is performed. -/
theorem hcNativeCoherentLocal_intertwine {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ) (v : Fin n)
    (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup)
    (hw : L.length-2 ≤ w) :
    finiteCodeWordMatrix (n+w) (hcNativeCoherentLocalWord w v L) * hcNativeCoherentFrame G e w =
      hcNativeCoherentFrame G e w * hcNativeCoherentLocalMatrix G e v := by
  apply Matrix.ext
  intro x j
  have h := prep_local_basis G w v L hmem hnd hw (e j).val
  have hcol : (finiteCodeWordMatrix (n+w) (hcNativeCoherentLocalWord w v L) *
      hcNativeCoherentFrame G e w) *ᵥ Qatlib.Foundations.PureStateMath.Ket j =
      (hcNativeCoherentFrame G e w * hcNativeCoherentLocalMatrix G e v) *ᵥ Qatlib.Foundations.PureStateMath.Ket j := by
    rw [← Matrix.mulVec_mulVec, prep_frame_ket, ← Matrix.mulVec_mulVec, prep_matrix_column]
    by_cases hf : hcFree G v (e j).val
    · rw [if_pos hf, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        prep_frame_ket, prep_frame_ket]
      simpa only [hf, if_true, prep_label, Equiv.apply_symm_apply, hcUpdate_val,
        hcRawUpdate, hcFreeBit, decide_true, Bool.and_true] using h
    · simpa only [hf, if_false, prep_frame_ket] using h
  have he := congrFun hcol x
  simpa [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using he

theorem hcNativeCoherentLocalWord_legal {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : ℕ) (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup) (hw : L.length-2 ≤ w) :
    finiteWordLegal (n+w) (hcNativeCoherentLocalWord w v L) = true := by
  have hv : v ∉ L := fun h => G.loopless.irrefl v ((hmem v).mp h)
  obtain ⟨hlayout, hlen⟩ := prep_layout w v L hnd hv hw
  exact hcLocalHadamardWord_legal _ _ _ hlayout hlen

private theorem prep_unitary_of_intertwine {W N : ℕ}
    (F : Matrix (Reg W) (Fin N) ℂ) (hF : F.Isometry)
    (A : Matrix (Reg W) (Reg W) ℂ) (hA : A ∈ Matrix.unitaryGroup (Reg W) ℂ)
    (U : Operator N) (hi : A * F = F * U) : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hAA : Aᴴ * A = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  have hFF : Fᴴ * F = 1 := hF
  have hg : (A * F)ᴴ * (A * F) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Fᴴ * (Aᴴ * A) * F := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAA, Matrix.mul_one, hFF]
  rw [hi, Matrix.conjTranspose_mul] at hg
  have hu : Uᴴ * U = 1 := by
    calc
      _ = Uᴴ * (Fᴴ * F) * U := by rw [hFF, Matrix.mul_one]
      _ = _ := by simpa only [Matrix.mul_assoc] using hg
  exact Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hu)

theorem hcNativeCoherentLocalMatrix_unitary {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ) (v : Fin n)
    (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup)
    (hw : L.length-2 ≤ w) :
    hcNativeCoherentLocalMatrix G e v ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  prep_unitary_of_intertwine _ (hcNativeCoherentFrame_isometry G e w) _
    (finite_code_word_determinant_invariant _ _
      (hcNativeCoherentLocalWord_legal G w v L hmem hnd hw)).1 _
    (hcNativeCoherentLocal_intertwine G e w v L hmem hnd hw)

private theorem prep_label_outside {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (v a : Fin n) (ha : a ≠ v) (j : Fin N) (b : Bool) :
    (e (prep_label G e v j b)).val a = (e j).val a := by
  simp [prep_label, hcUpdate_val, hcRawUpdate, Function.update_of_ne ha]

private theorem prep_local_support {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (v : Fin n) (i j : Fin N)
    (hij : hcNativeCoherentLocalMatrix G e v i j ≠ 0) (a : Fin n) (ha : a ≠ v) :
    (e i).val a = (e j).val a := by
  by_contra hbits
  have h0 : i ≠ prep_label G e v j false := by
    intro he; subst i; exact hbits (prep_label_outside G e v a ha j false)
  have h1 : i ≠ prep_label G e v j true := by
    intro he; subst i; exact hbits (prep_label_outside G e v a ha j true)
  have hn : i ≠ j := by intro he; subst i; exact hbits rfl
  exact hij (by simp [hcNativeCoherentLocalMatrix, Qatlib.Foundations.PureStateMath.Ket, h0, h1, hn])

/-- Exact full rectangular diagram for the entire emitted preparation word. -/
theorem hcNativeCoherentWord_intertwine {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs) * hcNativeCoherentFrame G e w =
      hcNativeCoherentFrame G e w * hcNativeCoherentMatrix G e vs := by
  induction vs with
  | nil => simp [hcNativeCoherentWord, hcNativeCoherentMatrix, finiteCodeWordMatrix]
  | cons v vs ih =>
    have hv := hcNativeCoherentLocal_intertwine G e w v (Ls v) (hmem v) (hnd v)
      (hw v (by simp))
    have ht := ih (fun u hu => hw u (by simp [hu]))
    simp only [hcNativeCoherentWord, List.flatMap_cons, hcWordMatrix_append,
      hcNativeCoherentMatrix] at *
    rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, ht, Matrix.mul_assoc]

theorem hcNativeCoherentMatrix_unitary {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    hcNativeCoherentMatrix G e vs ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  induction vs with
  | nil => simp [hcNativeCoherentMatrix]
  | cons v vs ih =>
    exact mul_mem (ih (fun u hu => hw u (by simp [hu])))
      (hcNativeCoherentLocalMatrix_unitary G e w v (Ls v) (hmem v) (hnd v) (hw v (by simp)))

/-- Every nonzero matrix entry preserves all bits outside the distinct targets. -/
theorem hcNativeCoherentMatrix_support {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (vs : List (Fin n)) :
    ∀ i j, hcNativeCoherentMatrix G e vs i j ≠ 0 →
      ∀ a ∉ vs.toFinset, (e i).val a = (e j).val a := by
  induction vs with
  | nil =>
    intro i j hij a _
    have he : i=j := by
      by_contra hn
      exact hij (by simp [hcNativeCoherentMatrix, hn])
    subst j; rfl
  | cons v vs ih =>
    intro i j hij a ha
    have hav : a ≠ v := by intro he; subst a; simp at ha
    have hat : a ∉ vs.toFinset := by simpa using (List.mem_toFinset.not.mpr (by
      intro hm; exact ha (by simp [hm])))
    by_contra hbits
    apply hij
    change (∑ k, hcNativeCoherentMatrix G e vs i k * hcNativeCoherentLocalMatrix G e v k j) = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : hcNativeCoherentMatrix G e vs i k = 0
    · simp [hk]
    · have he := ih i k hk a hat
      have hkj : hcNativeCoherentLocalMatrix G e v k j = 0 := by
        by_contra hn
        exact hbits (he.trans (prep_local_support G e v k j hn a hav))
      simp [hkj]

theorem hcNativeCoherentWord_legal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    finiteWordLegal (n+w) (hcNativeCoherentWord w Ls vs) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ht := ih (fun u hu => hw u (by simp [hu]))
    unfold hcNativeCoherentWord at ht
    simp only [hcNativeCoherentWord, List.flatMap_cons, hcFiniteWordLegal_append]
    rw [hcNativeCoherentLocalWord_legal G w v (Ls v) (hmem v) (hnd v) (hw v (by simp)), ht]
    rfl

private theorem prep_local_length {n : ℕ} (w : ℕ) (v : Fin n) (L : List (Fin n))
    (hw : L.length-2 ≤ w) :
    (hcNativeCoherentLocalWord w v L).length =
      if L.length=0 then 1 else if L.length=1 then 19 else 32*L.length-29 := by
  have hl : (L.map (Fin.castAdd w)).length-2 ≤ (prep_work (n:=n) w L.length).length := by
    simp [prep_work, hw]
  simpa only [hcNativeCoherentLocalWord, List.length_map] using
    hcLocalHadamardWord_length (Fin.castAdd w v) (L.map (Fin.castAdd w)) (prep_work w L.length) hl

/-- Exact bill for the same actual word, including every repeated occurrence. -/
theorem hcNativeCoherentWord_counts {n : ℕ} (w : ℕ) (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    QueryCount (finiteCodeCircuit (n+w) (hcNativeCoherentWord w Ls vs)) = 0 ∧
      GateCount (finiteCodeCircuit (n+w) (hcNativeCoherentWord w Ls vs)) =
        (vs.map (fun v => if (Ls v).length=0 then 1 else if (Ls v).length=1 then 19
          else 32*(Ls v).length-29)).sum := by
  rw [(finiteCodeCircuit_counts _ _).1, (finiteCodeCircuit_counts _ _).2]
  refine ⟨rfl, ?_⟩
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ht := ih (fun u hu => hw u (by simp [hu]))
    unfold hcNativeCoherentWord at ht
    simp only [hcNativeCoherentWord, List.flatMap_cons, List.length_append,
      List.map_cons, List.sum_cons]
    rw [prep_local_length w v (Ls v) (hw v (by simp)), ht]

/-- The physical execution agrees on every complex legal input operator,
including all coherences, with the same legal-space product. -/
theorem hcNativeCoherentWord_conjugation {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (X : Operator N) :
    let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
    let F := hcNativeCoherentFrame G e w
    let U := hcNativeCoherentMatrix G e vs
    W * (F * X * Fᴴ) * Wᴴ = F * (U * X * Uᴴ) * Fᴴ := by
  dsimp only
  have hi := hcNativeCoherentWord_intertwine G e w Ls hmem hnd vs hw
  calc
    _ = (finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs) * hcNativeCoherentFrame G e w) *
        X * (finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs) * hcNativeCoherentFrame G e w)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hi]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem prep_frame_split {n N : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin N ≃ HCConfig G) (w : ℕ) (x : Reg n) (z : Reg w) (j : Fin N) :
    hcNativeCoherentFrame G e w ((regAppendEquiv n w).symm (x,z)) j =
      if x=(e j).val ∧ z=ZeroStr w then 1 else 0 := by
  rw [prep_frame_apply]
  simp only [hcNativeCoherentInput, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private theorem prep_frame_conj_entry {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ) (X : Operator N)
    (x y : Reg n) (a b : Reg w) :
    (hcNativeCoherentFrame G e w * X * (hcNativeCoherentFrame G e w)ᴴ)
      ((regAppendEquiv n w).symm (x,a)) ((regAppendEquiv n w).symm (y,b)) =
      if a=ZeroStr w ∧ b=ZeroStr w then hcEmbed G e X x y else 0 := by
  by_cases ha : a=ZeroStr w <;> by_cases hb : b=ZeroStr w <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, prep_frame_split,
      hcEmbed, hcCodeJ, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, mul_ite, ite_mul, eq_comm]

private theorem prep_frame_discard {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ) (X : Operator N) :
    Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w)
      (hcNativeCoherentFrame G e w * X * (hcNativeCoherentFrame G e w)ᴴ) = hcEmbed G e X := by
  ext x y
  change (∑ z : Reg w, (hcNativeCoherentFrame G e w * X * (hcNativeCoherentFrame G e w)ᴴ)
    ((regAppendEquiv n w).symm (x,z)) ((regAppendEquiv n w).symm (y,z))) = _
  simp_rw [prep_frame_conj_entry]
  simp

/-- Ordinary trace of the entire work bank after the actual physical word.
This is neither a zero-work projection nor a postselected branch. -/
theorem hcNativeCoherentWord_discard {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (X : Operator N) :
    let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
    let F := hcNativeCoherentFrame G e w
    let U := hcNativeCoherentMatrix G e vs
    Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w) (W * (F * X * Fᴴ) * Wᴴ) =
      hcEmbed G e (U * X * Uᴴ) := by
  dsimp only
  rw [hcNativeCoherentWord_conjugation G e w Ls hmem hnd vs hw X, prep_frame_discard]

/-- The fixed actual preparation derives its own support and unitary premises. -/
theorem hcNativeCoherent_operator_warm {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (lam : ℝ) (hlam : 0 < lam) :
    ((((max lam lam⁻¹) ^ vs.toFinset.card : ℝ) : ℂ) • stationaryDiagonal (hcGibbsCode G e lam) -
      hcNativeCoherentMatrix G e vs * stationaryDiagonal (hcGibbsCode G e lam) *
        (hcNativeCoherentMatrix G e vs)ᴴ).PosSemidef :=
  hcCoherentSupport_operator_warm G e lam hlam vs.toFinset _
    (hcNativeCoherentMatrix_unitary G e w Ls hmem hnd vs hw) (hcNativeCoherentMatrix_support G e vs)

/-- The same actually compiled preparation and the original hard-core coupling,
with its computable rational support parameter and actual survival envelope. -/
theorem hcNativeCoherent_trace_bound {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < n) (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (htail : ∀ i j, survival (hcCoupling G e (hcFugacityProbability ((u : ℝ)/v))) m i j ≤ s) :
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e ((u : ℝ)/v))
        (hcCoupling G e (hcFugacityProbability ((u : ℝ)/v))) m
        (hcNativeCoherentMatrix G e vs * stationaryDiagonal (hcGibbsCode G e ((u : ℝ)/v)) *
          (hcNativeCoherentMatrix G e vs)ᴴ) - qsampleMatrix (hcGibbsCode G e ((u : ℝ)/v))) / 2 ≤
      Real.sqrt ((hcCoherentWarmFactor u v vs.toFinset.card : ℝ)*s) :=
  hcCoherentRationalSupport_trace_bound G e u v hu hv hn vs.toFinset _
    (hcNativeCoherentMatrix_unitary G e w Ls hmem hnd vs hw)
    (hcNativeCoherentMatrix_support G e vs) m s hs htail

private def prep_bankFrame {n : ℕ} (w : ℕ) : Matrix (Reg (n+w)) (Reg n) ℂ :=
  (1 : Matrix (Reg (n+w)) (Reg (n+w)) ℂ).submatrix id (hcNativeCoherentInput w)

private theorem prep_bank_frame {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (w : ℕ) :
    prep_bankFrame (n:=n) w * hcCodeJ G e = hcNativeCoherentFrame G e w := by
  ext x i
  change (∑ z : Reg n, (if x=hcNativeCoherentInput w z then (1:ℂ) else 0) *
    (if z=(e i).val then 1 else 0)) = if x=hcNativeCoherentInput w (e i).val then 1 else 0
  simp [mul_ite]

private theorem prep_bank_embed {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (w : ℕ) (X : Operator N) :
    prep_bankFrame (n:=n) w * hcEmbed G e X * (prep_bankFrame (n:=n) w)ᴴ =
      hcNativeCoherentFrame G e w * X * (hcNativeCoherentFrame G e w)ᴴ := by
  calc
    _ = (prep_bankFrame (n:=n) w * hcCodeJ G e) * X * (prep_bankFrame (n:=n) w * hcCodeJ G e)ᴴ := by
      simp only [hcEmbed, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [prep_bank_frame]

/-- Execute the actual list/fair-bit preheat and X loading, ordinarily forget
its classical record, append fresh zero work, run the fixed native preparation,
and ordinarily discard the whole restored work bank. No execution input is e. -/
noncomputable def hcNativeCoherentLoadedDensity {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : ℕ) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u) (hn : 0 < n)
    (a d h r : ℕ) (vs : List (Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
  let L := Matrix.traceLeft (hcListLoadingRecord G Ls hmem hn a d h r)
  Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w)
    (W * (prep_bankFrame (n:=n) w * L * (prep_bankFrame (n:=n) w)ᴴ) * Wᴴ)

/-- Full physical output of that same preparation, with both ordinary discards.
The finite law is its actual preheat, not a stationary-distribution oracle. -/
theorem hcNativeCoherentLoadedDensity_eq {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (hn : 0 < n) (a d h r : ℕ) :
    hcNativeCoherentLoadedDensity G w Ls hmem hn a d h r vs =
      hcEmbed G e (hcNativeCoherentMatrix G e vs *
        Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcFiniteMarginal G e hn a d h)
          (classicalPointMass (e.symm (hcEmpty G))) r) * (hcNativeCoherentMatrix G e vs)ᴴ) := by
  unfold hcNativeCoherentLoadedDensity
  rw [hcListLoadingRecord_discard, hcListLoadedDensity_eq G e]
  change Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w)
    (finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs) *
      (prep_bankFrame (n:=n) w * hcEmbed G e _ * (prep_bankFrame (n:=n) w)ᴴ) *
        (finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs))ᴴ) = _
  rw [prep_bank_embed]
  exact hcNativeCoherentWord_discard G e w Ls hmem hnd vs hw _

/-- The actual common-bank size: maximum required scratch over occurrences. -/
def hcNativeCoherentWorkSize {n : ℕ} (Ls : Fin n → List (Fin n)) (vs : List (Fin n)) : ℕ :=
  vs.foldr (fun v b => max ((Ls v).length-2) b) 0

theorem hcNativeCoherentWorkSize_sufficient {n : ℕ} (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) : ∀ v ∈ vs, (Ls v).length-2 ≤ hcNativeCoherentWorkSize Ls vs := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    intro v hv
    rcases List.mem_cons.mp hv with he | ht
    · subst v; exact le_max_left _ _
    · exact (ih v ht).trans (le_max_right _ _)

/-- The canonical execution chooses its own smallest common bank, as the
original fixed preparation driver does. No width certificate is execution input. -/
noncomputable def hcNativeCoherentPreparedDensity {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u) (hn : 0 < n)
    (a d h r : ℕ) (vs : List (Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  hcNativeCoherentLoadedDensity G (hcNativeCoherentWorkSize Ls vs) Ls hmem hn a d h r vs

theorem hcNativeCoherentPreparedDensity_eq {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ Ls v ↔ G.Adj v u)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n)) (hn : 0 < n) (a d h r : ℕ) :
    hcNativeCoherentPreparedDensity G Ls hmem hn a d h r vs =
      hcEmbed G e (hcNativeCoherentMatrix G e vs *
        Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcFiniteMarginal G e hn a d h)
          (classicalPointMass (e.symm (hcEmpty G))) r) * (hcNativeCoherentMatrix G e vs)ᴴ) :=
  hcNativeCoherentLoadedDensity_eq G e _ Ls hmem hnd vs
    (hcNativeCoherentWorkSize_sufficient Ls vs) hn a d h r

end QuantumAlgorithmResearch.CouplingWarmStart
