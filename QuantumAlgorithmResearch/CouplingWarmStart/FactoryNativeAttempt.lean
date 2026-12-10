import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeComparator
import QuantumAlgorithmResearch.CouplingWarmStart.FactoryPrecision
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import QuantumAlgorithmResearch.DenseHistory.FiniteChainArrayInput
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
open Qatlib.Concepts.PauliClifford.ExactRank
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual native Hadamard layers and the complete comparator factory word.
The source/spectator split is a full coordinate equivalence; no clean-output
projection or zero-input-only Hadamard identity is used. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

private theorem attemptWire_product {N : ℕ} (w : Fin N) (U : Matrix Bool Bool ℂ) :
    wireGate N w U =
      pauliProductDensity (fun k => if k=w then relabelGate boolEquivFin2 U else 1) := by
  ext x y
  simp [wireGate,tensorPauliWireGate,tensorPauliProduct,relabelGate,
    Matrix.reindex_apply,Matrix.submatrix_apply]

private theorem attemptHWord_product {N : ℕ} (ws : List (Fin N)) (hws : ws.Nodup) :
    finiteCodeWordMatrix N (ws.map (fun w => FiniteGateCode.h w.val)) =
      pauliProductDensity (fun k => if k∈ws then relabelGate boolEquivFin2 Hadamard else 1) := by
  induction ws with
  | nil => simp [finiteCodeWordMatrix,pauliProductDensity_one]
  | cons w ws ih =>
    obtain ⟨hw,hnd⟩ := List.nodup_cons.mp hws
    simp only [List.map_cons,finite_phase_word_cons,finiteCodeMatrix,dif_pos w.isLt,ih hnd]
    rw [attemptWire_product,pauliProductDensity_mul]
    congr 1
    funext k
    by_cases hk : k=w
    · subst k
      simp [hw]
    · simp [hk]

private def attemptScratchWire (h : ℕ) (i : Fin (h-1)) : Fin (factoryNativeWidth h) :=
  ⟨h+3+i.val,by have := i.isLt; unfold factoryNativeWidth; omega⟩

private def attemptAssemble (h : ℕ) (p : FactoryBasis h × (Bool × Reg (h-1))) :
    Reg (factoryNativeWidth h) :=
  fun w => if hw : w.val<h+3 then factorySourceBaseInput h p.1 p.2.1 ⟨w.val,hw⟩
    else p.2.2 ⟨w.val-(h+3),by have := w.isLt; unfold factoryNativeWidth at this; omega⟩

/-- Full physical coordinate split: original source, then good and every
scratch bit. It does not assume any auxiliary bit is clean. -/
def factoryNativeSourceSplit (h : ℕ) :
    Reg (factoryNativeWidth h) ≃ FactoryBasis h × (Bool × Reg (h-1)) where
  toFun y := (((y ⟨0,by unfold factoryNativeWidth; omega⟩,
    factoryComparatorReadReference h y),y (factoryNativeFlag h)),
    (y (factoryNativeGood h),fun i => y (attemptScratchWire h i)))
  invFun := attemptAssemble h
  left_inv y := by
    funext w
    dsimp [attemptAssemble,factorySourceBaseInput]
    split_ifs with hb h0 hr hf
    · congr 1
      exact Fin.ext h0.symm
    · change y (factoryComparatorRefWire h ⟨h-w.val,by omega⟩)=y w
      congr 1
      apply Fin.ext
      have hi := w.isLt
      dsimp [factoryComparatorRefWire,Fin.rev]
      omega
    · congr 1
      exact Fin.ext hf.symm
    · congr 1
      apply Fin.ext
      dsimp [factoryNativeGood]
      omega
    · congr 1
      apply Fin.ext
      dsimp [attemptScratchWire]
      omega
  right_inv p := by
    rcases p with ⟨⟨⟨b,x⟩,f⟩,g,s⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · simp [attemptAssemble,factorySourceBaseInput]
        · funext i
          have hi := i.rev.isLt
          change attemptAssemble h (((b,x),f),(g,s)) (factoryComparatorRefWire h i)=x i
          simp only [attemptAssemble,factoryComparatorRefWire,
            dif_pos (by change i.rev.val+1<h+3; omega)]
          rw [factorySourceBaseInput_ref,Fin.rev_rev]
      · simp [attemptAssemble,factoryNativeFlag,factorySourceBaseInput]
    · apply Prod.ext
      · simp [attemptAssemble,factoryNativeGood,factorySourceBaseInput,show ¬h+2<h+1 by omega]
      · funext i
        have hi := i.isLt
        simp [attemptAssemble,attemptScratchWire,show ¬h+3+i.val<h+3 by omega]

private theorem attempt_source_coordinates (h : ℕ) (z : FactoryBasis h) :
    factoryNativeSourceSplit h (factoryNativeSourceInput h z)=(z,(false,ZeroStr (h-1))) := by
  have he : factoryNativeSourceInput h z =
      (factoryNativeSourceSplit h).symm (z,(false,ZeroStr (h-1))) := by rfl
  rw [he,Equiv.apply_symm_apply]

/-- Actual ascending physical H layer. Include label for preparation only. -/
def factoryHadamardWord (h : ℕ) (includeLabel : Bool) : List FiniteGateCode :=
  (if includeLabel then [.h 0] else []) ++
    (factoryNativeRefs h).map (fun w => .h w.val)

private noncomputable def attemptSourceH (h : ℕ) (includeLabel : Bool) :
    Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  ((if includeLabel then Hadamard else (1 : Matrix Bool Bool ℂ)) ⊗ₖ HadamardN h) ⊗ₖ
    (1 : Matrix Bool Bool ℂ)

private theorem attempt_mem_refs (h : ℕ) (w : Fin (factoryNativeWidth h)) :
    w∈factoryNativeRefs h ↔ 1≤w.val ∧ w.val≤h := by
  constructor
  · intro hw
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hw
    have hi := i.isLt
    have hv := congrArg Fin.val he
    change i.val+1=w.val at hv
    omega
  · intro hw
    apply List.mem_ofFn.mpr
    refine ⟨⟨w.val-1,by omega⟩,?_⟩
    apply Fin.ext
    change w.val-1+1=w.val
    omega

private theorem attempt_refs_nodup (h : ℕ) : (factoryNativeRefs h).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  change i.val+1=j.val+1 at hv
  omega

private theorem attempt_hword_entry (h : ℕ) (b : Bool)
    (y x : Reg (factoryNativeWidth h)) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b) y x =
      ∏ w : Fin (factoryNativeWidth h),
        (if w.val≤h ∧ (b=true ∨ 0<w.val) then Hadamard else
          (1 : Matrix Bool Bool ℂ)) (y w) (x w) := by
  let p : Fin (factoryNativeWidth h) := ⟨0,by unfold factoryNativeWidth; omega⟩
  let ws := if b then p::factoryNativeRefs h else factoryNativeRefs h
  have hnd : ws.Nodup := by
    cases b with
    | false => exact attempt_refs_nodup h
    | true =>
      apply List.nodup_cons.mpr
      refine ⟨?_,attempt_refs_nodup h⟩
      rw [attempt_mem_refs]
      simp [p]
  have hw : factoryHadamardWord h b=ws.map (fun w => .h w.val) := by
    cases b <;> rfl
  rw [hw,attemptHWord_product ws hnd]
  change (∏ w, (if w∈ws then relabelGate boolEquivFin2 Hadamard else (1 : Operator 2))
    (boolEquivFin2 (y w)) (boolEquivFin2 (x w))) = _
  apply Finset.prod_congr rfl
  intro w _
  have hm : w∈ws ↔ w.val≤h ∧ (b=true ∨ 0<w.val) := by
    cases b with
    | false => simp [ws,attempt_mem_refs]; omega
    | true => simp [ws,attempt_mem_refs,p,Fin.ext_iff]; omega

  by_cases hh : w∈ws
  · rw [if_pos hh,if_pos (hm.mp hh)]
    simp [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply]
  · rw [if_neg hh,if_neg (fun hz => hh (hm.mpr hz))]
    simp [Matrix.one_apply]

private theorem attempt_read_label (h : ℕ) (p : FactoryBasis h × (Bool × Reg (h-1))) :
    (factoryNativeSourceSplit h).symm p ⟨0,by unfold factoryNativeWidth; omega⟩=p.1.1.1 := by
  exact congrArg (fun z => z.1.1.1) ((factoryNativeSourceSplit h).apply_symm_apply p)

private theorem attempt_read_ref (h : ℕ) (p : FactoryBasis h × (Bool × Reg (h-1))) (i : Fin h) :
    (factoryNativeSourceSplit h).symm p ⟨i.val+1,by have := i.isLt; unfold factoryNativeWidth; omega⟩ =
      p.1.1.2 i.rev := by
  have he := congrArg (fun z : FactoryBasis h × (Bool × Reg (h-1)) => z.1.1.2 i.rev)
    ((factoryNativeSourceSplit h).apply_symm_apply p)
  change (factoryNativeSourceSplit h).symm p (factoryComparatorRefWire h i.rev)=p.1.1.2 i.rev at he
  simpa only [factoryComparatorRefWire,Fin.rev_rev] using he

private theorem attempt_read_flag (h : ℕ) (p : FactoryBasis h × (Bool × Reg (h-1))) :
    (factoryNativeSourceSplit h).symm p (factoryNativeFlag h)=p.1.2 := by
  exact congrArg (fun z => z.1.2) ((factoryNativeSourceSplit h).apply_symm_apply p)

private theorem attempt_read_good (h : ℕ) (p : FactoryBasis h × (Bool × Reg (h-1))) :
    (factoryNativeSourceSplit h).symm p (factoryNativeGood h)=p.2.1 := by
  exact congrArg (fun z => z.2.1) ((factoryNativeSourceSplit h).apply_symm_apply p)

private theorem attempt_read_scratch (h : ℕ) (p : FactoryBasis h × (Bool × Reg (h-1)))
    (i : Fin (h-1)) : (factoryNativeSourceSplit h).symm p (attemptScratchWire h i)=p.2.2 i := by
  exact congrArg (fun z : FactoryBasis h × (Bool × Reg (h-1)) => z.2.2 i)
    ((factoryNativeSourceSplit h).apply_symm_apply p)

private theorem attempt_product_layout (h : ℕ) (E : Fin (factoryNativeWidth h) → ℂ) :
    (∏ w, E w) =
      E ⟨0,by unfold factoryNativeWidth; omega⟩ *
        ((∏ i : Fin h, E ⟨i.val+1,by have := i.isLt; unfold factoryNativeWidth; omega⟩) *
          (E (factoryNativeFlag h) * E (factoryNativeGood h))) *
        ∏ i : Fin (h-1), E (attemptScratchWire h i) := by
  change (∏ w : Fin ((h+3)+(h-1)), E w)=_
  rw [Fin.prod_univ_add]
  rw [Fin.prod_univ_succ (fun i : Fin (h+3) => E (i.castAdd (h-1)))]
  rw [Fin.prod_univ_add (fun i : Fin (h+2) => E (i.succ.castAdd (h-1))),Fin.prod_univ_two]
  rfl

private theorem attempt_hword_split_entry (h : ℕ) (b : Bool)
    (p q : FactoryBasis h × (Bool × Reg (h-1))) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b)
      ((factoryNativeSourceSplit h).symm p) ((factoryNativeSourceSplit h).symm q) =
      attemptSourceH h b p.1 q.1 * (1 : Matrix (Bool × Reg (h-1)) (Bool × Reg (h-1)) ℂ) p.2 q.2 := by
  let E (w : Fin (factoryNativeWidth h)) :=
    (if w.val≤h ∧ (b=true ∨ 0<w.val) then Hadamard else (1 : Matrix Bool Bool ℂ))
      ((factoryNativeSourceSplit h).symm p w) ((factoryNativeSourceSplit h).symm q w)
  rw [attempt_hword_entry]
  change (∏ w,E w)=_
  rw [attempt_product_layout]
  have hlabel : E ⟨0,by unfold factoryNativeWidth; omega⟩ =
      (if b then Hadamard else (1 : Matrix Bool Bool ℂ)) p.1.1.1 q.1.1.1 := by
    dsimp only [E]
    rw [attempt_read_label,attempt_read_label]
    cases b <;> simp
  have href (i : Fin h) : E ⟨i.val+1,by have := i.isLt; unfold factoryNativeWidth; omega⟩ =
      Hadamard (p.1.1.2 i.rev) (q.1.1.2 i.rev) := by
    have hi := i.isLt
    dsimp only [E]
    rw [if_pos (show (i.val + 1 ≤ h) ∧ ((b = true) ∨ (0 < i.val + 1)) from
      ⟨by omega,Or.inr (by omega)⟩),attempt_read_ref,attempt_read_ref]
  have hflag : E (factoryNativeFlag h)=(1 : Matrix Bool Bool ℂ) p.1.2 q.1.2 := by
    dsimp only [E]
    rw [if_neg (by simp [factoryNativeFlag]),attempt_read_flag,attempt_read_flag]
  have hgood : E (factoryNativeGood h)=(1 : Matrix Bool Bool ℂ) p.2.1 q.2.1 := by
    dsimp only [E]
    rw [if_neg (by simp [factoryNativeGood]),attempt_read_good,attempt_read_good]
  have hscratch (i : Fin (h-1)) : E (attemptScratchWire h i)=
      (1 : Matrix Bool Bool ℂ) (p.2.2 i) (q.2.2 i) := by
    dsimp only [E]
    rw [if_neg (by simp [attemptScratchWire]; omega),attempt_read_scratch,attempt_read_scratch]
  rw [hlabel,hflag,hgood]
  simp_rw [href,hscratch]
  have hrev : (∏ i : Fin h, Hadamard (p.1.1.2 i.rev) (q.1.1.2 i.rev)) =
      HadamardN h p.1.1.2 q.1.1.2 :=
    Equiv.prod_comp Fin.revPerm (fun i => Hadamard (p.1.1.2 i) (q.1.1.2 i))
  have hs : (∏ i : Fin (h-1), (1 : Matrix Bool Bool ℂ) (p.2.2 i) (q.2.2 i)) =
      (1 : Matrix (Reg (h-1)) (Reg (h-1)) ℂ) p.2.2 q.2.2 := by
    have he := congrArg (fun M : Matrix (Reg (h-1)) (Reg (h-1)) ℂ => M p.2.2 q.2.2)
      (pauliProductDensity_one (h-1))
    simpa [pauliProductDensity,Matrix.one_apply] using he
  rw [hrev,hs]
  simp only [attemptSourceH,Matrix.kroneckerMap_apply,Matrix.one_apply]
  rcases p with ⟨⟨⟨bp,xp⟩,fp⟩,gp,sp⟩
  rcases q with ⟨⟨⟨bq,xq⟩,fq⟩,gq,sq⟩
  by_cases hg : gp=gq <;> by_cases hss : sp=sq <;>
    simp [hg,hss,Prod.ext_iff]

private theorem attempt_frame_split_entry (h : ℕ)
    (p : FactoryBasis h × (Bool × Reg (h-1))) (z : FactoryBasis h) :
    factoryNativeSourceFrame h ((factoryNativeSourceSplit h).symm p) z =
      if p=(z,(false,ZeroStr (h-1))) then 1 else 0 := by
  unfold factoryNativeSourceFrame
  congr 1
  rw [← (factoryNativeSourceSplit h).apply_eq_iff_eq,Equiv.apply_symm_apply,
    attempt_source_coordinates]

/-- Both actual ascending H layers on the full initialized source frame.
This includes every physical output row and arbitrary source coherence. -/
theorem factoryHadamardWord_source_intertwine (h : ℕ) (b : Bool) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b) *
      factoryNativeSourceFrame h =
    factoryNativeSourceFrame h * (if b then factoryPrepareGate h else factoryUnprepareGate h) := by
  have he : (if b then factoryPrepareGate h else factoryUnprepareGate h)=attemptSourceH h b := by
    cases b <;> rfl
  rw [he]
  ext y z
  obtain ⟨p,rfl⟩ := (factoryNativeSourceSplit h).symm.surjective y
  have hl : (finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b) *
      factoryNativeSourceFrame h) ((factoryNativeSourceSplit h).symm p) z =
      finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b)
        ((factoryNativeSourceSplit h).symm p) (factoryNativeSourceInput h z) := by
    simp [Matrix.mul_apply,factoryNativeSourceFrame]
  rw [hl]
  change finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b)
    ((factoryNativeSourceSplit h).symm p)
    ((factoryNativeSourceSplit h).symm (z,(false,ZeroStr (h-1)))) = _
  rw [attempt_hword_split_entry]
  simp only [Matrix.mul_apply,attempt_frame_split_entry]
  have hj (x : FactoryBasis h) : p=(x,(false,ZeroStr (h-1))) ↔
      p.1=x ∧ p.2=(false,ZeroStr (h-1)) := Prod.ext_iff
  simp only [hj]
  by_cases ha : p.2=(false,ZeroStr (h-1)) <;> simp [Matrix.one_apply,ha]

/-- Full actual prepare, shared-prefix comparison, and reference unprepare. -/
def factoryNativePrefixWord (h : ℕ) (A : Bool → ℕ) : List FiniteGateCode :=
  factoryHadamardWord h true ++ factoryComparatorWord h A ++ factoryHadamardWord h false

/-- The same full gate word as Python factory_word, before the good measurement. -/
def factoryNativeAttemptWord (h : ℕ) (A : Bool → ℕ) : List FiniteGateCode :=
  factoryNativePrefixWord h A ++ factoryGoodFlagWord h

theorem factoryNativePrefixWord_intertwine (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativePrefixWord h A) *
      factoryNativeSourceFrame h = factoryNativeSourceFrame h * factoryAttemptGate h A := by
  have hp := factoryHadamardWord_source_intertwine h true
  have hr := factoryHadamardWord_source_intertwine h false
  change finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h true) *
    factoryNativeSourceFrame h= factoryNativeSourceFrame h * factoryPrepareGate h at hp
  change finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h false) *
    factoryNativeSourceFrame h= factoryNativeSourceFrame h * factoryUnprepareGate h at hr
  rw [factoryNativePrefixWord,hcWordMatrix_append,hcWordMatrix_append]
  calc
    _ = finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h false) *
        (finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) *
          (finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h true) *
            factoryNativeSourceFrame h)) := by simp only [Matrix.mul_assoc]
    _ = finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h false) *
        (finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) *
          (factoryNativeSourceFrame h * factoryPrepareGate h)) := by rw [hp]
    _ = finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h false) *
        ((finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) *
          factoryNativeSourceFrame h) * factoryPrepareGate h) := by rw [Matrix.mul_assoc]
    _ = finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h false) *
        ((factoryNativeSourceFrame h * permMatrix (factoryComparator h A)) * factoryPrepareGate h) := by
      rw [factoryComparatorWord_source_intertwine h A hA]
    _ = (finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h false) *
          factoryNativeSourceFrame h) * permMatrix (factoryComparator h A) * factoryPrepareGate h := by
      simp only [Matrix.mul_assoc]
    _ = factoryNativeSourceFrame h * factoryAttemptGate h A := by
      rw [hr]
      simp only [factoryAttemptGate,Matrix.mul_assoc]

/-- Every complex source input passed through the literal full native word. -/
noncomputable def factoryNativeAttemptRun (h : ℕ) (A : Bool → ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ :=
  let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativeAttemptWord h A)
  U * (factoryNativeSourceFrame h * X * (factoryNativeSourceFrame h)ᴴ) * Uᴴ

theorem factoryNativeAttemptRun_eq (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeAttemptRun h A X =
      factoryNativeGoodRun h (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) := by
  have hp := factoryNativePrefixWord_intertwine h A hA
  have he := congrArg (fun F => F * X * Fᴴ) hp
  have hconj : finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativePrefixWord h A) *
      (factoryNativeSourceFrame h * X * (factoryNativeSourceFrame h)ᴴ) *
      (finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativePrefixWord h A))ᴴ =
        factoryNativeSourceFrame h * (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) *
          (factoryNativeSourceFrame h)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using he
  have ho := congrArg (fun Y =>
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h) * Y *
      (finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h))ᴴ) hconj
  simpa only [factoryNativeAttemptRun,factoryNativeGoodRun,factoryNativeAttemptWord,
    hcWordMatrix_append,Matrix.conjTranspose_mul,Matrix.mul_assoc] using ho

/-- One actual full native attempt followed by one good-bit measurement and
ordinary discard/reset before an arbitrary linear continuation. -/
noncomputable def factoryNativeAttemptContinue (h : ℕ) (A : Bool → ℕ)
    (R : MatrixMap (FactoryBasis h) Bool ℂ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) : Matrix Bool Bool ℂ :=
  factoryNativeMeasureKeepLabel h true (factoryNativeAttemptRun h A X) +
    R (factoryNativeFailureFresh h (factoryNativeAttemptRun h A X))

theorem factoryNativeAttemptContinue_eq (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (R : MatrixMap (FactoryBasis h) Bool ℂ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeAttemptContinue h A R X =
      factoryNativeMeasuredContinue h R (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) := by
  simp only [factoryNativeAttemptContinue,factoryNativeMeasuredContinue,factoryNativeAttemptRun_eq h A hA]

/-- Complete native word and actual measured branch, on arbitrary complex X. -/
theorem factoryNativeAttempt_success (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeMeasureKeepLabel h true (factoryNativeAttemptRun h A X) =
      factorySuccessSelection h *
        (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) * (factorySuccessSelection h)ᴴ := by
  rw [factoryNativeAttemptRun_eq h A hA,factoryNativeGood_success_branch]

theorem factoryNativeAttempt_failure_trace (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix.trace (factoryNativeGoodProjector h false * factoryNativeAttemptRun h A X *
      (factoryNativeGoodProjector h false)ᴴ) =
      Matrix.trace (factoryFailureProjector h *
        (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) * (factoryFailureProjector h)ᴴ) := by
  rw [factoryNativeAttemptRun_eq h A hA,factoryNativeGood_failure_branch_trace]

/-- The actual bounded measured recursion. Zero attempts use the fixed output
fallback; each successor executes the full native word, observes only g,
keeps the coherent label on success, otherwise discards and starts fresh. -/
noncomputable def factoryNativeRetry (h : ℕ) (A : Bool → ℕ) :
    ℕ → Matrix (FactoryBasis h) (FactoryBasis h) ℂ → Matrix Bool Bool ℂ
  | 0,X => Matrix.trace X • outerProduct (Qatlib.Foundations.PureStateMath.Ket false)
  | L+1,X => factoryNativeMeasureKeepLabel h true (factoryNativeAttemptRun h A X) +
      factoryNativeRetry h A L (factoryNativeFailureFresh h (factoryNativeAttemptRun h A X))

/-- Full exact correspondence, including every failure and the exhausted
fallback. It holds before any input density/trace-one/fresh-state premise. -/
theorem factoryNativeRetry_eq (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (L : ℕ) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeRetry h A L X=factoryRetryProgram h A L X := by
  induction L generalizing X with
  | zero => exact (factoryRetryProgram_zero_apply h A X).symm
  | succ L ih =>
    rw [factoryNativeRetry,ih]
    change factoryNativeAttemptContinue h A (factoryRetryProgram h A L) X=_
    rw [factoryNativeAttemptContinue_eq h A hA,factoryNativeMeasuredContinue_retry]

theorem factoryNativeRetry_output (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) :
    factoryNativeRetry h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))=factoryRetryDensity h A L := by
  rw [factoryNativeRetry_eq h A hA,factoryRetryProgram_output]

theorem factoryNativeRetry_trace (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (L : ℕ) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix.trace (factoryNativeRetry h A L X)=Matrix.trace X := by
  rw [factoryNativeRetry_eq h A hA]
  exact factoryRetryProgram_tp h A L X

theorem factoryHadamardWord_legal (h : ℕ) (b : Bool) :
    finiteWordLegal (factoryNativeWidth h) (factoryHadamardWord h b)=true := by
  have hs : finiteWordLegal (factoryNativeWidth h)
      ((factoryNativeRefs h).map (fun w => .h w.val))=true := by
    simp [finiteWordLegal,finiteCodeLegal]
  cases b with
  | false => simpa [factoryHadamardWord] using hs
  | true =>
    change finiteWordLegal (factoryNativeWidth h) ([.h 0] ++
      (factoryNativeRefs h).map (fun w => .h w.val))=true
    rw [hcFiniteWordLegal_append,hs]
    simp [finiteWordLegal,finiteCodeLegal,factoryNativeWidth]

theorem factoryHadamardWord_length (h : ℕ) (b : Bool) :
    (factoryHadamardWord h b).length=h+(if b then 1 else 0) := by
  cases b <;> simp [factoryHadamardWord,factoryNativeRefs]

theorem factoryNativeAttemptWord_legal (h : ℕ) (A : Bool → ℕ) :
    finiteWordLegal (factoryNativeWidth h) (factoryNativeAttemptWord h A)=true := by
  simp only [factoryNativeAttemptWord,factoryNativePrefixWord,hcFiniteWordLegal_append,
    factoryHadamardWord_legal,factoryComparatorWord_legal,factoryGoodFlagWord_legal,Bool.and_self]

/-- Per-attempt paid native word bill, on the same compiled word. Classical
host/feedback, initialization, measurement and discard fees remain separate. -/
theorem factoryNativeAttemptWord_counts (h : ℕ) (A : Bool → ℕ) (hh : 1≤h) :
    QueryCount (finiteCodeCircuit (factoryNativeWidth h) (factoryNativeAttemptWord h A))=0 ∧
      GateCount (finiteCodeCircuit (factoryNativeWidth h) (factoryNativeAttemptWord h A))≤140*h+10 := by
  rw [(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2]
  constructor
  · rfl
  · have hc := (factoryComparatorWord_counts h A).2
    rw [(finiteCodeCircuit_counts _ _).2] at hc
    simp only [factoryNativeAttemptWord,factoryNativePrefixWord,List.length_append,
      factoryHadamardWord_length,factoryGoodFlagWord_length h hh]
    simp only [if_true,Bool.false_eq_true,if_false]
    omega

/-- The ordinary Fin2 relabeling of the actual native bounded retry output. -/
noncomputable def factoryNativeEnvironment (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (factoryNativeRetry h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))).submatrix
    boolEquivFin2.symm boolEquivFin2.symm

theorem factoryNativeEnvironment_eq (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) :
    factoryNativeEnvironment h A L=factoryEnvironment h A L := by
  rw [factoryNativeEnvironment,factoryNativeRetry_output h A hA]
  rfl

theorem factoryNativeEnvironment_pos (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) :
    (factoryNativeEnvironment h A L).PosSemidef := by
  rw [factoryNativeEnvironment_eq h A hA]
  exact factoryEnvironment_pos h A L

theorem factoryNativeEnvironment_trace (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) :
    Matrix.trace (factoryNativeEnvironment h A L)=1 := by
  rw [factoryNativeEnvironment_eq h A hA]
  exact factoryEnvironment_trace h A L

/-- Actual literal integer thresholds, all 4h native retries and every
failure/fallback, targeting the same rational source amplitudes. -/
theorem factoryNativeRationalEnvironment_error (a d h : ℕ) (hd : 0<d)
    (ha : a≤d) (hh : 3≤h) :
    Matrix.traceNorm
      (factoryNativeEnvironment h (factoryRationalThresholds a d h) (4*h) -
        outerProduct (fun i => (factoryRationalAmplitude a d i : ℂ))) / 2 ≤
      2 / (2^h : ℝ) := by
  rw [factoryNativeEnvironment_eq h _ (factoryRationalThresholds_le a d h hd ha)]
  exact factoryRationalEnvironment_error a d h hd ha hh

end QuantumAlgorithmResearch.CouplingWarmStart
