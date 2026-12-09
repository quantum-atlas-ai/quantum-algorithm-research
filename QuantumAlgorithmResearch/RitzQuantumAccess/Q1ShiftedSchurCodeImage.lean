import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyContraction
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! bounded candidate: actual energy success-frame image only.
No predicate DAG, measurement, filter, LCU, or associated resource claim. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCodeImage
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
abbrev ns (n : ℕ) := (2^n).size
abbrev I (n : ℕ) := q1NodalGreenInputWidth (ns n)
abbrev S (n t : ℕ) := ShiftedSchurCellColumn.width n t
abbrev W {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) := ShiftedSchurMaterialFrame.width (S n t) p
def zeroPad {a b : ℕ} (_h : a≤b) (x : Reg a) : Reg b := fun j =>
  if hj : j.val<a then x ⟨j.val,hj⟩ else false
noncomputable def code {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) (a : ValidLabel n) : Reg (W n t p) :=
  ShiftedSchurMaterialFrame.pad (S n t) p (ShiftedSchurEnergyContraction.inputAddress n t a)
noncomputable def frame {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :=
  ShiftedSchurMaterialFrame.frame (S n t) p*ShiftedSchurMaterialSandwich.inputFrame n t
private theorem prefix_extension {a b : ℕ} (h : a≤b) (e : Fin a ↪ Fin b)
    (he : ∀ i, (e i).val=i.val) (x : Reg a) :
    wireContextExtend e (fun _ => false) x=zeroPad h x := by
  funext j
  by_cases hj : j.val<a
  · have hh : e ⟨j.val,hj⟩=j := Fin.ext (he _)
    rw [←hh,(wire_context_extend a b e (fun _ => false)).1]
    simp only [zeroPad,he,dif_pos hj]
  · have hout : ¬∃ i, e i=j := by
      rintro ⟨i,hi⟩; have hv := congrArg Fin.val hi; rw [he] at hv; have := i.isLt; omega
    rw [(wire_context_extend a b e (fun _ => false)).2.1 _ _ hout]
    simp only [zeroPad,dif_neg hj]
private theorem zeroPad_comp {a b c : ℕ} (hab : a≤b) (hbc : b≤c) (x : Reg a) :
    zeroPad hbc (zeroPad hab x)=zeroPad (hab.trans hbc) x := by
  funext j; simp only [zeroPad]; split_ifs <;> first | rfl | omega
private theorem fullInput_zero (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    ShiftedSchurSearchPrep.fullInput N n qw b qe s x (fun _ => false) false false =
      zeroPad (by unfold ShiftedSchurSearchPrep.width ShiftedSchurSearchPrep.sourceWidth; omega) x := by
  unfold ShiftedSchurSearchPrep.fullInput ShiftedSchurSearchPrep.fullFrame
  simp only [ite_self]
  rw [prefix_extension (by unfold ShiftedSchurSearchPrep.width; omega)
    (ShiftedSchurSearchPrep.searchWires _ _ _ _) (fun _ => rfl)]
  have hd : ∀ (C o : ℕ), booleanDAGInput (q1NodalGreenInputWidth n) C o x (fun _ => false)=
      zeroPad (by omega) x := by
    intro C o; funext j; simp only [booleanDAGInput,zeroPad]; split_ifs <;> rfl
  rw [hd]
  exact zeroPad_comp _ _ x
theorem input_le_width {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) : I n≤W n t p := by
  change q1NodalGreenInputWidth (2^n).size≤ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1)+2+n+ShiftedSchurMaterialFrame.extra p
  dsimp only [ShiftedSchurPhaseContext.actualSourceWidth,ShiftedSchurSearchPrep.sourceWidth]
  omega
theorem code_prefix {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) (a : ValidLabel n) :
    code n t p a=zeroPad (input_le_width n t p) (q1NodalGreenInput (2^n) a.val.1 a.val.2.1 (0,a.val.2.2)) := by
  let A := ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
  have hI : I n≤A+2 := by
    change q1NodalGreenInputWidth (2^n).size≤A+2
    dsimp only [A,ShiftedSchurPhaseContext.actualSourceWidth,ShiftedSchurSearchPrep.sourceWidth]; omega
  have hS : A+2≤S n t := by change A+2≤A+2+n; omega
  have hW : S n t≤W n t p := by change S n t≤S n t+ShiftedSchurMaterialFrame.extra p; omega
  unfold code ShiftedSchurEnergyContraction.inputAddress
    ShiftedSchurPhaseContext.extendedInput ShiftedSchurPhaseContext.extendOld
  rw [fullInput_zero,prefix_extension (by omega)
    (ShiftedSchurPhaseContext.oldPrefix _ n) (fun _ => rfl)]
  change zeroPad hW (zeroPad hS (zeroPad hI _))=zeroPad _ _
  exact (congrArg (zeroPad hW) (zeroPad_comp hI hS _)).trans
    (zeroPad_comp (hI.trans hS) hW _)
theorem frame_eq_padding {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :
    frame n t p=finiteBasisPadding (code n t p) := by
  have hf : ShiftedSchurMaterialSandwich.inputFrame n t=
      finiteBasisPadding (ShiftedSchurEnergyContraction.inputAddress n t) := rfl
  rw [frame,hf]
  ext z a
  simp only [Matrix.mul_apply,finiteBasisPadding]
  rw [Finset.sum_eq_single (ShiftedSchurEnergyContraction.inputAddress n t a)]
  · rw [if_pos rfl,mul_one]
    rfl
  · intro x _ hx; rw [if_neg hx,mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))
private theorem encode_decode (w : ℕ) (x : Reg w) : booleanWordEncode w (booleanWordLSBValue w x)=x := by
  funext j
  unfold booleanWordEncode booleanWordLSBValue
  have hh : (⟨(bitVecEquiv w (fun i => x (Fin.rev i))).val%2^w,
      Nat.mod_lt _ (by positivity)⟩ : Fin (2^w))=bitVecEquiv w (fun i => x (Fin.rev i)) := by
    apply Fin.ext; exact Nat.mod_eq_of_lt (bitVecEquiv w _).isLt
  rw [hh,Equiv.symm_apply_apply,Fin.rev_rev]
private theorem encoded_pad (n : ℕ) (k : Fin (2^n)) :
    booleanWordEncode (n+1) k.val=Fin.snoc (ShiftedSchurPhaseContext.lowK n k) false := by
  have hv := (boolean_word_lsb_from_nat_and_castSucc n 0
    (Fin.snoc (ShiftedSchurPhaseContext.lowK n k) false)).2.1
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Bool.false_eq_true,if_false,zero_mul,add_zero,
    ShiftedSchurPhaseContext.lowK_value] at hv
  rw [←hv,encode_decode]
private theorem lowK_surjective (n : ℕ) (u : Reg n) :
    ∃ k : Fin (2^n), ShiftedSchurPhaseContext.lowK n k=u := by
  let k : Fin (2^n) := ⟨booleanWordLSBValue n u,(bitVecEquiv n _).isLt⟩
  have hv := (boolean_word_lsb_from_nat_and_castSucc n 0 (Fin.snoc u false)).2.1
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Bool.false_eq_true,if_false,zero_mul,add_zero] at hv
  have he : booleanWordEncode (n+1) k.val=Fin.snoc u false := by
    change booleanWordEncode (n+1) (booleanWordLSBValue n u)=_
    rw [←hv,encode_decode]
  refine ⟨k,?_⟩; funext j
  simpa only [ShiftedSchurPhaseContext.lowK,Fin.snoc_castSucc] using congrFun he j.castSucc
private theorem lowK_zero (n : ℕ) : ShiftedSchurPhaseContext.lowK n 0=(fun _ => false) := by
  have hv : booleanWordLSBValue (n+1) (fun _ => false)=0 := by simp [boolean_word_lsb_value]
  have he := encode_decode (n+1) (fun _ => false)
  rw [hv] at he
  funext j; exact congrFun he j.castSucc
def active (n j : ℕ) : Prop := j<n ∨ (ns n≤j ∧ j<ns n+n) ∨ j=2*ns n+1
def literal (n V : ℕ) (u v : Reg n) (e : Bool) : Reg V := fun j =>
  if hj : j.val<n then u ⟨j.val,hj⟩ else
  if hl : ns n≤j.val ∧ j.val<ns n+n then v ⟨j.val-ns n,by omega⟩ else
  if j.val=2*ns n+1 then e else false
def bits (n V : ℕ) (h : I n≤V) (x : Reg V) (a : Fin 2) : Reg n := fun j =>
  x ⟨a.val*ns n+j.val,by
    have := j.isLt; have hn : ns n=n+1 := Nat.size_pow
    change 2*ns n+2≤V at h
    fin_cases a
    · simpa only [Fin.val_zero,zero_mul,zero_add] using (show j.val<V by omega)
    · simpa only [Fin.val_one,one_mul] using (show ns n+j.val<V by omega)⟩
def ebit (n V : ℕ) (h : I n≤V) (x : Reg V) : Bool := x ⟨2*ns n+1,by dsimp [I,q1NodalGreenInputWidth] at h; omega⟩
def predicate (n V : ℕ) (h : I n≤V) (x : Reg V) : Prop :=
  (∀ j, ¬active n j.val → x j=false) ∧ (bits n V h x 1≠(fun _ => false) ∨ ebit n V h x=true)
private theorem encoded_read (n : ℕ) (k : Fin (2^n)) (j : Fin (ns n)) :
    booleanWordEncode (ns n) k.val j=
      if hj : j.val<n then ShiftedSchurPhaseContext.lowK n k ⟨j.val,hj⟩ else false := by
  have hp : booleanWordEncode (ns n) k.val = fun i : Fin (ns n) =>
      if hi : i.val<n then ShiftedSchurPhaseContext.lowK n k ⟨i.val,hi⟩ else false := by
    rw [show ns n=n+1 from Nat.size_pow,encoded_pad]
    funext i
    dsimp only [Fin.snoc]
    split_ifs <;> rfl
  exact congrFun hp j
private theorem raw_display (n : ℕ) (k l : Fin (2^n)) (e : Fin 2) (j : Fin (I n)) :
    q1NodalGreenInput (2^n) k l (0,e) j=literal n (I n)
      (ShiftedSchurPhaseContext.lowK n k) (ShiftedSchurPhaseContext.lowK n l) (decide (e=1)) j := by
  have hn : ns n=n+1 := Nat.size_pow
  have hj : j.val<2*ns n+2 := j.isLt
  dsimp only [q1NodalGreenInput]
  by_cases hk : j.val<ns n
  · rw [dif_pos hk,encoded_read]
    dsimp only [literal]
    by_cases h0 : j.val<n
    · simp only [dif_pos h0]
    · have h1 : ¬(ns n≤j.val ∧ j.val<ns n+n) := by omega
      have h2 : ¬j.val=2*ns n+1 := by omega
      simp only [dif_neg h0,dif_neg h1,if_neg h2]
  · rw [dif_neg hk]
    by_cases hl : j.val<2*ns n
    · rw [dif_pos hl,encoded_read]
      have h0 : ¬j.val<n := by omega
      dsimp only [literal]
      rw [dif_neg h0]
      by_cases h1 : j.val-ns n<n
      · have h2 : ns n≤j.val ∧ j.val<ns n+n := by omega
        simp only [dif_pos h1,dif_pos h2]
      · have h2 : ¬(ns n≤j.val ∧ j.val<ns n+n) := by omega
        have h3 : ¬j.val=2*ns n+1 := by omega
        simp only [dif_neg h1,dif_neg h2,if_neg h3]
    · rw [dif_neg hl]
      have h0 : ¬j.val<n := by omega
      have h1 : ¬(ns n≤j.val ∧ j.val<ns n+n) := by omega
      dsimp only [literal]
      rw [dif_neg h0,dif_neg h1]
      by_cases h2 : j.val=2*ns n
      · have h3 : ¬j.val=2*ns n+1 := by omega
        rw [if_pos h2,if_neg h3]; rfl
      · have h3 : j.val=2*ns n+1 := by omega
        rw [if_neg h2,if_pos h3]
theorem code_display {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) (a : ValidLabel n) :
    code n t p a=literal n (W n t p) (ShiftedSchurPhaseContext.lowK n a.val.1)
      (ShiftedSchurPhaseContext.lowK n a.val.2.1) (decide (a.val.2.2=1)) := by
  rw [code_prefix]; funext j
  have hn : ns n=n+1 := Nat.size_pow
  by_cases hj : j.val<I n
  · rw [zeroPad,dif_pos hj,raw_display]
    rfl
  · have hI : ¬j.val<2*ns n+2 := hj
    have h0 : ¬j.val<n := by omega
    have h1 : ¬(ns n≤j.val ∧ j.val<ns n+n) := by omega
    have h2 : ¬j.val=2*ns n+1 := by omega
    simp only [zeroPad,dif_neg hj,literal,dif_neg h0,dif_neg h1,if_neg h2]
private theorem literal_bits (n V : ℕ) (h : I n≤V) (u v : Reg n) (e : Bool) :
    bits n V h (literal n V u v e) 0=u ∧ bits n V h (literal n V u v e) 1=v ∧
      ebit n V h (literal n V u v e)=e := by
  constructor
  · funext j; simp [bits,literal,j.isLt]
  constructor
  · funext j
    have hn : ns n=n+1 := Nat.size_pow
    simp only [bits,literal,Fin.val_one,one_mul]
    rw [dif_neg (by omega),dif_pos (by constructor <;> have := j.isLt <;> omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · have hn : ns n=n+1 := Nat.size_pow
    have h0 : ¬2*ns n+1<n := by omega
    have h1 : ¬(ns n≤2*ns n+1 ∧ 2*ns n+1<ns n+n) := by omega
    simp only [ebit,literal,dif_neg h0,dif_neg h1,ite_true]
private theorem alias_nonzero (n : ℕ) (l : Fin (2^n)) (e : Fin 2) :
    q1AliasIndex (2^n) e l≠0 ↔ l≠0 ∨ e≠0 := by
  change finProdFinEquiv (e,l)≠finProdFinEquiv (0,0) ↔ _
  simp only [ne_eq,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq,not_and_or,or_comm]
private theorem fin2_one (e : Fin 2) (h : e≠0) : e=1 := by fin_cases e <;> simp_all
private theorem bool_fin2 (b : Bool) : decide ((if b then (1 : Fin 2) else 0)=1)=b := by
  cases b <;> rfl
theorem image_iff {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) (x : Reg (W n t p)) :
    (∃ a : ValidLabel n, code n t p a=x) ↔ predicate n (W n t p) (input_le_width n t p) x := by
  let h := input_le_width n t p
  constructor
  · rintro ⟨a,rfl⟩; rw [code_display]
    refine ⟨?_,?_⟩
    · intro j hj; simp only [literal]; split_ifs <;> first | rfl | exact False.elim (hj (by simp_all [active]))
    · rw [(literal_bits n _ h _ _ _).2.1,(literal_bits n _ h _ _ _).2.2]
      rcases (alias_nonzero n _ _).mp a.property with hl|he
      · left; intro hz; apply hl; apply Fin.ext
        calc
          a.val.2.1.val=booleanWordLSBValue n (ShiftedSchurPhaseContext.lowK n a.val.2.1) :=
            (ShiftedSchurPhaseContext.lowK_value n _).symm
          _ = booleanWordLSBValue n (fun _ => false) := congrArg (booleanWordLSBValue n) hz
          _ = 0 := by simp [boolean_word_lsb_value]
      · right; simp only [fin2_one _ he,decide_true]
  · rintro ⟨hs,hne⟩
    obtain ⟨k,hk⟩ := lowK_surjective n (bits n _ h x 0)
    obtain ⟨l,hl⟩ := lowK_surjective n (bits n _ h x 1)
    let e : Fin 2 := if ebit n _ h x then 1 else 0
    have he : decide (e=1)=ebit n _ h x := bool_fin2 _
    have hv : q1AliasIndex (2^n) e l≠0 := by
      rw [alias_nonzero]; by_contra hh
      have hh' : l=0 ∧ e=0 := by tauto
      rcases hne with hn|hn
      · apply hn; rw [←hl,hh'.1,lowK_zero]
      · have hf : ebit n _ h x=false := by simpa [hh'.2] using he.symm
        rw [hf] at hn; contradiction
    refine ⟨⟨(k,l,e),hv⟩,?_⟩
    rw [code_display,hk,hl,he]; funext j
    dsimp only [literal]
    by_cases hj : j.val<n
    · rw [dif_pos hj]
      simp only [bits,Fin.val_zero,zero_mul,zero_add]
    · rw [dif_neg hj]
      by_cases hl' : ns n≤j.val ∧ j.val<ns n+n
      · rw [dif_pos hl']
        simp only [bits,Fin.val_one,one_mul]
        congr 1; apply Fin.ext; dsimp only; omega
      · rw [dif_neg hl']
        by_cases he' : j.val=2*ns n+1
        · rw [if_pos he']
          change x ⟨2*ns n+1,_⟩=x j
          exact congrArg x (Fin.ext he'.symm)
        · rw [if_neg he']
          exact (hs j (by simp only [active]; tauto)).symm
theorem predicate_bits (n V : ℕ) (h : I n≤V) (x : Reg V) :
    predicate n V h x ↔ (∀ j, ¬active n j.val → x j=false) ∧
      ((∃ i : Fin n, bits n V h x 1 i=true) ∨ ebit n V h x=true) := by
  simp [predicate,funext_iff]
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCodeImage
