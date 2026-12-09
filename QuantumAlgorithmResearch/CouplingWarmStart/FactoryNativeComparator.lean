import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeMeasure
import Qatlib.Concepts.ClusterPatterns.AdaptiveEuler.CountedClusterSequence
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ClusterPatterns.AdaptiveEuler
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Literal shared-prefix comparison with the factory's scratch layout.
The equality chain is uncomputed by replaying its original native blocks. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators
set_option autoImplicit false

private theorem cmpX_basis {N : ℕ} (w : Fin N) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N [.x w.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
  simp only [finiteCodeCircuit,List.map_cons,List.map_nil,finiteCodeMatrix,
    dif_pos w.isLt,run_gate,run_nil]
  rw [applyGate_wireGate_ket]
  cases hw : x w <;> simp [PauliX,permMatrix]

/-- Equality on the second control, in the actual Python CCX/X order. -/
private def cmpPattern {N : ℕ} (p w t : Fin N) (b : Bool) : List FiniteGateCode :=
  if b then finiteToffoliWord p.val w.val t.val else
    [.x w.val] ++ finiteToffoliWord p.val w.val t.val ++ [.x w.val]

private theorem cmpPattern_basis {N : ℕ} (p w t : Fin N)
    (hpw : p≠w) (hpt : p≠t) (hwt : w≠t) (b : Bool) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N (cmpPattern p w t b)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x p && (x w == b)))) := by
  cases b with
  | true =>
    simpa [cmpPattern] using finiteToffoliWord_basis p w t hpw hpt hwt x
  | false =>
    simp only [cmpPattern,Bool.false_eq_true,if_false,finiteCodeCircuit,List.map_append,run_append]
    change Run 1 (finiteCodeCircuit N [.x w.val])
      (Run 1 (finiteCodeCircuit N (finiteToffoliWord p.val w.val t.val))
        (Run 1 (finiteCodeCircuit N [.x w.val]) (Qatlib.Foundations.PureStateMath.Ket x))) = _
    rw [cmpX_basis,finiteToffoliWord_basis p w t hpw hpt hwt,cmpX_basis]
    congr 1
    funext i
    by_cases hit : i=t
    · subst i
      simp [Function.update_of_ne hwt,Function.update_of_ne hpw,
        Function.update_of_ne hwt.symm]
    · by_cases hiw : i=w
      · subst i
        simp [Function.update_of_ne hwt]
      · simp [Function.update_of_ne hit,Function.update_of_ne hiw]

private def cmpLex {N : ℕ} : List (Fin N × Bool) → Reg N → Bool
  | [],_ => false
  | (w,b)::ps,x => ((!x w) && b) || ((x w == b) && cmpLex ps x)

/-- Shared prefix: term, equality compute, recursive tail, then the original
same equality block replayed. Total invalid layouts have an empty default. -/
private def cmpPrefixWord {N : ℕ} :
    List (Fin N × Bool) → Fin N → Fin N → List (Fin N) → List FiniteGateCode
  | [],_,_,_ => []
  | (w,b)::ps,p,t,ws =>
    let term := if b then cmpPattern p w t false else []
    match ps with
    | [] => term
    | _::_ => match ws with
      | [] => []
      | s::ss => term ++ cmpPattern p w s b ++ cmpPrefixWord ps s t ss ++ cmpPattern p w s b

private theorem cmpLex_update {N : ℕ} (ps : List (Fin N × Bool)) (x : Reg N)
    (t : Fin N) (v : Bool) (ht : t∉ps.map Prod.fst) :
    cmpLex ps (Function.update x t v)=cmpLex ps x := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have ha : a.1≠t := by intro he; apply ht; simp [he]
    have hp : t∉ps.map Prod.fst := by
      intro hm
      exact ht (List.mem_cons_of_mem _ hm)
    simp only [cmpLex,Function.update_of_ne ha,ih hp]

private theorem cmpTerm_basis {N : ℕ} (p w t : Fin N)
    (hpw : p≠w) (hpt : p≠t) (hwt : w≠t) (b : Bool) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (finiteCodeCircuit N (if b then cmpPattern p w t false else [])) (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x p && ((!x w) && b)))) := by
  cases b with
  | false => simp [finiteCodeCircuit,run_nil]
  | true => simpa using cmpPattern_basis p w t hpw hpt hwt false x

private theorem cmpPrefixWord_basis {N : ℕ} (ps : List (Fin N × Bool)) (p t : Fin N)
    (ws : List (Fin N)) (hnd : (p::t::(ps.map Prod.fst++ws)).Nodup)
    (hlen : ps.length-1≤ws.length) (x : Reg N) (hclean : ∀ w∈ws,x w=false) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N (cmpPrefixWord ps p t ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x p && cmpLex ps x))) := by
  induction ps generalizing p ws x with
  | nil => simp [cmpPrefixWord,cmpLex,finiteCodeCircuit,run_nil]
  | cons a ps ih =>
    rcases a with ⟨w,b⟩
    have hpt : p≠t := by
      intro he
      subst t
      simp at hnd
    have hpw : p≠w := by
      intro he
      subst w
      simp at hnd
    have hwt : w≠t := by
      intro he
      subst w
      simp at hnd
    cases ps with
    | nil =>
      simpa [cmpPrefixWord,cmpLex] using cmpTerm_basis p w t hpw hpt hwt b x
    | cons a ps =>
      cases ws with
      | nil => simp at hlen
      | cons s ss =>
        have hps : p≠s := by
          intro he
          subst s
          simp at hnd
        have hws : w≠s := by
          intro he
          subst s
          simp at hnd
        have hst : s≠t := by
          intro he
          subst s
          simp at hnd
        have hs0 : x s=false := hclean s (by simp)
        have hnd' : (s::t::((a::ps).map Prod.fst++ss)).Nodup := by
          simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_cons,
            List.mem_append,not_or] at hnd ⊢
          grind
        have hlen' : (a::ps).length - 1 ≤ ss.length := by simpa using hlen
        have htR : t∉(a::ps).map Prod.fst := by
          simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_cons,
            List.mem_append,not_or] at hnd
          grind
        have hsR : s∉(a::ps).map Prod.fst := by
          simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_cons,
            List.mem_append,not_or] at hnd
          grind
        let d := x p && ((!x w) && b)
        let v := x p && (x w == b)
        let u := Function.update x t (x t ^^ d)
        let y := Function.update u s v
        have hup : u p=x p := Function.update_of_ne hpt _ _
        have huw : u w=x w := Function.update_of_ne hwt _ _
        have hus : u s=false := by simp only [u,Function.update_of_ne hst,hs0]
        have hyp : y p=x p := by simp only [y,Function.update_of_ne hps,hup]
        have hyw : y w=x w := by simp only [y,Function.update_of_ne hws,huw]
        have hys : y s=v := Function.update_self _ _ _
        have hyt : y t=(x t ^^ d) := by simp only [y,Function.update_of_ne hst.symm,u,Function.update_self]
        have hyR : cmpLex (a::ps) y=cmpLex (a::ps) x := by
          rw [cmpLex_update _ _ s v hsR,cmpLex_update _ _ t _ htR]
        have hyclean : ∀ z∈ss,y z=false := by
          intro z hz
          have hzt : z≠t := by
            simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_cons,
              List.mem_append,not_or] at hnd
            grind
          have hzs : z≠s := by
            have hs : (s::ss).Nodup := by
              exact List.Nodup.of_append_right ((List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2)
            exact fun he => (List.nodup_cons.mp hs).1 (he ▸ hz)
          simp only [y,u,Function.update_of_ne hzt,Function.update_of_ne hzs]
          exact hclean z (by simp [hz])
        have hir := ih s ss hnd' hlen' y hyclean
        let r := Function.update y t (y t ^^ (y s && cmpLex (a::ps) y))
        have hrp : r p=x p := by simp only [r,Function.update_of_ne hpt,hyp]
        have hrw : r w=x w := by simp only [r,Function.update_of_ne hwt,hyw]
        have hrs : r s=v := by simp only [r,Function.update_of_ne hst,hys]
        have hout : Function.update r s (r s ^^ (r p && (r w == b))) =
            Function.update x t (x t ^^ (x p && cmpLex ((w,b)::a::ps) x)) := by
          rw [hrp,hrw,hrs]
          have hcancel : (v ^^ (x p && (x w == b)))=false := by simp [v]
          rw [hcancel]
          funext i
          by_cases his : i=s
          · subst i
            simp [Function.update_of_ne hst,hs0]
          · by_cases hit : i=t
            · subst i
              simp only [Function.update_of_ne hst.symm,Function.update_self]
              dsimp only [r]
              rw [Function.update_self]
              rw [hyt,hys,hyR]
              change ((x t ^^ (x p && ((!x w) && b))) ^^
                ((x p && (x w == b)) && cmpLex (a::ps) x)) =
                (x t ^^ (x p && (((!x w) && b) || ((x w == b) && cmpLex (a::ps) x))))
              have hb : ∀ f p w b l : Bool,
                  ((f ^^ (p && ((!w) && b))) ^^ ((p && (w == b)) && l)) =
                    (f ^^ (p && (((!w) && b) || ((w == b) && l)))) := by decide
              exact hb (x t) (x p) (x w) b (cmpLex (a::ps) x)
            · simp [Function.update_of_ne his,Function.update_of_ne hit,r,y,u]
        simp only [cmpPrefixWord,finiteCodeCircuit,List.map_append,run_append]
        change Run 1 (finiteCodeCircuit N (cmpPattern p w s b))
          (Run 1 (finiteCodeCircuit N (cmpPrefixWord (a::ps) s t ss))
            (Run 1 (finiteCodeCircuit N (cmpPattern p w s b))
              (Run 1 (finiteCodeCircuit N (if b then cmpPattern p w t false else [])) (Qatlib.Foundations.PureStateMath.Ket x)))) = _
        rw [cmpTerm_basis p w t hpw hpt hwt]
        change Run 1 (finiteCodeCircuit N (cmpPattern p w s b))
          (Run 1 (finiteCodeCircuit N (cmpPrefixWord (a::ps) s t ss))
            (Run 1 (finiteCodeCircuit N (cmpPattern p w s b)) (Qatlib.Foundations.PureStateMath.Ket u))) = _
        rw [cmpPattern_basis p w s hpw hps hws,hup,huw,hus,Bool.false_xor]
        change Run 1 (finiteCodeCircuit N (cmpPattern p w s b))
          (Run 1 (finiteCodeCircuit N (cmpPrefixWord (a::ps) s t ss)) (Qatlib.Foundations.PureStateMath.Ket y)) = _
        rw [hir]
        change Run 1 (finiteCodeCircuit N (cmpPattern p w s b)) (Qatlib.Foundations.PureStateMath.Ket r) = _
        rw [cmpPattern_basis p w s hpw hps hws,hout]

/-- Strict internal threshold range is essential; the full threshold is a
separate Python branch and its top testBit is not this comparison. -/
private theorem cmpTopBit (n A : ℕ) (hA : A<2^(n+1)) :
    A.testBit n=decide (2^n≤A) := by
  by_cases ht : 2^n≤A
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ht hA]
    simp [ht]
  · rw [Nat.testBit_lt_two_pow (by omega : A<2^n)]
    simp [ht]

/-- Dropping a top bit preserves every lower literal Python testBit. -/
private theorem cmpLowerBits (n A i : ℕ) (hi : i<n) :
    (A%2^n).testBit i=A.testBit i := by
  simp [Nat.testBit_mod_two_pow,hi]

/-- Numeric recursion behind the actual first-difference comparator, not a
replacement comparator compiler. False threshold bits permit only equality;
true threshold bits permit the first strict zero or later equal-prefix strictness. -/
private theorem cmpNumericStep (n A : ℕ) (hA : A<2^(n+1)) (b : Bool) (x : Reg n) :
    decide ((bitVecEquiv (n+1) (Fin.cons b x)).val<A) =
      ((!b && A.testBit n) ||
        ((b == A.testBit n) && decide ((bitVecEquiv n x).val<A%2^n))) := by
  rw [bitVecEquiv_cons_val,cmpTopBit n A hA]
  have hv := (bitVecEquiv n x).isLt
  have h2 : A<2^n+2^n := by simpa [pow_succ,Nat.mul_two] using hA
  by_cases ht : 2^n≤A
  · have hm : A%2^n=A-2^n := by
      rw [Nat.mod_eq_sub_mod ht,Nat.mod_eq_of_lt (by omega : A-2^n<2^n)]
    rw [hm]
    cases b <;> apply Bool.eq_iff_iff.mpr <;>
      simp [boolEquivFin2,ht] <;> omega
  · have hlt : A<2^n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    cases b with
    | false => simp [boolEquivFin2,ht]
    | true =>
      apply Bool.eq_iff_iff.mpr
      simp [boolEquivFin2,ht]
      omega

/-- MSB-first Boolean lexicographic recurrence over literal threshold bits.
This defines only a mathematical predicate, not a gate word or paid algorithm. -/
private def cmpMSBLess : (n : ℕ) → ℕ → Reg n → Bool
  | 0, _, _ => false
  | n+1, A, x =>
      (!x 0 && A.testBit n) ||
        ((x 0 == A.testBit n) && cmpMSBLess n (A%2^n) (Fin.tail x))

private theorem cmpMSBLess_correct (n A : ℕ) (hA : A<2^n) (x : Reg n) :
    cmpMSBLess n A x=decide ((bitVecEquiv n x).val<A) := by
  induction n generalizing A with
  | zero =>
    have h0 : A=0 := by simpa using hA
    simp [cmpMSBLess,h0]
  | succ n ih =>
    rw [cmpMSBLess,ih (A%2^n) (Nat.mod_lt _ (by positivity))]
    simpa only [Fin.cons_self_tail] using
      (cmpNumericStep n A hA (x 0) (Fin.tail x)).symm


private def cmpPairs {N : ℕ} (n : ℕ) (refs : Fin n → Fin N) (A : ℕ) : List (Fin N × Bool) :=
  List.ofFn (fun i => (refs i,A.testBit (n-1-i.val)))

private theorem cmpPairs_lex {N : ℕ} (n : ℕ) (refs : Fin n → Fin N)
    (A : ℕ) (x : Reg N) :
    cmpLex (cmpPairs n refs A) x=cmpMSBLess n A (fun i => x (refs i)) := by
  induction n generalizing A with
  | zero => simp [cmpPairs,cmpLex,cmpMSBLess]
  | succ n ih =>
    have he : List.ofFn (fun i : Fin n => (refs i.succ,A.testBit (n+1-1-i.succ.val))) =
        cmpPairs n (fun i => refs i.succ) (A%2^n) := by
      unfold cmpPairs
      congr 1
      funext i
      congr 1
      have hi := i.isLt
      have hk : n+1-1-i.succ.val=n-1-i.val := by simp only [Fin.val_succ]; omega
      rw [hk,cmpLowerBits n A (n-1-i.val) (by omega)]
    rw [cmpPairs,List.ofFn_succ,cmpLex]
    rw [he,ih]
    rfl

private theorem cmpPairs_numeric {N : ℕ} (n : ℕ) (refs : Fin n → Fin N)
    (A : ℕ) (hA : A<2^n) (x : Reg N) :
    cmpLex (cmpPairs n refs A) x =
      decide ((bitVecEquiv n (fun i => x (refs i))).val<A) := by
  rw [cmpPairs_lex,cmpMSBLess_correct n A hA]

private def cmpLabelWire (h : ℕ) : Fin (factoryNativeWidth h) :=
  ⟨0,by unfold factoryNativeWidth; omega⟩

/-- MSB scan order h,h-1,...,1 on the little-endian physical reference. -/
def factoryComparatorRefWire (h : ℕ) (i : Fin h) : Fin (factoryNativeWidth h) :=
  ⟨i.rev.val+1,by have := i.rev.isLt; unfold factoryNativeWidth; omega⟩

def factoryComparatorReadReference (h : ℕ) (x : Reg (factoryNativeWidth h)) : Reg h :=
  fun i => x (factoryComparatorRefWire h i)

private theorem cmpRef_bounds (h : ℕ) (i : Fin h) :
    1≤(factoryComparatorRefWire h i).val ∧ (factoryComparatorRefWire h i).val≤h := by
  have := i.rev.isLt
  dsimp [factoryComparatorRefWire]
  omega

private theorem cmpScratch_bounds (h : ℕ) (w : Fin (factoryNativeWidth h))
    (hw : w∈factoryNativeScratch h) : h+3≤w.val := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  change h+3≤h+3+i.val
  omega

private theorem cmpLayout_nodup (h A : ℕ) :
    (cmpLabelWire h::factoryNativeFlag h::
      ((cmpPairs h (factoryComparatorRefWire h) A).map Prod.fst++factoryNativeScratch h)).Nodup := by
  have hm : (cmpPairs h (factoryComparatorRefWire h) A).map Prod.fst =
      List.ofFn (factoryComparatorRefWire h) := by
    simp only [cmpPairs,List.map_ofFn]
    rfl
  rw [hm]
  have hr : (List.ofFn (factoryComparatorRefWire h)).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j he
    apply Fin.rev_injective
    apply Fin.ext
    have hv := congrArg Fin.val he
    change i.rev.val+1=j.rev.val+1 at hv
    omega
  have hs : (factoryNativeScratch h).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j he
    apply Fin.ext
    have hv := congrArg Fin.val he
    change h+3+i.val=h+3+j.val at hv
    omega
  have hrs : ((List.ofFn (factoryComparatorRefWire h))++factoryNativeScratch h).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hr,hs,?_⟩
    intro w hw z hz he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    have hb := cmpRef_bounds h i
    have hc := cmpScratch_bounds h z hz
    have hv := congrArg Fin.val he
    omega
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    rcases List.mem_cons.mp hm with he | hm
    · have hv := congrArg Fin.val he
      dsimp [cmpLabelWire,factoryNativeFlag] at hv
      omega
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨i,he⟩ := List.mem_ofFn.mp hm
        have hb := cmpRef_bounds h i
        have hv := congrArg Fin.val he
        dsimp [cmpLabelWire] at hv
        omega
      · have hb := cmpScratch_bounds h _ hm
        dsimp [cmpLabelWire] at hb
        omega
  · apply List.nodup_cons.mpr
    refine ⟨?_,hrs⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i,he⟩ := List.mem_ofFn.mp hm
      have hb := cmpRef_bounds h i
      have hv := congrArg Fin.val he
      dsimp [factoryNativeFlag] at hv
      omega
    · have hb := cmpScratch_bounds h _ hm
      dsimp [factoryNativeFlag] at hb
      omega

private def cmpBodyWord (h A : ℕ) : List FiniteGateCode :=
  if A=2^h then [.cx 0 (h+1)] else
    cmpPrefixWord (cmpPairs h (factoryComparatorRefWire h) A)
      (cmpLabelWire h) (factoryNativeFlag h) (factoryNativeScratch h)

/-- Literal entry: only the whole threshold zero/full endpoints short circuit.
An internal all-zero remainder still computes/uncomputes its equality chain. -/
def factoryThresholdWord (h : ℕ) (label : Bool) (A : ℕ) : List FiniteGateCode :=
  if A=0 then [] else
    let pre := if label then [] else [.x 0]
    pre ++ cmpBodyWord h A ++ pre

/-- The physical reference frame reads exactly the original source reference. -/
theorem factoryComparatorReadReference_source (h : ℕ) (z : FactoryBasis h) :
    factoryComparatorReadReference h (factoryNativeSourceInput h z)=z.1.2 := by
  funext i
  have hi := i.rev.isLt
  change factoryNativeCleanInput h (factorySourceBaseInput h z false)
    ⟨i.rev.val+1,by unfold factoryNativeWidth; omega⟩ = _
  have hb : i.rev.val+1<h+3 := by omega
  simp only [factoryNativeCleanInput,dif_pos hb]
  rw [factorySourceBaseInput_ref,Fin.rev_rev]

private theorem cmpCX_basis {N : ℕ} (p t : Fin N) (hpt : p≠t) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N [.cx p.val t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ x p)) := by
  have hv : p.val≠t.val := fun he => hpt (Fin.ext he)
  simp only [finiteCodeCircuit,List.map_cons,List.map_nil,finiteCodeMatrix,
    dif_pos (show p.val<N ∧ t.val<N ∧ p.val≠t.val from ⟨p.isLt,t.isLt,hv⟩),run_gate,run_nil]
  exact applyGate_cnotGate_ket N p t hpt x

private theorem cmpLabelFlag_ne (h : ℕ) : cmpLabelWire h≠factoryNativeFlag h := by
  intro he
  have hv := congrArg Fin.val he
  dsimp [cmpLabelWire,factoryNativeFlag] at hv
  omega

private theorem cmpBody_basis (h A : ℕ) (hA : A≤2^h)
    (x : Reg (factoryNativeWidth h)) (hclean : ∀ w∈factoryNativeScratch h,x w=false) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (cmpBodyWord h A)) (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x (factoryNativeFlag h)
          (x (factoryNativeFlag h) ^^ (x (cmpLabelWire h) &&
            decide ((bitVecEquiv h (factoryComparatorReadReference h x)).val<A)))) := by
  by_cases he : A=2^h
  · have hv := (bitVecEquiv h (factoryComparatorReadReference h x)).isLt
    rw [cmpBodyWord,if_pos he,he,decide_eq_true hv,Bool.and_true]
    exact cmpCX_basis (cmpLabelWire h) (factoryNativeFlag h) (cmpLabelFlag_ne h) x
  · have hl : (cmpPairs h (factoryComparatorRefWire h) A).length-1≤
        (factoryNativeScratch h).length := by simp [cmpPairs,factoryNativeScratch]
    have hh := cmpPrefixWord_basis _ _ _ _ (cmpLayout_nodup h A) hl x hclean
    rw [cmpPairs_numeric h (factoryComparatorRefWire h) A (by omega)] at hh
    rw [cmpBodyWord,if_neg he]
    exact hh

/-- Every physical basis input and arbitrary initial comparison flag, with
scratch initialized to zero. Label/reference/good/scratch are restored exactly. -/
theorem factoryThresholdWord_basis (h : ℕ) (label : Bool) (A : ℕ) (hA : A≤2^h)
    (x : Reg (factoryNativeWidth h)) (hclean : ∀ w∈factoryNativeScratch h,x w=false) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryThresholdWord h label A)) (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x (factoryNativeFlag h)
          (x (factoryNativeFlag h) ^^ ((x (cmpLabelWire h) == label) &&
            decide ((bitVecEquiv h (factoryComparatorReadReference h x)).val<A)))) := by
  by_cases h0 : A=0
  · simp [factoryThresholdWord,h0,finiteCodeCircuit,run_nil]
  · cases label with
    | true => simpa [factoryThresholdWord,h0] using cmpBody_basis h A hA x hclean
    | false =>
      let q := Function.update x (cmpLabelWire h) (!(x (cmpLabelWire h)))
      have hqf : q (factoryNativeFlag h)=x (factoryNativeFlag h) :=
        Function.update_of_ne (cmpLabelFlag_ne h).symm _ _
      have hqp : q (cmpLabelWire h)= !(x (cmpLabelWire h)) := Function.update_self _ _ _
      have hqc : ∀ w∈factoryNativeScratch h,q w=false := by
        intro w hw
        have hb := cmpScratch_bounds h w hw
        have hwp : w≠cmpLabelWire h := by
          intro he
          have hv := congrArg Fin.val he
          dsimp [cmpLabelWire] at hv
          omega
        rw [show q w=x w from Function.update_of_ne hwp _ _]
        exact hclean w hw
      have hqr : factoryComparatorReadReference h q=factoryComparatorReadReference h x := by
        funext i
        have hb := cmpRef_bounds h i
        have hwp : factoryComparatorRefWire h i≠cmpLabelWire h := by
          intro he
          have hv := congrArg Fin.val he
          dsimp [cmpLabelWire] at hv
          omega
        exact Function.update_of_ne hwp _ _
      simp only [factoryThresholdWord,if_neg h0,Bool.false_eq_true,if_false,
        finiteCodeCircuit,List.map_append,run_append]
      change Run 1 (finiteCodeCircuit (factoryNativeWidth h) [.x (cmpLabelWire h).val])
        (Run 1 (finiteCodeCircuit (factoryNativeWidth h) (cmpBodyWord h A))
          (Run 1 (finiteCodeCircuit (factoryNativeWidth h) [.x (cmpLabelWire h).val]) (Qatlib.Foundations.PureStateMath.Ket x))) = _
      rw [cmpX_basis]
      change Run 1 (finiteCodeCircuit (factoryNativeWidth h) [.x (cmpLabelWire h).val])
        (Run 1 (finiteCodeCircuit (factoryNativeWidth h) (cmpBodyWord h A)) (Qatlib.Foundations.PureStateMath.Ket q)) = _
      rw [cmpBody_basis h A hA q hqc,cmpX_basis,hqf,hqp,hqr]
      congr 1
      funext i
      by_cases hif : i=factoryNativeFlag h
      · subst i
        simp [Function.update_of_ne (cmpLabelFlag_ne h),
          Function.update_of_ne (cmpLabelFlag_ne h).symm]
      · by_cases hip : i=cmpLabelWire h
        · subst i
          simp [Function.update_of_ne (cmpLabelFlag_ne h),q]
        · simp [Function.update_of_ne hif,Function.update_of_ne hip,q]

/-- Both label branches, in the same order as the actual factory generator. -/
def factoryComparatorWord (h : ℕ) (A : Bool → ℕ) : List FiniteGateCode :=
  factoryThresholdWord h false (A false) ++ factoryThresholdWord h true (A true)

/-- Same full comparison on every physical basis input, not only a uniform
reference, and with arbitrary initial flag. All scratch is returned to zero. -/
theorem factoryComparatorWord_basis (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (x : Reg (factoryNativeWidth h)) (hclean : ∀ w∈factoryNativeScratch h,x w=false) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryComparatorWord h A)) (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x (factoryNativeFlag h)
          (x (factoryNativeFlag h) ^^
            decide ((bitVecEquiv h (factoryComparatorReadReference h x)).val<A (x (cmpLabelWire h))))) := by
  let d := (x (cmpLabelWire h) == false) &&
    decide ((bitVecEquiv h (factoryComparatorReadReference h x)).val<A false)
  let y := Function.update x (factoryNativeFlag h) (x (factoryNativeFlag h) ^^ d)
  have hyp : y (cmpLabelWire h)=x (cmpLabelWire h) := Function.update_of_ne (cmpLabelFlag_ne h) _ _
  have hyr : factoryComparatorReadReference h y=factoryComparatorReadReference h x := by
    funext i
    have hb := cmpRef_bounds h i
    have hrf : factoryComparatorRefWire h i≠factoryNativeFlag h := by
      intro he
      have hv := congrArg Fin.val he
      dsimp [factoryNativeFlag] at hv
      omega
    exact Function.update_of_ne hrf _ _
  have hyc : ∀ w∈factoryNativeScratch h,y w=false := by
    intro w hw
    have hb := cmpScratch_bounds h w hw
    have hrf : w≠factoryNativeFlag h := by
      intro he
      have hv := congrArg Fin.val he
      dsimp [factoryNativeFlag] at hv
      omega
    rw [show y w=x w from Function.update_of_ne hrf _ _]
    exact hclean w hw
  simp only [factoryComparatorWord,finiteCodeCircuit,List.map_append,run_append]
  change Run 1 (finiteCodeCircuit (factoryNativeWidth h) (factoryThresholdWord h true (A true)))
    (Run 1 (finiteCodeCircuit (factoryNativeWidth h) (factoryThresholdWord h false (A false))) (Qatlib.Foundations.PureStateMath.Ket x)) = _
  rw [factoryThresholdWord_basis h false (A false) (hA false) x hclean]
  change Run 1 (finiteCodeCircuit (factoryNativeWidth h) (factoryThresholdWord h true (A true))) (Qatlib.Foundations.PureStateMath.Ket y) = _
  rw [factoryThresholdWord_basis h true (A true) (hA true) y hyc,hyp,hyr]
  congr 1
  funext i
  by_cases hif : i=factoryNativeFlag h
  · subst i
    simp only [Function.update_self,y]
    dsimp only [d]
    cases hp : x (cmpLabelWire h) <;> simp
  · simp [Function.update_of_ne hif,y]

private theorem cmpSource_clean (h : ℕ) (z : FactoryBasis h) :
    ∀ w∈factoryNativeScratch h,factoryNativeSourceInput h z w=false := by
  intro w hw
  have hb := cmpScratch_bounds h w hw
  simp [factoryNativeSourceInput,factoryNativeCleanInput,show ¬w.val<h+3 by omega]

private theorem cmpSource_label (h : ℕ) (z : FactoryBasis h) :
    factoryNativeSourceInput h z (cmpLabelWire h)=z.1.1 := by
  simp [factoryNativeSourceInput,factoryNativeCleanInput,cmpLabelWire,factorySourceBaseInput]

private theorem cmpSource_flag (h : ℕ) (z : FactoryBasis h) :
    factoryNativeSourceInput h z (factoryNativeFlag h)=z.2 := by
  simp [factoryNativeSourceInput,factoryNativeCleanInput,factoryNativeFlag,factorySourceBaseInput]

private theorem cmpSource_updateFlag (h : ℕ) (z : FactoryBasis h) (v : Bool) :
    Function.update (factoryNativeSourceInput h z) (factoryNativeFlag h) v =
      factoryNativeSourceInput h (z.1,v) := by
  funext w
  by_cases hw : w=factoryNativeFlag h
  · subst w
    rw [Function.update_self,cmpSource_flag]
  · rw [Function.update_of_ne hw]
    have hwv : w.val≠h+1 := fun he => hw (Fin.ext he)
    dsimp [factoryNativeSourceInput,factoryNativeCleanInput,factorySourceBaseInput]
    split_ifs <;> rfl

/-- Exact native shared-prefix comparator on the explicit reversed source
frame. There is no phase relaxation and no input success/error certificate. -/
theorem factoryComparatorWord_source_basis (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (z : FactoryBasis h) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryComparatorWord h A))
        (Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput h z)) =
      Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput h (factoryComparator h A z)) := by
  rw [factoryComparatorWord_basis h A hA _ (cmpSource_clean h z),
    factoryComparatorReadReference_source,cmpSource_label,cmpSource_flag,cmpSource_updateFlag]
  by_cases hv : (bitVecEquiv h z.1.2).val<A z.1.1
  · simp [factoryComparator,hv]
  · simp [factoryComparator,hv]

/-- Intertwining retains the complete complex source operator, including
coherent labels and reference entries. -/
theorem factoryComparatorWord_source_intertwine (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) *
      factoryNativeSourceFrame h =
        factoryNativeSourceFrame h * permMatrix (factoryComparator h A) := by
  ext y z
  have he := congrFun (factoryComparatorWord_source_basis h A hA z) y
  simpa [finite_phase_word_run,ApplyGate,Qatlib.Foundations.PureStateMath.Ket,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,factoryNativeSourceFrame,permMatrix,ite_mul,mul_ite] using he

private theorem cmpPattern_legal {N : ℕ} (p w t : Fin N)
    (hpw : p≠w) (hpt : p≠t) (hwt : w≠t) (b : Bool) :
    finiteWordLegal N (cmpPattern p w t b)=true := by
  cases b with
  | true => simpa [cmpPattern] using finiteToffoliWord_legal p w t hpw hpt hwt
  | false =>
    simp only [cmpPattern,Bool.false_eq_true,if_false,hcFiniteWordLegal_append,
      finiteToffoliWord_legal p w t hpw hpt hwt]
    simp [finiteWordLegal,finiteCodeLegal,w.isLt]

private theorem cmpPrefixWord_legal {N : ℕ} (ps : List (Fin N × Bool)) (p t : Fin N)
    (ws : List (Fin N)) (hnd : (p::t::(ps.map Prod.fst++ws)).Nodup)
    (hlen : ps.length-1≤ws.length) : finiteWordLegal N (cmpPrefixWord ps p t ws)=true := by
  induction ps generalizing p ws with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨w,b⟩
    have hpt : p≠t := by
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hnd
      grind
    have hpw : p≠w := by
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hnd
      grind
    have hwt : w≠t := by
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hnd
      grind
    have hterm : finiteWordLegal N (if b then cmpPattern p w t false else [])=true := by
      cases b with
      | false => rfl
      | true => exact cmpPattern_legal p w t hpw hpt hwt false
    cases ps with
    | nil => exact hterm
    | cons a ps =>
      cases ws with
      | nil => simp at hlen
      | cons s ss =>
        have hps : p≠s := by
          simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hnd
          grind
        have hws : w≠s := by
          simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hnd
          grind
        have hnd' : (s::t::((a::ps).map Prod.fst++ss)).Nodup := by
          simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hnd ⊢
          grind
        have hr := ih s ss hnd' (by simpa using hlen)
        change finiteWordLegal N ((if b then cmpPattern p w t false else []) ++
          cmpPattern p w s b ++ cmpPrefixWord (a::ps) s t ss ++ cmpPattern p w s b)=true
        simp only [hcFiniteWordLegal_append,hterm,
          cmpPattern_legal p w s hpw hps hws,hr,Bool.and_self]

private theorem cmpPattern_length {N : ℕ} (p w t : Fin N) (b : Bool) :
    (cmpPattern p w t b).length≤17 := by
  cases b <;> simp [cmpPattern,finiteToffoliWord]

private theorem cmpPrefixWord_length {N : ℕ} (ps : List (Fin N × Bool)) (p t : Fin N)
    (ws : List (Fin N)) : (cmpPrefixWord ps p t ws).length≤51*ps.length := by
  induction ps generalizing p ws with
  | nil => simp [cmpPrefixWord]
  | cons a ps ih =>
    rcases a with ⟨w,b⟩
    have ht : (if b then cmpPattern p w t false else []).length≤17 := by
      cases b <;> simp [cmpPattern,finiteToffoliWord]
    cases ps with
    | nil => simpa only [cmpPrefixWord,List.length_cons,List.length_nil] using ht.trans (by omega)
    | cons a ps =>
      cases ws with
      | nil => simp [cmpPrefixWord]
      | cons s ss =>
        have hr := ih s ss
        have hc := cmpPattern_length p w s b
        simp only [cmpPrefixWord,List.length_append,List.length_cons] at hr ⊢
        omega

/-- Every actual native tag has valid distinct in-range addresses. -/
theorem factoryThresholdWord_legal (h : ℕ) (label : Bool) (A : ℕ) :
    finiteWordLegal (factoryNativeWidth h) (factoryThresholdWord h label A)=true := by
  have hb : finiteWordLegal (factoryNativeWidth h) (cmpBodyWord h A)=true := by
    by_cases he : A=2^h
    · have hv : h+1<factoryNativeWidth h := by unfold factoryNativeWidth; omega
      have hz : 0<factoryNativeWidth h := by unfold factoryNativeWidth; omega
      simp [cmpBodyWord,he,finiteWordLegal,finiteCodeLegal,hv,hz]
    · have hl : (cmpPairs h (factoryComparatorRefWire h) A).length-1≤
          (factoryNativeScratch h).length := by simp [cmpPairs,factoryNativeScratch]
      simpa [cmpBodyWord,he] using cmpPrefixWord_legal _ _ _ _ (cmpLayout_nodup h A) hl
  by_cases h0 : A=0
  · simp [factoryThresholdWord,h0,finiteWordLegal]
  · have hx : finiteWordLegal (factoryNativeWidth h) [.x 0]=true := by
      simp [finiteWordLegal,finiteCodeLegal,factoryNativeWidth]
    cases label with
    | true => simpa [factoryThresholdWord,h0] using hb
    | false =>
      simp only [factoryThresholdWord,if_neg h0,Bool.false_eq_true,if_false]
      rw [hcFiniteWordLegal_append,hcFiniteWordLegal_append,hx,hb]
      rfl

/-- Bound on the same serialized native word, including label X conjugation.
This excludes host generation and initialization/discard charges. -/
theorem factoryThresholdWord_length (h : ℕ) (label : Bool) (A : ℕ) :
    (factoryThresholdWord h label A).length≤51*h+3 := by
  have hb : (cmpBodyWord h A).length≤51*h+1 := by
    by_cases he : A=2^h
    · simp [cmpBodyWord,he]
    · have hp := cmpPrefixWord_length (cmpPairs h (factoryComparatorRefWire h) A)
        (cmpLabelWire h) (factoryNativeFlag h) (factoryNativeScratch h)
      have hh : (cmpPrefixWord (cmpPairs h (factoryComparatorRefWire h) A)
          (cmpLabelWire h) (factoryNativeFlag h) (factoryNativeScratch h)).length≤51*h := by
        simpa only [cmpPairs,List.length_ofFn] using hp
      simpa only [cmpBodyWord,if_neg he] using hh.trans (Nat.le_succ _)
  by_cases h0 : A=0
  · simp [factoryThresholdWord,h0]
  · cases label <;> simp [factoryThresholdWord,h0] <;> omega

theorem factoryComparatorWord_legal (h : ℕ) (A : Bool → ℕ) :
    finiteWordLegal (factoryNativeWidth h) (factoryComparatorWord h A)=true := by
  simp only [factoryComparatorWord,hcFiniteWordLegal_append,factoryThresholdWord_legal,Bool.and_self]

theorem factoryComparatorWord_counts (h : ℕ) (A : Bool → ℕ) :
    QueryCount (finiteCodeCircuit (factoryNativeWidth h) (factoryComparatorWord h A))=0 ∧
      GateCount (finiteCodeCircuit (factoryNativeWidth h) (factoryComparatorWord h A))≤102*h+6 := by
  rw [(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2]
  constructor
  · rfl
  · have h0 := factoryThresholdWord_length h false (A false)
    have h1 := factoryThresholdWord_length h true (A true)
    simp only [factoryComparatorWord,List.length_append]
    omega

/-- Same native comparison acting on every complex source operator; this
includes coherent labels and all reference off-diagonal entries. -/
theorem factoryComparatorWord_conjugation (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A) *
      (factoryNativeSourceFrame h * X * (factoryNativeSourceFrame h)ᴴ) *
      (finiteCodeWordMatrix (factoryNativeWidth h) (factoryComparatorWord h A))ᴴ =
    factoryNativeSourceFrame h *
      (permMatrix (factoryComparator h A) * X * (permMatrix (factoryComparator h A))ᴴ) *
      (factoryNativeSourceFrame h)ᴴ := by
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    congrArg (fun F => F * X * Fᴴ) (factoryComparatorWord_source_intertwine h A hA)

end QuantumAlgorithmResearch.CouplingWarmStart
