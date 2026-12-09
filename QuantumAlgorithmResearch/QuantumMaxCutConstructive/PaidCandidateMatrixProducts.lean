import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Four original fraction products from three physical Gaussian codecs.
Three real parsers, two paid copies and four handoff/multiplication calls run
consecutively. Every input component or copied scalar is consumed exactly once.
The intrinsic multiplication programs actually clear their workspaces. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixProducts
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Gaussian := RedundantCayley.Gaussian
inductive Slot where
 | parse (i : Fin 3) (k : PaidGaussianInput.Slot) | copy (w : Bool) (k : PaidWordCopy.Slot)
 | hand (i : Fin 4) (k : PaidFractionMultiplicationAdditionHandoff.Slot) | multiply (i : Fin 4) (k : PaidFractionMultiplication.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | parse (i : Fin 3) (l : PaidGaussianInput.Label) | copy (w : Bool) (l : PaidWordCopy.Label)
 | hand (i : Fin 4) (l : PaidFractionMultiplicationAdditionHandoff.Label) | multiply (i : Fin 4) (l : PaidFractionMultiplication.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.parse 0 default⟩
abbrev Local := PaidGaussianInput.Local × PaidWordCopy.Local × PaidFractionMultiplicationAdditionHandoff.Local × PaidFractionMultiplication.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev inputSlot (i : Fin 3) : Slot := .parse i PaidGaussianInput.rawSlot
abbrev outputSlot (i : Fin 4) : Slot := .multiply i PaidFractionMultiplication.Slot.output
abbrev mulRaw : PaidFractionMultiplication.Slot := .work (.work .raw)
def values (z plus minus : Gaussian) : Fin 3 → Gaussian | 0 => z | 1 => plus | _ => minus
def fraction (z : Gaussian) (w : Bool) : Frac := if w then z.2 else z.1
def left (z : Gaussian) : Fin 4 → Frac | 0 => z.1 | 1 => z.1 | 2 => z.2 | _ => z.2
def right (plus minus : Gaussian) : Fin 4 → Frac | 0 => plus.1 | 1 => plus.2 | 2 => minus.1 | _ => minus.2
def componentSlot (i : Fin 3) (w : Bool) : Slot := .parse i (if w then PaidGaussianInput.imagSlot else PaidGaussianInput.realSlot)
def leftSlot : Fin 4 → Slot
 | 0 => componentSlot 0 false | 1 => .copy false PaidWordCopy.outputSlot
 | 2 => componentSlot 0 true | _ => .copy true PaidWordCopy.outputSlot
def rightSlot : Fin 4 → Slot
 | 0 => componentSlot 1 false | 1 => componentSlot 1 true
 | 2 => componentSlot 2 false | _ => componentSlot 2 true
def copyCode (w : Bool) (k : PaidWordCopy.Slot) : Slot :=
 if k = PaidWordCopy.sourceSlot then componentSlot 0 w else .copy w k
def handCode (i : Fin 4) : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => leftSlot i | .second => rightSlot i
 | .input => .multiply i mulRaw | k => .hand i k
theorem copyCode_inj (w : Bool) : Function.Injective (copyCode w) := by
 intro a b h; simp only [copyCode] at h; split_ifs at h <;> simp_all [componentSlot]
theorem handCode_inj (i : Fin 4) : Function.Injective (handCode i) := by
 intro a b h
 fin_cases i <;> cases a <;> cases b <;> simp_all [handCode,leftSlot,rightSlot,componentSlot]
def afterParse : Fin 3 → Label | 0 => .parse 1 default | 1 => .parse 2 default | _ => .copy false default
def afterCopy (w : Bool) : Label := if w then .hand 0 default else .copy true default
def afterMultiply : Fin 4 → Label
 | 0 => .hand 1 default | 1 => .hand 2 default | 2 => .hand 3 default | _ => .done
def getParse (v : Local) := v.1
def putParse (v : Local) (w : PaidGaussianInput.Local) : Local := (w,v.2)
def getCopy (v : Local) := v.2.1
def putCopy (v : Local) (w : PaidWordCopy.Local) : Local := (v.1,w,v.2.2)
def getHand (v : Local) := v.2.2.1
def putHand (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getMul (v : Local) := v.2.2.2
def putMul (v : Local) (w : PaidFractionMultiplication.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .parse i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (Slot.parse i) (Label.parse i) (afterParse i) getParse putParse (PaidGaussianInput.program l)
 | .copy w l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode w) (Label.copy w) (afterCopy w) getCopy putCopy (PaidWordCopy.program l)
 | .hand i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handCode i) (Label.hand i) (.multiply i default) getHand putHand (PaidFractionMultiplicationAdditionHandoff.program l)
 | .multiply i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (Slot.multiply i) (Label.multiply i) (afterMultiply i) getMul putMul (PaidFractionMultiplication.program l)
 | .done => .load (fun _ => default) .halt

def state (raw : Fin 3 → Bits) (components : Fin 3 → Bool → Bits) (copies : Bool → Bits)
 (mulInputs outputs : Fin 4 → Bits) : Slot → Bits
 | .parse i k => PaidGaussianInput.state (raw i) [] [] (components i false) (components i true) k
 | .copy w k => if k = PaidWordCopy.outputSlot then copies w else []
 | .hand _ _ => []
 | .multiply i k => Function.update (Function.update (fun _ => []) mulRaw (mulInputs i)) PaidFractionMultiplication.Slot.output (outputs i) k

def parseState (z plus minus : Gaussian) (n : ℕ) : Slot → Bits :=
 state (fun i => if i.val < n then [] else (GaussianCodec.encode (values z plus minus i)).reverse)
  (fun i w => if i.val < n then (RedundantGridTable.encode (fraction (values z plus minus i) w)).reverse else [])
  (fun _ => []) (fun _ => []) (fun _ => [])
def copyState (z plus minus : Gaussian) (n : ℕ) : Slot → Bits :=
 state (fun _ => []) (fun i w => (RedundantGridTable.encode (fraction (values z plus minus i) w)).reverse)
  (fun w => if (if w then 1 else 0) < n then (RedundantGridTable.encode (fraction z w)).reverse else [])
  (fun _ => []) (fun _ => [])
def componentUse : Fin 3 → Bool → ℕ
 | 0, false => 0 | 0,true => 2 | 1,false => 0 | 1,true => 1 | _,false => 2 | _,true => 3
def pending (z plus minus : Gaussian) (n : ℕ) : Fin 3 → Bool → Bits :=
 fun i w => if componentUse i w < n then [] else (RedundantGridTable.encode (fraction (values z plus minus i) w)).reverse
def pendingCopies (z : Gaussian) (n : ℕ) : Bool → Bits :=
 fun w => if (if w then 3 else 1) < n then [] else (RedundantGridTable.encode (fraction z w)).reverse
def completed (z plus minus : Gaussian) (n : ℕ) : Fin 4 → Bits :=
 fun i => if i.val < n then (RedundantGridTable.encode (CandidateMatrixData.part z plus minus i)).reverse else []
def ready (z plus minus : Gaussian) (n : ℕ) : Slot → Bits :=
 state (fun _ => []) (pending z plus minus n) (pendingCopies z n) (fun _ => []) (completed z plus minus n)
def mulInput (z plus minus : Gaussian) (i : Fin 4) : Bits :=
 RedundantGridTable.encode (left z i) ++ RedundantGridTable.encode (right plus minus i)
def handState (z plus minus : Gaussian) (i : Fin 4) : Slot → Bits :=
 state (fun _ => []) (pending z plus minus (i.val+1)) (pendingCopies z (i.val+1))
  (Function.update (fun _ => []) i (mulInput z plus minus i).reverse) (completed z plus minus i.val)
def initial (z plus minus : Gaussian) : Config := ⟨some default,default,parseState z plus minus 0⟩
def finalState (z plus minus : Gaussian) : Slot → Bits := ready z plus minus 4
def productBudget (z plus minus : Gaussian) (i : Fin 4) : ℕ :=
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (left z i)).reverse (RedundantGridTable.encode (right plus minus i)).reverse +
 5000000*(1+(mulInput z plus minus i).length)^3
def budget (z plus minus : Gaussian) : ℕ :=
 PaidGaussianInput.budget z + PaidGaussianInput.budget plus + PaidGaussianInput.budget minus +
 PaidWordCopy.budget (RedundantGridTable.encode z.1) + PaidWordCopy.budget (RedundantGridTable.encode z.2) +
 productBudget z plus minus 0 + productBudget z plus minus 1 +
 productBudget z plus minus 2 + productBudget z plus minus 3 + 1

private theorem lift {K Λ σ : Type} [DecidableEq K] [Inhabited σ]
 (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
 (get : Local → σ) (put : Local → σ → Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
 (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get default,a⟩ ⟨none,default,b⟩ B)
 (hS : ∀ k,S (code k)=a k) (hT : ∀ k,T (code k)=b k)
 (hout : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),default,S⟩ ⟨some ret,put default default,T⟩ B := by
 obtain ⟨ticks,hr,hc⟩ := e
 obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
  hg hp P program hcode default ticks _ _ hr
 have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
 have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S b=T := by
  classical
  funext j
  by_cases hj : ∃ k,code k=j
  · obtain ⟨k,rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ hinj,hT]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j (by simpa using hj)]
    exact (hout j (by simpa using hj)).symm
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem mul_final (x y : Frac) :
 PaidFractionMultiplication.state (PaidFractionMultiplication.operands [] [] [] [] [] [] [] []) [] [] [] (RedundantGridTable.encode (mul x y)).reverse =
 Function.update (fun _ => []) PaidFractionMultiplication.Slot.output (RedundantGridTable.encode (mul x y)).reverse := by
 funext k
 cases k with
 | arg i => fin_cases i <;> simp [PaidFractionMultiplication.state,PaidFractionMultiplication.operands]
 | output => simp [PaidFractionMultiplication.state]
 | work k =>
   cases k with
   | work k => cases k <;> simp [PaidFractionMultiplication.state]
   | _ => simp [PaidFractionMultiplication.state]
theorem initial_state (z plus minus : Gaussian) :
 (initial z plus minus).stk =
 Function.update (Function.update (Function.update (fun _ => []) (inputSlot 0) (GaussianCodec.encode z).reverse)
  (inputSlot 1) (GaussianCodec.encode plus).reverse) (inputSlot 2) (GaussianCodec.encode minus).reverse := by
 funext j
 cases j with
 | parse i k => fin_cases i <;> cases k <;> simp [initial,parseState,state,values,inputSlot,PaidGaussianInput.state]
 | copy w k => simp [initial,parseState,state,inputSlot]
 | hand i k => simp [initial,parseState,state,inputSlot]
 | multiply i k => simp [initial,parseState,state,inputSlot]

private theorem parse_exec (z plus minus : Gaussian) (i : Fin 3) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse i default),default,parseState z plus minus i.val⟩
 ⟨some (afterParse i),default,parseState z plus minus (i.val+1)⟩ (PaidGaussianInput.budget (values z plus minus i)) := by
 have e := lift (Slot.parse i) (fun _ _ h => (Slot.parse.inj h).2) (Label.parse i) (afterParse i)
  getParse putParse (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidGaussianInput.program (fun _ => rfl)
  (parseState z plus minus i.val) (parseState z plus minus (i.val+1)) _ _ default _
  (PaidGaussianInput.source_exec (values z plus minus i))
  (by intro k; fin_cases i <;> cases k <;> rfl)
  (by intro k; fin_cases i <;> cases k <;> rfl)
  (by
    intro j hj
    cases j with
    | parse a k => fin_cases i <;> fin_cases a <;> first | exact (hj k rfl).elim | rfl
    | _ => rfl)
 have hput : putParse (default : Local) default = default := rfl
 simpa only [hput] using e

private theorem parsed_copy (z plus minus : Gaussian) : parseState z plus minus 3=copyState z plus minus 0 := by
 funext j
 cases j with
 | parse i k => fin_cases i <;> cases k <;> rfl
 | copy w k => cases w <;> rfl
 | _ => rfl

private theorem copy_exec (z plus minus : Gaussian) (w : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy w default),default,copyState z plus minus (if w then 1 else 0)⟩
 ⟨some (afterCopy w),default,copyState z plus minus (if w then 2 else 1)⟩
 (PaidWordCopy.budget (RedundantGridTable.encode (fraction z w))) := by
 have e := lift (copyCode w) (copyCode_inj w) (Label.copy w) (afterCopy w)
  getCopy putCopy (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidWordCopy.program (fun _ => rfl)
  (copyState z plus minus (if w then 1 else 0)) (copyState z plus minus (if w then 2 else 1))
  _ _ default _ (PaidWordCopy.source_exec (RedundantGridTable.encode (fraction z w)))
  (by intro k; cases w <;> cases k <;> rfl)
  (by intro k; cases w <;> cases k <;> rfl)
  (by
    intro j hj
    cases j with
    | parse i k => rfl
    | copy a k =>
      cases w <;> cases a <;> cases k <;>
        first | exact (hj PaidWordCopy.outputSlot rfl).elim | rfl
    | _ => rfl)
 have hput : putCopy (default : Local) default = default := rfl
 simpa only [hput] using e

private theorem copied_ready (z plus minus : Gaussian) : copyState z plus minus 2=ready z plus minus 0 := by
 funext j
 cases j with
 | parse i k => fin_cases i <;> cases k <;> rfl
 | copy w k => cases w <;> rfl
 | _ => rfl

private theorem hand_exec (z plus minus : Gaussian) (i : Fin 4) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand i default),default,ready z plus minus i.val⟩
 ⟨some (.multiply i default),default,handState z plus minus i⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (left z i)).reverse (RedundantGridTable.encode (right plus minus i)).reverse) := by
 have eh := PaidFractionMultiplicationAdditionHandoff.source_exec (RedundantGridTable.encode (left z i)).reverse (RedundantGridTable.encode (right plus minus i)).reverse
 simp only [← List.reverse_append] at eh
 have e := lift (handCode i) (handCode_inj i) (Label.hand i) (.multiply i default)
  getHand putHand (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl)
  (ready z plus minus i.val) (handState z plus minus i) _ _ default _ eh
  (by intro k; fin_cases i <;> cases k <;> rfl)
  (by intro k; fin_cases i <;> cases k <;> rfl)
  (by
    intro j hj
    cases j with
    | parse a k =>
      fin_cases i <;> fin_cases a <;> cases k <;>
       first | exact (hj .first rfl).elim | exact (hj .second rfl).elim | rfl
    | copy w k =>
      fin_cases i <;> cases w <;> cases k <;>
       first | exact (hj .first rfl).elim | exact (hj .second rfl).elim | rfl
    | hand a k => rfl
    | multiply a k =>
      by_cases ha : a=i
      · subst a
        by_cases hk : k=mulRaw
        · subst k; exact (hj .input rfl).elim
        · by_cases ho : k=PaidFractionMultiplication.Slot.output
          · subst k; rfl
          · simp only [handState,ready,state,Function.update_of_ne ho,Function.update_of_ne hk]
      · simp [handState,ready,state,ha])
 have hput : putHand (default : Local) default = default := rfl
 simpa only [hput,mulInput] using e

private theorem multiply_exec (z plus minus : Gaussian) (i : Fin 4) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.multiply i default),default,handState z plus minus i⟩
 ⟨some (afterMultiply i),default,ready z plus minus (i.val+1)⟩
 (5000000*(1+(mulInput z plus minus i).length)^3) := by
 let x := left z i
 let y := right plus minus i
 have em := PaidFractionMultiplication.source_exec x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
 have hei : PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 =
  mulInput z plus minus i := by
   simp [PaidFractionMultiplication.input,mulInput,x,y,RedundantGridTable.encode,List.append_assoc]
 have heo : PaidFractionMultiplication.output x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 =
  RedundantGridTable.encode (CandidateMatrixData.part z plus minus i) := by
   have h := PaidFractionMultiplication.output_encode_mul x y
   have hp : mul x y=CandidateMatrixData.part z plus minus i := by
    fin_cases i <;> rfl
   exact h.trans (congrArg RedundantGridTable.encode hp)
 rw [hei,heo] at em
 have hf : PaidFractionMultiplication.state (PaidFractionMultiplication.operands [] [] [] [] [] [] [] []) [] [] []
   (RedundantGridTable.encode (CandidateMatrixData.part z plus minus i)).reverse =
   Function.update (fun _ => []) PaidFractionMultiplication.Slot.output (RedundantGridTable.encode (CandidateMatrixData.part z plus minus i)).reverse := by
   have h := mul_final x y
   have hp : mul x y=CandidateMatrixData.part z plus minus i := by fin_cases i <;> rfl
   simpa only [hp] using h
 rw [hf] at em
 have e := lift (Slot.multiply i) (fun _ _ h => (Slot.multiply.inj h).2) (Label.multiply i) (afterMultiply i)
  getMul putMul (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplication.program (fun _ => rfl)
  (handState z plus minus i) (ready z plus minus (i.val+1)) _ _ default _ em
  (by
    intro k
    change Function.update (Function.update (fun _ => []) mulRaw
      (Function.update (fun _ => []) i (mulInput z plus minus i).reverse i)) PaidFractionMultiplication.Slot.output
      (completed z plus minus i.val i) k = _
    simp only [Function.update_self,completed,Nat.lt_irrefl,if_false]
    by_cases ho : k=PaidFractionMultiplication.Slot.output
    · subst k; rfl
    · rw [Function.update_of_ne ho])
  (by
    intro k
    change Function.update (Function.update (fun _ => []) mulRaw []) PaidFractionMultiplication.Slot.output
      (completed z plus minus (i.val+1) i) k = _
    simp [completed])
  (by
    intro j hj
    cases j with
    | parse a k => rfl
    | copy w k => rfl
    | hand a k => rfl
    | multiply a k =>
      fin_cases i <;> fin_cases a <;>
       first | exact (hj k rfl).elim | rfl)
 have hput : putMul (default : Local) default = default := rfl
 simpa only [hput] using e


private theorem product_exec (z plus minus : Gaussian) (i : Fin 4) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand i default),default,ready z plus minus i.val⟩
 ⟨some (afterMultiply i),default,ready z plus minus (i.val+1)⟩ (productBudget z plus minus i) := by
 simpa only [productBudget] using (hand_exec z plus minus i).trans (multiply_exec z plus minus i)

theorem source_exec (z plus minus : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z plus minus) ⟨none,default,finalState z plus minus⟩ (budget z plus minus) := by
 have ep := ((parse_exec z plus minus 0).trans (parse_exec z plus minus 1)).trans (parse_exec z plus minus 2)
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some default,default,parseState z plus minus 0⟩
  ⟨some (.copy false default),default,parseState z plus minus 3⟩
  (PaidGaussianInput.budget z+PaidGaussianInput.budget plus+PaidGaussianInput.budget minus) at ep
 rw [parsed_copy] at ep
 have ec := (copy_exec z plus minus false).trans (copy_exec z plus minus true)
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy false default),default,copyState z plus minus 0⟩
  ⟨some (.hand 0 default),default,copyState z plus minus 2⟩
  (PaidWordCopy.budget (RedundantGridTable.encode z.1)+PaidWordCopy.budget (RedundantGridTable.encode z.2)) at ec
 rw [copied_ready] at ec
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState z plus minus⟩
  ⟨none,default,finalState z plus minus⟩ 1 := ⟨1,rfl,le_rfl⟩
 have e := ((((((ep.trans ec).trans (product_exec z plus minus 0)).trans
  (product_exec z plus minus 1)).trans (product_exec z plus minus 2)).trans (product_exec z plus minus 3)).trans ed)
 simpa only [initial,budget,Nat.add_assoc] using e

theorem output (z plus minus : Gaussian) (i : Fin 4) :
 finalState z plus minus (outputSlot i) =
 (RedundantGridTable.encode (CandidateMatrixData.part z plus minus i)).reverse := by
 change Function.update (Function.update (fun _ => []) mulRaw []) PaidFractionMultiplication.Slot.output (completed z plus minus 4 i) PaidFractionMultiplication.Slot.output = _
 simp [completed,i.isLt]

theorem finalState_clean (z plus minus : Gaussian) :
 finalState z plus minus = fun j => match j with
 | .multiply i .output => (RedundantGridTable.encode (CandidateMatrixData.part z plus minus i)).reverse
 | _ => [] := by
 funext j
 cases j with
 | parse i k => fin_cases i <;> cases k <;> rfl
 | copy w k => cases w <;> cases k <;> rfl
 | hand i k => rfl
 | multiply i k =>
   have hi := i.isLt
   cases k with
   | arg a => simp [finalState,ready,state,completed,hi]
   | output => exact output z plus minus i
   | work k => simp [finalState,ready,state,completed,hi]

def sizeBudget (b : ℕ) : ℕ :=
 30000*(16*b+25)^2+600*(8*b+13)^2+20000000*(16*b+25)^3+1

private theorem parse_budget {b : ℕ} {z : Gaussian} (hz : RedundantCayley.PairBound b z) :
 PaidGaussianInput.budget z ≤ 10000*(16*b+25)^2 := by
 unfold PaidGaussianInput.budget PaidGaussianInput.budgetCoefficient PaidGaussianInput.input
 apply Nat.mul_le_mul_left
 apply Nat.pow_le_pow_left
 have h := GaussianCodec.encode_length hz
 omega
private theorem left_bound {b : ℕ} {z : Gaussian} (hz : RedundantCayley.PairBound b z) (i : Fin 4) :
 Bound b (left z i) := by fin_cases i <;> first | exact hz.1 | exact hz.2
private theorem right_bound {b : ℕ} {plus minus : Gaussian}
 (hp : RedundantCayley.PairBound b plus) (hm : RedundantCayley.PairBound b minus) (i : Fin 4) :
 Bound b (right plus minus i) := by fin_cases i <;> first | exact hp.1 | exact hp.2 | exact hm.1 | exact hm.2
private theorem product_budget {b : ℕ} {z plus minus : Gaussian}
 (hz : RedundantCayley.PairBound b z) (hp : RedundantCayley.PairBound b plus) (hm : RedundantCayley.PairBound b minus)
 (i : Fin 4) :
 productBudget z plus minus i ≤ 100*(8*b+13)^2+5000000*(16*b+25)^3 := by
 have hl := RedundantGridTable.encode_length (left_bound hz i)
 have hr := RedundantGridTable.encode_length (right_bound hp hm i)
 have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=8*b+12)
  (RedundantGridTable.encode (left z i)).reverse (RedundantGridTable.encode (right plus minus i)).reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 rw [show 1+(8*b+12)=8*b+13 by omega] at hh
 have hmul : 5000000*(1+(mulInput z plus minus i).length)^3 ≤ 5000000*(16*b+25)^3 := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [mulInput,List.length_append]
  omega
 exact Nat.add_le_add hh hmul

theorem budget_bound {b : ℕ} {z plus minus : Gaussian}
 (hz : RedundantCayley.PairBound b z) (hp : RedundantCayley.PairBound b plus) (hm : RedundantCayley.PairBound b minus) :
 budget z plus minus ≤ sizeBudget b := by
 have hz' := parse_budget hz
 have hp' := parse_budget hp
 have hm' := parse_budget hm
 have hx := RedundantGridTable.encode_length hz.1
 have hy := RedundantGridTable.encode_length hz.2
 have hwx : PaidWordCopy.budget (RedundantGridTable.encode z.1) ≤ 100*(8*b+13)^2 :=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
 have hwy : PaidWordCopy.budget (RedundantGridTable.encode z.2) ≤ 100*(8*b+13)^2 :=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
 have h0 := product_budget hz hp hm 0
 have h1 := product_budget hz hp hm 1
 have h2 := product_budget hz hp hm 2
 have h3 := product_budget hz hp hm 3
 unfold budget sizeBudget
 omega

theorem sizeBudget_cubic (b : ℕ) : sizeBudget b ≤ 10000000000000*(1+b)^3 := by
 unfold sizeBudget
 nlinarith only [Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixProducts
