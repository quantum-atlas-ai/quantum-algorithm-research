import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorTripleInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The sole original count and twelve vector fields are physically separated.
The count parser retains its actual reversed codec, its singleton parity is
popped and reset, and its actual reversed tail feeds the fixed vector parser.
No count copy, split suffix, fraction bank, header, or run is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCountVectorInput
inductive Slot where
 | front (k : PaidPellPrecisionParity.Slot) | vector (k : PaidVectorTripleInput.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidPellPrecisionParity.Label) | discard | vector (l : PaidVectorTripleInput.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidPellPrecisionParity.Local × PaidVectorTripleInput.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .front PaidPellPrecisionParity.rawSlot
abbrev countSlot : Slot := .front PaidPellPrecisionParity.precisionSlot
abbrev coordinateSlot (i : Fin 3) : Slot := .vector (PaidVectorTripleInput.coordinateSlot i)
abbrev bankSlot := coordinateSlot

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getVector (v : Local) := v.2
def putVector (v : Local) (w : PaidVectorTripleInput.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def vectorCode : PaidVectorTripleInput.Slot→Slot
 | .raw=>.front PaidPellPrecisionParity.tailSlot | k=>.vector k

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front .discard getFront putFront (PaidPellPrecisionParity.program l)
 | .discard=>.pop (.front .parity) putIO (.load (fun v=>putIO v default) (.goto (fun _=>.vector default)))
 | .vector l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt vectorCode Label.vector .done getVector putVector (PaidVectorTripleInput.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 count : Bits
 parity : Bits
 tail : Bits
 coordinates : Fin 3→Bits

def empty : Store:=⟨[],[],[],[],fun _=>[]⟩
def state (X : Store) : Slot→Bits
 | .front k=>PaidPellPrecisionParity.state X.raw [] [] X.count X.parity X.tail k
 | .vector k=>PaidVectorTripleInput.state [] [] [] X.coordinates k

def input (j : ℕ) (x : VectorNormRadiusData.Vec) := natBits j++VectorNormRadiusData.encode x
def initial (j : ℕ) (x : VectorNormRadiusData.Vec) : Config:=TM2.init rawSlot (input j x).reverse
def finalState (j : ℕ) (x : VectorNormRadiusData.Vec) : Slot→Bits:=state
 {empty with count:=(natBits j).reverse,coordinates:=fun i=>(RedundantGridTable.encode (x i)).reverse}
def budgetCoefficient : ℕ:=30000
def budget (j : ℕ) (x : VectorNormRadiusData.Vec) := budgetCoefficient*(1+(input j x).length)^2

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc



private theorem vectorCode_inj : Function.Injective vectorCode := by
 intro a b h;cases a <;> cases b <;> simp_all [vectorCode]
def fronted (j : ℕ) (x : VectorNormRadiusData.Vec) : Store:=
 {empty with count:=(natBits j).reverse,parity:=[decide (Even j)],tail:=(VectorNormRadiusData.encode x).reverse}

theorem front_call (j : ℕ) (x : VectorNormRadiusData.Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial j x) ⟨some .discard,default,state (fronted j x)⟩
 (PaidPellPrecisionParity.budget j (VectorNormRadiusData.encode x)) := by
 refine lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front .discard getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  default (initial j x).stk (state (fronted j x))
  (PaidPellPrecisionParity.initial j (VectorNormRadiusData.encode x)).stk
  (PaidPellPrecisionParity.finalState j (VectorNormRadiusData.encode x)) default default _
  (PaidPellPrecisionParity.source_exec j (VectorNormRadiusData.encode x)) ?_ ?_ ?_
 · intro k;by_cases h:k=PaidPellPrecisionParity.rawSlot
   · subst k;simp [initial,TM2.init,rawSlot,input,PaidPellPrecisionParity.initial,PaidPellPrecisionParity.input]
   · simp [initial,TM2.init,rawSlot,PaidPellPrecisionParity.initial,h]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | front k=>exact (hk k rfl).elim
   | vector k=>cases k <;> rfl

theorem discard_call (X : Store) (b : Bool) (h:X.parity=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .discard,default,state X⟩
  ⟨some (.vector default),default,state {X with parity:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,h,PaidPellPrecisionParity.state]
   constructor
   · rfl
   · funext j;cases j with | front k=>cases k <;> simp [state,PaidPellPrecisionParity.state] | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h,PaidPellPrecisionParity.state]

theorem vector_call (count : Bits) (x : VectorNormRadiusData.Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.vector default),default,state {empty with count:=count,tail:=(VectorNormRadiusData.encode x).reverse}⟩
  ⟨some .done,default,state {empty with count:=count,coordinates:=fun i=>(RedundantGridTable.encode (x i)).reverse}⟩
  (PaidVectorTripleInput.budget x) := by
 refine lift vectorCode vectorCode_inj Label.vector .done getVector putVector
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidVectorTripleInput.program (fun _=>rfl)
  default _ _ (PaidVectorTripleInput.initial x).stk (PaidVectorTripleInput.finalState x) default default _
  (PaidVectorTripleInput.source_exec x) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro j hj;cases j with
   | front k=>cases k with
     | tail=>exact (hj .raw rfl).elim
     | _=>rfl
   | vector k=>cases k with
     | raw=>rfl
     | reader=>exact (hj .reader rfl).elim
     | markers=>exact (hj .markers rfl).elim
     | payload=>exact (hj .payload rfl).elim
     | value=>exact (hj .value rfl).elim
     | temporary=>exact (hj .temporary rfl).elim
     | coordinate i=>exact (hj (.coordinate i) rfl).elim

theorem source_exec (j : ℕ) (x : VectorNormRadiusData.Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial j x) ⟨none,default,finalState j x⟩ (budget j x) := by
 let X0:=fronted j x
 have e0:=front_call j x
 have e1:=discard_call X0 (decide (Even j)) rfl
 have e2:=vector_call (natBits j).reverse x
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState j x⟩
  ⟨none,default,finalState j x⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((e0.trans e1).trans e2).trans ed
 apply ee.mono
 let N:=(input j x).length
 let P:=(1+N)^2
 have hf:=PaidPellPrecisionParity.budget_bound j (VectorNormRadiusData.encode x)
 have ht:(VectorNormRadiusData.encode x).length ≤ N:=by
  simp only [N,input,List.length_append];omega
 have hV:PaidVectorTripleInput.budget x ≤ 20000*P := by
  unfold PaidVectorTripleInput.budget PaidVectorTripleInput.budgetCoefficient PaidVectorTripleInput.input
  exact Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 change PaidPellPrecisionParity.budget j (VectorNormRadiusData.encode x) ≤ 1000*P at hf
 change PaidPellPrecisionParity.budget j (VectorNormRadiusData.encode x)+20+PaidVectorTripleInput.budget x+1 ≤ 30000*P
 have hP:1 ≤ P:=Nat.one_le_pow 2 _ (by omega)
 omega

theorem initial_state (j : ℕ) (x : VectorNormRadiusData.Vec) :
 (initial j x).stk=Function.update (fun _=>[]) rawSlot (input j x).reverse:=rfl

theorem count_output (j : ℕ) (x : VectorNormRadiusData.Vec) : finalState j x countSlot=(natBits j).reverse:=rfl

theorem coordinate_output (j : ℕ) (x : VectorNormRadiusData.Vec) (i : Fin 3) :
 finalState j x (coordinateSlot i)=(RedundantGridTable.encode (x i)).reverse:=rfl

theorem finalState_eq_updates (j : ℕ) (x : VectorNormRadiusData.Vec) : finalState j x=
 Function.update (Function.update (Function.update (Function.update (fun _=>[]) countSlot (natBits j).reverse)
  (coordinateSlot 0) (RedundantGridTable.encode (x 0)).reverse)
  (coordinateSlot 1) (RedundantGridTable.encode (x 1)).reverse)
  (coordinateSlot 2) (RedundantGridTable.encode (x 2)).reverse := by
 funext k;cases k with
 | front k=>cases k <;> simp [finalState,state,empty,countSlot,coordinateSlot,PaidPellPrecisionParity.state,
    PaidPellPrecisionParity.precisionSlot,PaidVectorTripleInput.coordinateSlot]
 | vector k=>cases k with
   | coordinate i=>fin_cases i <;> simp [finalState,state,countSlot,coordinateSlot,PaidVectorTripleInput.state,
      PaidPellPrecisionParity.precisionSlot,PaidVectorTripleInput.coordinateSlot]
   | _=>simp [finalState,state,countSlot,coordinateSlot,PaidVectorTripleInput.state,
      PaidPellPrecisionParity.precisionSlot,PaidVectorTripleInput.coordinateSlot]

theorem outside (j : ℕ) (x : VectorNormRadiusData.Vec) (k : Slot)
 (hj:k≠countSlot) (hx:∀i,k≠coordinateSlot i) : finalState j x k=[] := by
 rw [finalState_eq_updates]
 simp [hj,hx]

theorem budget_bound (j : ℕ) (x : VectorNormRadiusData.Vec) :
 budget j x ≤ 30000*(1+(input j x).length)^2:=le_rfl
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCountVectorInput
