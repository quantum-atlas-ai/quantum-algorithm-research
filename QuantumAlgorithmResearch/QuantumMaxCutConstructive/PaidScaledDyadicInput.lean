import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physically separate an original count and two original fraction codecs.
The count is retained by the real precision parser; its singleton parity bit
is popped and cleared. The actual untouched reversed suffix then feeds the
original eight-field Gaussian parser, with every binary byproduct drained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicInput
inductive Slot where
 | front (j : PaidPellPrecisionParity.Slot) | gaussian (j : PaidGaussianInput.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidPellPrecisionParity.Label) | discard | gaussian (l : PaidGaussianInput.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidPellPrecisionParity.Local × PaidGaussianInput.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .front PaidPellPrecisionParity.rawSlot
abbrev countSlot : Slot := .front PaidPellPrecisionParity.precisionSlot
abbrev qSlot : Slot := .gaussian PaidGaussianInput.realSlot
abbrev scaleSlot : Slot := .gaussian PaidGaussianInput.imagSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getGaussian (v : Local) := v.2
def putGaussian (v : Local) (w : PaidGaussianInput.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def gaussianCode : PaidGaussianInput.Slot→Slot
 | .raw=>.front PaidPellPrecisionParity.tailSlot | j=>.gaussian j

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front .discard getFront putFront (PaidPellPrecisionParity.program l)
 | .discard=>.pop (.front .parity) putIO (.load (fun v=>putIO v default) (.goto (fun _=>.gaussian default)))
 | .gaussian l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt gaussianCode Label.gaussian .done getGaussian putGaussian (PaidGaussianInput.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 count : Bits
 parity : Bits
 tail : Bits
 fraction : Bits
 scale : Bits

def empty : Store:=⟨[],[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>PaidPellPrecisionParity.state X.raw [] [] X.count X.parity X.tail j
 | .gaussian j=>PaidGaussianInput.state [] [] [] X.fraction X.scale j

def input (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode S)
def initial (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config:=TM2.init rawSlot (input j q S).reverse

def finalState (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits:=state
 {empty with count:=(natBits j).reverse,fraction:=(RedundantGridTable.encode q).reverse,scale:=(RedundantGridTable.encode S).reverse}
def budgetCoefficient : ℕ:=20000
def budget (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := budgetCoefficient*(1+(input j q S).length)^2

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


private theorem gaussianCode_inj : Function.Injective gaussianCode := by
 intro a b h;cases a <;> cases b <;> simp_all [gaussianCode]

def fronted (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Store:=
 {empty with count:=(natBits j).reverse,parity:=[decide (Even j)],tail:=(GaussianCodec.encode (q,S)).reverse}

theorem front_call (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial j q S) ⟨some .discard,default,state (fronted j q S)⟩
 (PaidPellPrecisionParity.budget j (GaussianCodec.encode (q,S))) := by
 refine lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front .discard getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  default (initial j q S).stk (state (fronted j q S))
  (PaidPellPrecisionParity.initial j (GaussianCodec.encode (q,S))).stk
  (PaidPellPrecisionParity.finalState j (GaussianCodec.encode (q,S))) default default _
  (PaidPellPrecisionParity.source_exec j (GaussianCodec.encode (q,S))) ?_ ?_ ?_
 · intro k;by_cases h:k=PaidPellPrecisionParity.rawSlot
   · subst k;simp [initial,TM2.init,rawSlot,input,PaidPellPrecisionParity.initial,PaidPellPrecisionParity.input,GaussianCodec.encode]
   · simp [initial,TM2.init,rawSlot,PaidPellPrecisionParity.initial,h]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | front k=>exact (hk k rfl).elim
   | gaussian k=>cases k <;> rfl

theorem discard_call (X : Store) (b : Bool) (h:X.parity=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .discard,default,state X⟩
  ⟨some (.gaussian default),default,state {X with parity:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,h,PaidPellPrecisionParity.state]
   constructor
   · rfl
   · funext j;cases j with | front k=>cases k <;> simp [state,PaidPellPrecisionParity.state] | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h,PaidPellPrecisionParity.state]

theorem gaussian_call (count : Bits) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.gaussian default),default,state {empty with count:=count,tail:=(GaussianCodec.encode (q,S)).reverse}⟩
  ⟨some .done,default,state {empty with count:=count,fraction:=(RedundantGridTable.encode q).reverse,scale:=(RedundantGridTable.encode S).reverse}⟩
  (PaidGaussianInput.budget (q,S)) := by
 refine lift gaussianCode gaussianCode_inj Label.gaussian .done getGaussian putGaussian
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  default _ _ (PaidGaussianInput.initial (q,S)).stk (PaidGaussianInput.finalState (q,S)) default default _
  (PaidGaussianInput.source_exec (q,S)) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro j hj;cases j with
   | front k=>cases k with
     | tail=>exact (hj .raw rfl).elim
     | _=>rfl
   | gaussian k=>cases k with
     | raw=>rfl
     | reader=>exact (hj .reader rfl).elim
     | markers=>exact (hj .markers rfl).elim
     | payload=>exact (hj .payload rfl).elim
     | value=>exact (hj .value rfl).elim
     | temporary=>exact (hj .temporary rfl).elim
     | real=>exact (hj .real rfl).elim
     | imag=>exact (hj .imag rfl).elim

theorem source_exec (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial j q S) ⟨none,default,finalState j q S⟩ (budget j q S) := by
 let X0:=fronted j q S
 let X1:Store:={X0 with parity:=[]}
 have e0:=front_call j q S
 have e1:=discard_call X0 (decide (Even j)) rfl
 have e2:=gaussian_call (natBits j).reverse q S
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState j q S⟩
  ⟨none,default,finalState j q S⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((e0.trans e1).trans e2).trans ed
 apply ee.mono
 let N:=(input j q S).length
 let P:=(1+N)^2
 have hf:=PaidPellPrecisionParity.budget_bound j (GaussianCodec.encode (q,S))
 have ht:(GaussianCodec.encode (q,S)).length ≤ N:=by
  simp only [N,input,GaussianCodec.encode,List.length_append];omega
 have hG:PaidGaussianInput.budget (q,S) ≤ 10000*P := by
  unfold PaidGaussianInput.budget PaidGaussianInput.budgetCoefficient PaidGaussianInput.input
  exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 change PaidPellPrecisionParity.budget j (GaussianCodec.encode (q,S)) ≤ 1000*P at hf
 change PaidPellPrecisionParity.budget j (GaussianCodec.encode (q,S))+20+PaidGaussianInput.budget (q,S)+1 ≤ 20000*P
 have hP:1 ≤ P:=Nat.one_le_pow 2 _ (by omega)
 omega

theorem initial_state (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (initial j q S).stk=Function.update (fun _=>[]) rawSlot (input j q S).reverse:=rfl

theorem count_output (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState j q S countSlot=(natBits j).reverse:=rfl

theorem q_output (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState j q S qSlot=(RedundantGridTable.encode q).reverse:=rfl

theorem scale_output (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState j q S scaleSlot=(RedundantGridTable.encode S).reverse:=rfl

theorem finalState_eq_updates (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState j q S=
 Function.update (Function.update (Function.update (fun _=>[]) countSlot (natBits j).reverse)
  qSlot (RedundantGridTable.encode q).reverse) scaleSlot (RedundantGridTable.encode S).reverse := by
 funext k;cases k with
 | front k=>cases k <;> simp [finalState,state,empty,countSlot,qSlot,scaleSlot,PaidPellPrecisionParity.state,
    PaidPellPrecisionParity.precisionSlot,PaidGaussianInput.realSlot,PaidGaussianInput.imagSlot]
 | gaussian k=>cases k <;> simp [finalState,state,countSlot,qSlot,scaleSlot,PaidGaussianInput.state,
    PaidPellPrecisionParity.precisionSlot,PaidGaussianInput.realSlot,PaidGaussianInput.imagSlot]

theorem outside (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : Slot)
 (hj:k≠countSlot) (hq:k≠qSlot) (hS:k≠scaleSlot) : finalState j q S k=[] := by
 rw [finalState_eq_updates]
 simp [hj,hq,hS]

theorem budget_bound (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 budget j q S ≤ 20000*(1+(input j q S).length)^2:=le_rfl
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicInput
