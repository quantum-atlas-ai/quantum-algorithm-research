import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physically parse the original address triple and drain both discarded
fields. The already reversed third field is the output bank itself. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAddressProjection
abbrev Slot := PaidNaturalTripleInput.Slot
inductive Label where
 | front (l : PaidNaturalTripleInput.Label) | drain (second : Bool) (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidNaturalTripleInput.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := PaidNaturalTripleInput.rawSlot
abbrev outputSlot : Slot := PaidNaturalTripleInput.fieldSlot 2
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,w)
def drainSlot (second : Bool) : Slot := .field (if second then 1 else 0)
def afterDrain (second : Bool) : Label := if second then .done else .drain true 0
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.front (.drain false 0) id (fun _ w=>w) (PaidNaturalTripleInput.program l)
 | .drain second l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>drainSlot second) (Label.drain second) (afterDrain second)
   getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done=>.load (fun _=>default) .halt
abbrev input := PaidNaturalTripleInput.input
def initial (q c m : ℕ) : Config := TM2.init rawSlot (input q c m).reverse
def finalState (m : ℕ) : Slot→Bits := Function.update (fun _=>[]) outputSlot (natBits m).reverse
def drainFee (bits : Bits) := bits.length^2+3*bits.length+3
def budget (q c m : ℕ) := PaidNaturalTripleInput.budget q c m+
 drainFee (natBits q).reverse+drainFee (natBits c).reverse+1
private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem front_call (q c m : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q c m)
  ⟨some (.drain false 0),default,PaidNaturalTripleInput.finalState q c m⟩
  (PaidNaturalTripleInput.budget q c m) := by
 exact lift id (fun _ _ h=>h) Label.front (.drain false 0) id (fun _ w=>w)
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidNaturalTripleInput.program (fun _=>rfl)
  default (PaidNaturalTripleInput.initial q c m).stk (PaidNaturalTripleInput.finalState q c m)
  (PaidNaturalTripleInput.initial q c m).stk (PaidNaturalTripleInput.finalState q c m)
  default default _ (PaidNaturalTripleInput.source_exec q c m)
  (fun _=>rfl) (fun _=>rfl) (fun j hj=>(hj j rfl).elim)

private theorem drain_call (second : Bool) (X : Slot→Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain second 0),default,X⟩
  ⟨some (afterDrain second),default,Function.update X (drainSlot second) []⟩
  (drainFee (X (drainSlot second))) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (X (drainSlot second)) (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (X (drainSlot second)) (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
 refine lift (fun _ : Fin 1=>drainSlot second) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain second) (afterDrain second) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default X (Function.update X (drainSlot second) [])
  (fun _=>X (drainSlot second)) (fun _=>[]) 0 none _
  ⟨(X (drainSlot second)).length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;rfl
 · intro j;fin_cases j;simp
 · intro j hj;simp [Function.update_of_ne (Ne.symm (hj 0))]

theorem source_exec (q c m : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q c m) ⟨none,default,finalState m⟩ (budget q c m) := by
 let X:=PaidNaturalTripleInput.finalState q c m
 let Y:=Function.update X (drainSlot false) []
 let Z:=Function.update Y (drainSlot true) []
 have e0:=front_call q c m
 have e1:=drain_call false X
 have e2:=drain_call true Y
 have hf:Z=finalState m:=by
  funext j;cases j with
  | field i=>fin_cases i <;> simp [Z,Y,X,drainSlot,finalState,outputSlot,PaidNaturalTripleInput.fieldSlot,
    PaidNaturalTripleInput.finalState,PaidNaturalTripleInput.state,PaidNaturalTripleInput.words]
  | _=>simp [Z,Y,X,drainSlot,finalState,outputSlot,PaidNaturalTripleInput.fieldSlot,
    PaidNaturalTripleInput.finalState,PaidNaturalTripleInput.state]
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,Z⟩ ⟨none,default,Z⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((e0.trans e1).trans e2).trans ed
 rw [hf] at ee
 simpa [budget, X, Y, drainSlot, PaidNaturalTripleInput.finalState,
  PaidNaturalTripleInput.state, PaidNaturalTripleInput.words, Function.update] using ee

theorem output (m : ℕ) : finalState m outputSlot=(natBits m).reverse:=by simp [finalState]
theorem budget_bound (q c m : ℕ) : budget q c m≤3000*(1+(input q c m).length)^2 := by
 let N:=(input q c m).length
 have ht:=PaidNaturalTripleInput.budget_bound q c m
 change PaidNaturalTripleInput.budget q c m≤2000*(1+N)^2 at ht
 have hq:(natBits q).length≤N:=by simp only [N,input,PaidNaturalTripleInput.input,List.length_append];omega
 have hc:(natBits c).length≤N:=by simp only [N,input,PaidNaturalTripleInput.input,List.length_append];omega
 have hq2:=Nat.pow_le_pow_left hq 2
 have hc2:=Nat.pow_le_pow_left hc 2
 unfold budget drainFee
 simp only [List.length_reverse]
 change PaidNaturalTripleInput.budget q c m+((natBits q).length^2+3*(natBits q).length+3)+
  ((natBits c).length^2+3*(natBits c).length+3)+1≤3000*(1+N)^2
 nlinarith only [ht,hq,hc,hq2,hc2,Nat.zero_le N]

theorem raw_projection :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ q c m : ℕ,
 Runs M (input q c m) (natBits m) (coef*(1+(input q c m).length)^2)
  (coef*(1+(input q c m).length)^2) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨states,3002*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro q c m
 obtain ⟨ticks,hr,hclock⟩:=source_exec q c m
 have h:=hM (input q c m) (natBits m) ticks default hr
 have hb:=budget_bound q c m
 have ho:(natBits m).length≤(input q c m).length:=by simp only [input,PaidNaturalTripleInput.input,List.length_append];omega
 have ho2:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input q c m).reverse)≤budget q c m at hclock
 have hf:(1+(input q c m).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
  (TM2.init rawSlot (input q c m).reverse)+(1+(natBits m).length)^2≤3002*(1+(input q c m).length)^2:=by omega
 have he:C*(3002*(1+(input q c m).length)^2)=3002*C*(1+(input q c m).length)^2:=by ring
 exact runs_mono h ((Nat.mul_le_mul_left C hf).trans_eq he) ((Nat.mul_le_mul_left C hf).trans_eq he)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAddressProjection
