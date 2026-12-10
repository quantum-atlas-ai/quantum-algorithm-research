import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physically concatenate four actual reversed words in the indexed-score
input order. Each source is consumed by a real transfer, then the forward
buffer is transferred back to the sole reversed output. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
set_option backward.isDefEq.respectTransparency false in
inductive Slot where | target | precision | coordinates | sign | buffer | output
 deriving DecidableEq,Fintype
inductive Label where | transfer (i : Fin 5) (l : Fin 1) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transfer 0 0⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev targetSlot : Slot := .target
abbrev precisionSlot : Slot := .precision
abbrev coordinatesSlot : Slot := .coordinates
abbrev signSlot : Slot := .sign
abbrev outputSlot : Slot := .output
def sourceSlot : Fin 5→Slot | 0=>.coordinates | 1=>.precision | 2=>.sign | 3=>.target | _=>.buffer
def destinationSlot (i : Fin 5) : Slot := if i=4 then .output else .buffer
def code (i : Fin 5) : Fin 2→Slot | 0=>sourceSlot i | _=>destinationSlot i
def after (i : Fin 5) : Label :=
 if h:i.val+1<5 then .transfer ⟨i.val+1,h⟩ 0 else .done
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .transfer i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (code i) (Label.transfer i) (after i) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 target : Bits
 precision : Bits
 coordinates : Bits
 sign : Bits
 buffer : Bits
 output : Bits

def state (S : Store) : Slot→Bits
 | .target=>S.target | .precision=>S.precision | .coordinates=>S.coordinates
 | .sign=>S.sign | .buffer=>S.buffer | .output=>S.output
def moved (i : Fin 5) (S : Store) : Store := match i with
 | 0=>{S with coordinates:=[],buffer:=S.coordinates.reverse++S.buffer}
 | 1=>{S with precision:=[],buffer:=S.precision.reverse++S.buffer}
 | 2=>{S with sign:=[],buffer:=S.sign.reverse++S.buffer}
 | 3=>{S with target:=[],buffer:=S.target.reverse++S.buffer}
 | _=>{S with buffer:=[],output:=S.buffer.reverse++S.output}
def outputWord (target precision coordinates sign : Bits) := target++(sign++(precision++coordinates))
def initial (target precision coordinates sign : Bits) : Config :=
 ⟨some default,default,state ⟨target.reverse,precision.reverse,coordinates.reverse,sign.reverse,[],[]⟩⟩
def finalState (target precision coordinates sign : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (outputWord target precision coordinates sign).reverse
def sizeBudget (T P C S : ℕ) := 200*(1+T+P+C+S)^2
def budget (target precision coordinates sign : Bits) := sizeBudget target.length precision.length coordinates.length sign.length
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

private theorem lift {K Λ : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label) (ret : Label) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Local)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret id (fun _ w => w) (P l))
    (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, default, a⟩ ⟨none, default, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), default, S⟩ ⟨some ret, default, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) P program hcode default ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, id_eq, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, id_eq, hi] using hC.trans_le hc

private theorem code_inj (i : Fin 5) : Function.Injective (code i) := by
 intro a b h;fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [code,sourceSlot,destinationSlot]

theorem transfer_call (i : Fin 5) (S : Store) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer i 0),default,state S⟩
 ⟨some (after i),default,state (moved i S)⟩
 (20*(1+(state S (sourceSlot i)).length+(state S (destinationSlot i)).length)^2) := by
 let src:=state S (sourceSlot i)
 let dst:=state S (destinationSlot i)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run src dst (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock src dst (default : Symbol)
 refine lift (code i) (code_inj i) (Label.transfer i) (after i) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ _ _ ⟨src.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases i <;> fin_cases k <;> rfl
 · intro j hj;fin_cases i <;> cases j <;> first | rfl | exact(hj 0 rfl).elim | exact(hj 1 rfl).elim

theorem source_exec (target precision coordinates sign : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial target precision coordinates sign)
 ⟨none,default,finalState target precision coordinates sign⟩ (budget target precision coordinates sign) := by
 let N:=target.length+precision.length+coordinates.length+sign.length
 let B:=1+N
 let S0 : Store:=⟨target.reverse,precision.reverse,coordinates.reverse,sign.reverse,[],[]⟩
 let S1:=moved 0 S0
 let S2:=moved 1 S1
 let S3:=moved 2 S2
 let S4:=moved 3 S3
 let S5:=moved 4 S4
 have h0 : 1+(state S0 (sourceSlot 0)).length+(state S0 (destinationSlot 0)).length≤B := by
  simp +zetaDelta [state,sourceSlot,destinationSlot]
  omega
 have e0:=(transfer_call 0 S0).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h0 2))
 have h1 : 1+(state S1 (sourceSlot 1)).length+(state S1 (destinationSlot 1)).length≤B := by
  simp +zetaDelta [moved,state,sourceSlot,destinationSlot]
  omega
 have e1:=(transfer_call 1 S1).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h1 2))
 have h2 : 1+(state S2 (sourceSlot 2)).length+(state S2 (destinationSlot 2)).length≤B := by
  simp +zetaDelta [moved,state,sourceSlot,destinationSlot]
  omega
 have e2:=(transfer_call 2 S2).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h2 2))
 have h3 : 1+(state S3 (sourceSlot 3)).length+(state S3 (destinationSlot 3)).length≤B := by
  simp +zetaDelta [moved,state,sourceSlot,destinationSlot]
  omega
 have e3:=(transfer_call 3 S3).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h3 2))
 have h4 : 1+(state S4 (sourceSlot 4)).length+(state S4 (destinationSlot 4)).length≤B := by
  simp +zetaDelta [moved,state,sourceSlot,destinationSlot]
  omega
 have e4:=(transfer_call 4 S4).mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h4 2))
 have hf : state S5=finalState target precision coordinates sign := by
  funext j
  cases j <;> simp +zetaDelta [moved,state,finalState,outputSlot,outputWord]

 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state S5⟩
  ⟨none,default,state S5⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans ed
 rw [hf] at ee
 apply ee.mono
 have hB : 1≤B^2 := Nat.one_le_pow 2 _ (by dsimp [B];omega)
 have hbudget : budget target precision coordinates sign=200*B^2 := by
  unfold budget sizeBudget
  rw [show 1+target.length+precision.length+coordinates.length+sign.length=B by dsimp [B,N];omega]
 rw [hbudget]
 change 20*B^2+20*B^2+20*B^2+20*B^2+20*B^2+1≤200*B^2
 omega

theorem output (target precision coordinates sign : Bits) :
 finalState target precision coordinates sign outputSlot=(outputWord target precision coordinates sign).reverse := by
 simp [finalState]
theorem initial_state (target precision coordinates sign : Bits) : (initial target precision coordinates sign).stk=
 Function.update (Function.update (Function.update (Function.update (fun _=>[]) targetSlot target.reverse)
  precisionSlot precision.reverse) coordinatesSlot coordinates.reverse) signSlot sign.reverse := by
 funext j
 cases j <;> simp [initial,state,targetSlot,precisionSlot,coordinatesSlot,signSlot]
theorem output_length (target precision coordinates sign : Bits) :
 (outputWord target precision coordinates sign).length=target.length+precision.length+coordinates.length+sign.length := by
 simp only [outputWord,List.length_append]
 omega
theorem budget_bound_lengths {target precision coordinates sign : Bits} {T P C S : ℕ}
 (ht : target.length≤T) (hp : precision.length≤P) (hc : coordinates.length≤C) (hs : sign.length≤S) :
 budget target precision coordinates sign≤sizeBudget T P C S := by
 unfold budget sizeBudget
 gcongr
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
