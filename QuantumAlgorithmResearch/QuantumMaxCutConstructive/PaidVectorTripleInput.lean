import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The sole original twelve-field vector is physically parsed into three
fraction banks. Each field is read and re-emitted, its binary byproduct is
drained, and finite control is reset. No framing or prefilled bank is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorTripleInput
abbrev Bank := Fin 3
inductive Slot where
 | raw | reader | markers | payload | value | temporary | coordinate (k : Bank)
 deriving DecidableEq, Fintype
inductive Label where
 | start (l : Fin 1) | read (i : Fin 3) (j : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (i : Fin 3) (j : Fin 4) (l : Fin 1) | reset (i : Fin 3) (j : Fin 4) | done
 deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev coordinateSlot (i : Fin 3) : Slot := .coordinate i
abbrev bankSlot := coordinateSlot
def bankAt (i : Fin 3) : Bank := i
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 3) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
 | .temporary => .temporary | .output => .coordinate (bankAt i)
def afterComponent (i : Fin 3) : Label :=
 if h : i.val+1 < 3 then .read ⟨i.val+1,h⟩ 0 (.read .unary) else .done
def afterField (i : Fin 3) (j : Fin 4) : Label :=
 if h : j.val+1 < 4 then .read i ⟨j.val+1,h⟩ (.read .unary) else afterComponent i
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 0 (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i j l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i j) (.drain i j 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain i j l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i j) (.reset i j) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset i j => .load (fun _ => default) (.goto (fun _ => afterField i j))
 | .done => .load (fun _ => default) .halt
def state (raw reader value : Bits) (banks : Bank → Bits) : Slot → Bits
 | .raw => raw | .reader => reader | .value => value | .coordinate k => banks k | _ => []
def input (x : VectorNormRadiusData.Vec) : Bits := VectorNormRadiusData.encode x
def initial (x : VectorNormRadiusData.Vec) : Config := TM2.init rawSlot (input x).reverse
def finalState (x : VectorNormRadiusData.Vec) : Slot → Bits :=
 state [] [] [] (fun i => (RedundantGridTable.encode (x i)).reverse)
def budgetCoefficient : ℕ := 20000
def budget (x : VectorNormRadiusData.Vec) := budgetCoefficient*(1+(input x).length)^2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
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


private theorem startCode_inj : Function.Injective startCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_inj (i : Fin 3) : Function.Injective (readCode i) := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]

theorem start_call (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
 ⟨some (.read 0 0 (.read .unary)),default,state [] bits [] (fun _ => [])⟩ (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config) =
  ⟨some (.start 0),default,state bits.reverse [] [] (fun _ => [])⟩ := by
  change (⟨some (.start 0),default,Function.update (fun _ => []) rawSlot bits.reverse⟩ : Config)=_
  congr 1
  funext k; cases k <;> simp [state,rawSlot]
 rw [hi]
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read 0 0 (.read .unary)) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro k hk; cases k <;> first | rfl | exact (hk 0 rfl).elim | exact (hk 1 rfl).elim

theorem field_call (i : Fin 3) (j : Fin 4) (n : ℕ) (tail : Bits) (banks : Bank → Bits) (W : ℕ)
 (hl : (natBits n++tail).length+(banks (bankAt i)).length ≤ W) (hn : n.bits.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read i j (.read .unary)),default,state [] (natBits n++tail) [] banks⟩
 ⟨some (afterField i j),default,state [] tail []
  (Function.update banks (bankAt i) ((natBits n).reverse++banks (bankAt i)))⟩ (600*(1+W)^2) := by
 let banks' := Function.update banks (bankAt i) ((natBits n).reverse++banks (bankAt i))
 obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail (banks (bankAt i)) (getRead default)
 have e0 := lift (readCode i) (readCode_inj i) (Label.read i j) (.drain i j 0) getRead putRead
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
  default (state [] (natBits n++tail) [] banks) (state [] tail n.bits banks') _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k; cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by intro k; cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,banks'])
  (by intro k hk; cases k with
   | reader => exact (hk .reader rfl).elim
   | value => exact (hk .value rfl).elim
   | coordinate k =>
    have hki : k ≠ bankAt i := fun h => hk .output (by subst k; rfl)
    simp [state,banks',hki]
   | _ => rfl)
 have ed := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO (putRead default (readLast n)))
 have ec := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO (putRead default (readLast n)))
 have e1 := lift (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _)
  (Label.drain i j) (.reset i j) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) (putRead default (readLast n))
  (state [] tail n.bits banks') (state [] tail [] banks') _ _ _ _ _ ⟨n.bits.length+1,ed,ec.le⟩
  (by intro k; fin_cases k; rfl) (by intro k; fin_cases k; rfl)
  (by intro k hk; cases k <;> first | rfl | exact (hk 0 rfl).elim)
 have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.reset i j),putRead default (readLast n),state [] tail [] banks'⟩
  ⟨some (afterField i j),default,state [] tail [] banks'⟩ 1 := ⟨1,rfl,le_rfl⟩
 apply ((e0.trans e1).trans er).mono
 have h2 := Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2 := Nat.pow_le_pow_left hn 2
 change 500*(1+(natBits n++tail).length+(banks (bankAt i)).length)^2+(n.bits.length^2+3*n.bits.length+3)+1 ≤ _
 nlinarith only [h2,hn,hn2,Nat.zero_le W]

theorem component_call (i : Fin 3) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) (banks : Bank → Bits) (W : ℕ)
 (hb : banks (bankAt i)=[]) (hl : (RedundantGridTable.encode x++tail).length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read i 0 (.read .unary)),default,state [] (RedundantGridTable.encode x++tail) [] banks⟩
 ⟨some (afterComponent i),default,state [] tail []
  (Function.update banks (bankAt i) (RedundantGridTable.encode x).reverse)⟩ (2400*(1+W)^2) := by
 let T3 := natBits x.den.2++tail
 let T2 := natBits x.den.1++T3
 let T1 := natBits x.num.2++T2
 let B1 := Function.update banks (bankAt i) ((natBits x.num.1).reverse++banks (bankAt i))
 let B2 := Function.update B1 (bankAt i) ((natBits x.num.2).reverse++B1 (bankAt i))
 let B3 := Function.update B2 (bankAt i) ((natBits x.den.1).reverse++B2 (bankAt i))
 have hlen := hl
 simp only [RedundantGridTable.encode,List.length_append,natBits_length] at hlen
 have e0 := field_call i 0 x.num.1 T1 banks W
  (by simpa [T1,T2,T3,hb,RedundantGridTable.encode,List.append_assoc] using hl)
  (by omega)
 have e1 := field_call i 1 x.num.2 T2 B1 W
  (by simp [B1,hb,T2,T3,List.length_append]; simp only [RedundantGridTable.encode,List.length_append] at hl; omega)
  (by omega)
 have e2 := field_call i 2 x.den.1 T3 B2 W
  (by simp [B2,B1,hb,T3,List.length_append]; simp only [RedundantGridTable.encode,List.length_append] at hl; omega)
  (by omega)
 have e3 := field_call i 3 x.den.2 tail B3 W
  (by simp [B3,B2,B1,hb,List.length_append]; simp only [RedundantGridTable.encode,List.length_append] at hl; omega)
  (by omega)
 have ee := ((e0.trans e1).trans e2).trans e3
 have hfee : 600*(1+W)^2+600*(1+W)^2+600*(1+W)^2+600*(1+W)^2=2400*(1+W)^2 := by omega
 rw [hfee] at ee
 simpa [afterField,RedundantGridTable.encode,B3,B2,B1,T1,T2,T3,hb,List.append_assoc] using ee

theorem source_exec (x : VectorNormRadiusData.Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x) ⟨none,default,finalState x⟩ (budget x) := by
 let N := (input x).length
 let T3 : Bits := []
 let T2 := RedundantGridTable.encode (x 2)++T3
 let T1 := RedundantGridTable.encode (x 1)++T2
 let T0 := RedundantGridTable.encode (x 0)++T1
 let B0 : Bank → Bits := fun _ => []
 let B1 := Function.update B0 0 (RedundantGridTable.encode (x 0)).reverse
 let B2 := Function.update B1 1 (RedundantGridTable.encode (x 1)).reverse
 let B3 := Function.update B2 2 (RedundantGridTable.encode (x 2)).reverse
 have hInput : T0=input x := by simp only [T0,T1,T2,T3,input,VectorNormRadiusData.encode,List.append_nil]
 have hlen : T0.length=N := congrArg List.length hInput
 simp only [T0,T1,T2,T3,List.length_append] at hlen
 have e0 := start_call (input x)
 rw [←hInput] at e0
 have e1 := component_call 0 (x 0) T1 B0 N
  (by simp [B0,bankAt])
  (by simp only [T1,T2,T3,List.length_append]; omega)
 have e2 := component_call 1 (x 1) T2 B1 N
  (by simp [B0,B1,bankAt])
  (by simp only [T2,T3,List.length_append]; omega)
 have e3 := component_call 2 (x 2) T3 B2 N
  (by simp [B0,B1,B2,bankAt])
  (by simp only [T3,List.length_append]; omega)
 have hbank : B3=fun i => (RedundantGridTable.encode (x i)).reverse := by
  funext i
  fin_cases i <;> simp [B0,B1,B2,B3]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] [] [] B3⟩
  ⟨none,default,state [] [] [] B3⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee := (((e0.trans e1).trans e2).trans e3).trans ed
 rw [hbank] at ee
 rw [hInput] at ee
 apply ee.mono
 change 20*(1+N)^2+2400*(1+N)^2+2400*(1+N)^2+2400*(1+N)^2+1 ≤ 20000*(1+N)^2
 have hP : 1 ≤ (1+N)^2 := Nat.one_le_pow 2 _ (by omega)
 omega

theorem coordinate_output (x : VectorNormRadiusData.Vec) (i : Fin 3) :
 finalState x (coordinateSlot i)=(RedundantGridTable.encode (x i)).reverse := rfl

theorem initial_state (x : VectorNormRadiusData.Vec) : (initial x).stk=
 Function.update (fun _=>[]) rawSlot (VectorNormRadiusData.encode x).reverse := rfl

theorem finalState_eq_updates (x : VectorNormRadiusData.Vec) : finalState x=
 Function.update (Function.update (Function.update (fun _=>[]) (coordinateSlot 0) (RedundantGridTable.encode (x 0)).reverse)
  (coordinateSlot 1) (RedundantGridTable.encode (x 1)).reverse)
  (coordinateSlot 2) (RedundantGridTable.encode (x 2)).reverse := by
 funext k
 cases k with
 | coordinate i=>fin_cases i <;> simp [finalState,state,coordinateSlot]
 | _=>simp [finalState,state,coordinateSlot]

theorem outside (x : VectorNormRadiusData.Vec) (k : Slot) (h:∀i,k≠coordinateSlot i) : finalState x k=[] := by
 cases k with
 | coordinate i=>exact (h i rfl).elim
 | _=>rfl

theorem budget_bound (x : VectorNormRadiusData.Vec) : budget x≤20000*(1+(VectorNormRadiusData.encode x).length)^2 := le_rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorTripleInput
