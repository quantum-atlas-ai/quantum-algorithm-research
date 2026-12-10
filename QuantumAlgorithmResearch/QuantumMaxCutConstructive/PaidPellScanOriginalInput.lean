import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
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

/-! From the sole original matrix codec followed by its original precision
field, parse the matrix, read the precision and physically reassemble the
eight preserved fraction banks. No frame, slice or input bank is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanOriginalInput
abbrev Bank := PaidMatrixPrefixInput.Bank
inductive Slot where
  | parse (k : PaidMatrixPrefixInput.Slot) | value | precision | buffer | context
  deriving DecidableEq, Fintype
inductive Label where
  | parse (l : PaidMatrixPrefixInput.Label) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (l : Fin 1) | reset | collect (i : Fin 8) (l : Fin 1)
  | reverse (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.parse default⟩
abbrev Local := PaidMatrixPrefixInput.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .parse PaidMatrixPrefixInput.rawSlot
abbrev contextSlot : Slot := .context
abbrev precisionSlot : Slot := .precision
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,w)
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
  | .reader=>.parse .reader | .markers=>.parse .markers | .payload=>.parse .payload
  | .temporary=>.parse .temporary | .value=>.value | .output=>.precision
def bankAt : Fin 8→Bank
  | 0=>(true,true,true) | 1=>(true,true,false)
  | 2=>(true,false,true) | 3=>(true,false,false)
  | 4=>(false,true,true) | 5=>(false,true,false)
  | 6=>(false,false,true) | _=>(false,false,false)
def collectCode (i : Fin 8) : Fin 2→Slot | 0=>.parse (.bank (bankAt i)) | _=>.buffer
def reverseCode : Fin 2→Slot | 0=>.buffer | _=>.context
def afterCollect (i : Fin 8) : Label :=
  if h:i.val+1<8 then .collect ⟨i.val+1,h⟩ 0 else .reverse 0
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
  | .parse l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.parse Label.parse (.read (.read .unary)) id (fun _ w=>w) (PaidMatrixPrefixInput.program l)
  | .read l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.drain 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.value) Label.drain .reset getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset=>.load (fun _=>default) (.goto (fun _=>.collect 0 0))
  | .collect i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (collectCode i) (Label.collect i) (afterCollect i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .reverse l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt reverseCode Label.reverse .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done=>.load (fun _=>default) .halt

structure Store where
  raw : Bits
  reader : Bits
  banks : Bank→Bits
  value : Bits
  precision : Bits
  buffer : Bits
  context : Bits
def empty : Store:=⟨[],[],fun _=>[],[],[],[],[]⟩
def state (S : Store) : Slot→Bits
  | .parse k=>match k with
    | .raw=>S.raw | .reader=>S.reader | .bank b=>S.banks b | _=>[]
  | .value=>S.value | .precision=>S.precision | .buffer=>S.buffer | .context=>S.context
def input (A : MatrixCodec.Matrix) (k : ℕ) : Bits := MatrixCodec.encode A++natBits k
def initial (A : MatrixCodec.Matrix) (k : ℕ) : Config := TM2.init rawSlot (input A k).reverse
def finalState (A : MatrixCodec.Matrix) (k : ℕ) : Slot→Bits :=
  state {empty with context:=(MatrixCodec.encode A).reverse,precision:=(natBits k).reverse}
def budget (A : MatrixCodec.Matrix) (k : ℕ) : ℕ := 100000*(1+(input A k).length)^2
def readLast (k : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField k.bits none),none)
def coordinateWord (A : MatrixCodec.Matrix) (b : Bank) : Bits :=
  RedundantGridTable.encode (MatrixCodec.coordinate A b.1 b.2.1 b.2.2)
def parsed (A : MatrixCodec.Matrix) (k : ℕ) : Store :=
  {empty with reader:=natBits k,banks:=fun b=>(coordinateWord A b).reverse}
def readPrecision (S : Store) (k : ℕ) : Store:={S with reader:=[],precision:=(natBits k).reverse}
def collected (i : Fin 8) (S : Store) : Store :=
  {S with banks:=Function.update S.banks (bankAt i) [],buffer:=(S.banks (bankAt i)).reverse++S.buffer}

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
    (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ B)
    (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
    (ho : ∀ j,(∀ k,code k≠j)→T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf:=frame_eq code hinj S T t hT ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem readCode_injective : Function.Injective readCode := by
  intro a b h;cases a <;> cases b <;> simp_all [readCode]
private theorem collectCode_injective (i : Fin 8) : Function.Injective (collectCode i) := by
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [collectCode]
private theorem reverseCode_injective : Function.Injective reverseCode := by
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [reverseCode]

theorem parse_call (A : MatrixCodec.Matrix) (k : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A k) ⟨some (.read (.read .unary)),default,state (parsed A k)⟩
      (PaidMatrixPrefixInput.budget A (natBits k)) := by
  let S : Store:={empty with raw:=(input A k).reverse}
  have e:=lift Slot.parse (fun _ _ h=>Slot.parse.inj h) Label.parse (.read (.read .unary)) id (fun _ w=>w)
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidMatrixPrefixInput.program (fun _=>rfl)
    default (state S) (state (parsed A k)) (PaidMatrixPrefixInput.initial A (natBits k)).stk
    (PaidMatrixPrefixInput.finalState A (natBits k)) default default _ (PaidMatrixPrefixInput.source_exec A (natBits k))
    (by intro j;cases j <;> simp [state,S,empty,PaidMatrixPrefixInput.initial,TM2.init,PaidMatrixPrefixInput.rawSlot,input,PaidMatrixPrefixInput.input])
    (by intro j;cases j <;> rfl)
    (by intro j hj;cases j with
      | parse j=>exact (hj j rfl).elim
      | _=>rfl)
  have hi : initial A k=⟨some (.parse default),default,state S⟩ := by
    unfold initial TM2.init
    congr 1
    funext j
    cases j with
    | parse j=>cases j <;> simp [state,S,empty,rawSlot,PaidMatrixPrefixInput.rawSlot]
    | _=>simp [state,S,empty,rawSlot]
  rw [hi]
  exact e

theorem precision_call (S : Store) (k : ℕ) (hr:S.reader=natBits k) (hv:S.value=[]) (hp:S.precision=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read (.read .unary)),default,state S⟩
      ⟨some (.collect 0 0),default,state (readPrecision S k)⟩ (600*(1+(natBits k).length)^2) := by
  obtain ⟨ticks,hread,hcost⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete k [] [] (getRead default)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hread hcost
  let S1 : Store:={S with reader:=[],value:=k.bits,precision:=(natBits k).reverse}
  let S2:=readPrecision S k
  have e0:=lift readCode readCode_injective Label.read (.drain 0) getRead putRead
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
    default (state S) (state S1) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store (natBits k) [] [] [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store [] [] [] k.bits [] (natBits k).reverse)
    (.read .unary) (readLast k) _ ⟨ticks,hread,hcost⟩
    (by intro j;cases j <;> simp [state,readCode,hr,hv,hp,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
    (by intro j;cases j <;> rfl)
    (by intro j hj;cases j with
      | parse j=>cases j <;> first
        | exact (hj .reader rfl).elim
        | exact (hj .markers rfl).elim
        | exact (hj .payload rfl).elim
        | exact (hj .temporary rfl).elim
        | rfl
      | value=>exact (hj .value rfl).elim
      | precision=>exact (hj .output rfl).elim
      | _=>rfl)
  have hd:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run k.bits (getIO (putRead default (readLast k)))
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock k.bits (getIO (putRead default (readLast k)))
  have e1:=lift (fun _ : Fin 1=>.value) (fun _ _ _=>Subsingleton.elim _ _) Label.drain .reset getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
    (putRead default (readLast k)) (state S1) (state S2) (fun _ : Fin 1=>k.bits) (fun _=>[]) 0 default _ ⟨k.bits.length+1,hd,hc.le⟩
    (by intro j;fin_cases j;rfl) (by intro j;fin_cases j;simpa [S2,readPrecision,state] using hv)
    (by intro j hj;cases j with
      | value=>exact (hj 0 rfl).elim
      | _=>rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset,putIO (putRead default (readLast k)) default,state S2⟩
      ⟨some (.collect 0 0),default,state S2⟩ 1:=⟨1,rfl,le_rfl⟩
  have e:=((e0.trans e1).trans er)
  apply e.mono
  have hk:k.bits.length≤(natBits k).length:=by simp only [natBits_length];omega
  have hk2:=Nat.pow_le_pow_left hk 2
  change 500*(1+(natBits k).length)^2+(k.bits.length^2+3*k.bits.length+3)+1≤_
  nlinarith only [hk,hk2,Nat.zero_le (natBits k).length]

theorem collect_call (i : Fin 8) (S : Store) (W : ℕ)
    (hl:(S.banks (bankAt i)).length+S.buffer.length≤W) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.collect i 0),default,state S⟩
      ⟨some (afterCollect i),default,state (collected i S)⟩ (20*(1+W)^2) := by
  let bits:=S.banks (bankAt i)
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits S.buffer (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits S.buffer (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hfee:bits.length*(2*(bits.length+S.buffer.length)+5)+3≤20*(1+W)^2 := by
    have hb:bits.length≤W:=by dsimp [bits];omega
    have hh:=Nat.mul_le_mul hb (show 2*(bits.length+S.buffer.length)+5≤2*W+5 by dsimp [bits];omega)
    nlinarith only [hh]
  have e:=lift (collectCode i) (collectCode_injective i) (Label.collect i) (afterCollect i) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default (state S) (state (collected i S)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits S.buffer)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (bits.reverse++S.buffer)) 0 default (20*(1+W)^2) ⟨bits.length+1,hr,hc.le.trans hfee⟩
    (by intro j;fin_cases j <;> rfl)
    (by intro j;fin_cases j <;> simp [state,collected,collectCode,bits])
    (by intro j hj;cases j with
      | parse j=>cases j with
        | bank b=>
          have hb:b≠bankAt i:=fun hb=>hj 0 (by subst b;rfl)
          simp [state,collected,hb]
        | _=>rfl
      | buffer=>exact (hj 1 rfl).elim
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

theorem reverse_call (S : Store) (W : ℕ) (he:S.context=[]) (hl:S.buffer.length≤W) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.reverse 0),default,state S⟩
      ⟨some .done,default,state {S with buffer:=[],context:=S.buffer.reverse}⟩ (20*(1+W)^2) := by
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run S.buffer [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock S.buffer [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  have e:=lift reverseCode reverseCode_injective Label.reverse .done getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    default (state S) (state {S with buffer:=[],context:=S.buffer.reverse})
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair S.buffer []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] S.buffer.reverse) 0 default (20*(1+S.buffer.length)^2)
    ⟨S.buffer.length+1,hr,hc.le.trans (by nlinarith)⟩
    (by intro j;fin_cases j <;> simp [state,reverseCode,he])
    (by intro j;fin_cases j <;> rfl)
    (by intro j hj;cases j with
      | buffer=>exact (hj 0 rfl).elim
      | context=>exact (hj 1 rfl).elim
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e.mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2))

theorem source_exec (A : MatrixCodec.Matrix) (k : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A k) ⟨none,default,finalState A k⟩ (budget A k) := by
  let N:=(input A k).length
  let F0:=coordinateWord A (bankAt 0)
  let F1:=coordinateWord A (bankAt 1)
  let F2:=coordinateWord A (bankAt 2)
  let F3:=coordinateWord A (bankAt 3)
  let F4:=coordinateWord A (bankAt 4)
  let F5:=coordinateWord A (bankAt 5)
  let F6:=coordinateWord A (bankAt 6)
  let F7:=coordinateWord A (bankAt 7)
  have hmatrix:MatrixCodec.encode A=F7++(F6++(F5++(F4++(F3++(F2++(F1++F0)))))) := by
    simp only [F0,F1,F2,F3,F4,F5,F6,F7,coordinateWord,bankAt,MatrixCodec.coordinate,MatrixCodec.idx,
      MatrixCodec.encode,GaussianCodec.encode,Bool.false_eq_true,if_false,if_true,List.append_assoc]
  have hsum:F0.length+F1.length+F2.length+F3.length+F4.length+F5.length+F6.length+F7.length≤N := by
    have hn:(MatrixCodec.encode A).length≤N:=by simp only [N,input,List.length_append];omega
    rw [hmatrix] at hn
    simp only [List.length_append] at hn
    omega
  let S0:=readPrecision (parsed A k) k
  let S1:=collected 0 S0
  let S2:=collected 1 S1
  let S3:=collected 2 S2
  let S4:=collected 3 S3
  let S5:=collected 4 S4
  let S6:=collected 5 S5
  let S7:=collected 6 S6
  let S8:=collected 7 S7
  have h0:S0.banks (bankAt 0)=F0.reverse:=rfl
  have h1:S1.banks (bankAt 1)=F1.reverse:=by simp [S1,S0,collected,readPrecision,parsed,bankAt,F1]
  have h2:S2.banks (bankAt 2)=F2.reverse:=by simp [S2,S1,S0,collected,readPrecision,parsed,bankAt,F2]
  have h3:S3.banks (bankAt 3)=F3.reverse:=by simp [S3,S2,S1,S0,collected,readPrecision,parsed,bankAt,F3]
  have h4:S4.banks (bankAt 4)=F4.reverse:=by simp [S4,S3,S2,S1,S0,collected,readPrecision,parsed,bankAt,F4]
  have h5:S5.banks (bankAt 5)=F5.reverse:=by simp [S5,S4,S3,S2,S1,S0,collected,readPrecision,parsed,bankAt,F5]
  have h6:S6.banks (bankAt 6)=F6.reverse:=by simp [S6,S5,S4,S3,S2,S1,S0,collected,readPrecision,parsed,bankAt,F6]
  have h7:S7.banks (bankAt 7)=F7.reverse:=by simp [S7,S6,S5,S4,S3,S2,S1,S0,collected,readPrecision,parsed,bankAt,F7]
  have b0:S0.buffer=[]:=rfl
  have b1:S1.buffer=F0:=by simp [S1,collected,h0,b0]
  have b2:S2.buffer=F1++F0:=by simp [S2,collected,h1,b1]
  have b3:S3.buffer=F2++(F1++F0):=by simp [S3,collected,h2,b2]
  have b4:S4.buffer=F3++(F2++(F1++F0)):=by simp [S4,collected,h3,b3]
  have b5:S5.buffer=F4++(F3++(F2++(F1++F0))):=by simp [S5,collected,h4,b4]
  have b6:S6.buffer=F5++(F4++(F3++(F2++(F1++F0)))):=by simp [S6,collected,h5,b5]
  have b7:S7.buffer=F6++(F5++(F4++(F3++(F2++(F1++F0))))):=by simp [S7,collected,h6,b6]
  have b8:S8.buffer=MatrixCodec.encode A:=by simpa only [S8,collected,h7,b7,List.reverse_reverse] using hmatrix.symm
  have e0:=parse_call A k
  have e1:=precision_call (parsed A k) k rfl rfl rfl
  have e2:=collect_call 0 S0 N (by rw [h0,b0];simp only [List.length_reverse,List.length_nil];omega)
  have e3:=collect_call 1 S1 N (by rw [h1,b1];simp only [List.length_reverse];omega)
  have e4:=collect_call 2 S2 N (by rw [h2,b2];simp only [List.length_reverse,List.length_append];omega)
  have e5:=collect_call 3 S3 N (by rw [h3,b3];simp only [List.length_reverse,List.length_append];omega)
  have e6:=collect_call 4 S4 N (by rw [h4,b4];simp only [List.length_reverse,List.length_append];omega)
  have e7:=collect_call 5 S5 N (by rw [h5,b5];simp only [List.length_reverse,List.length_append];omega)
  have e8:=collect_call 6 S6 N (by rw [h6,b6];simp only [List.length_reverse,List.length_append];omega)
  have e9:=collect_call 7 S7 N (by rw [h7,b7];simp only [List.length_reverse,List.length_append];omega)
  have er:=reverse_call S8 N rfl (by rw [b8];simp only [N,input,List.length_append];omega)
  have hbanks:S8.banks=fun _=>[]:=by
    funext b
    rcases b with ⟨r,c,i⟩
    cases r <;> cases c <;> cases i <;>
      simp [S8,S7,S6,S5,S4,S3,S2,S1,S0,collected,bankAt]
  have hf:state {S8 with buffer:=[],context:=S8.buffer.reverse}=finalState A k := by
    have hs : {S8 with buffer:=[],context:=S8.buffer.reverse}=
        {empty with context:=(MatrixCodec.encode A).reverse,precision:=(natBits k).reverse} := by
      simp only [b8]
      congr 1
    rw [hs]
    rfl
  have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state {S8 with buffer:=[],context:=S8.buffer.reverse}⟩
      ⟨none,default,state {S8 with buffer:=[],context:=S8.buffer.reverse}⟩ 1:=⟨1,rfl,le_rfl⟩
  have ee := (((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans er).trans ed)
  rw [hf] at ee
  apply ee.mono
  have hk:(natBits k).length≤N:=by simp only [N,input,List.length_append];omega
  have hp:=Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2
  have hpos:1≤(1+N)^2:=Nat.one_le_pow 2 _ (by omega)
  change 50000*(1+N)^2+600*(1+(natBits k).length)^2+20*(1+N)^2+20*(1+N)^2+
    20*(1+N)^2+20*(1+N)^2+20*(1+N)^2+20*(1+N)^2+20*(1+N)^2+20*(1+N)^2+
    20*(1+N)^2+1≤100000*(1+N)^2
  omega

theorem context_output (A : MatrixCodec.Matrix) (k : ℕ) : finalState A k contextSlot=(MatrixCodec.encode A).reverse:=rfl
theorem precision_output (A : MatrixCodec.Matrix) (k : ℕ) : finalState A k precisionSlot=(natBits k).reverse:=rfl
theorem initial_state (A : MatrixCodec.Matrix) (k : ℕ) :
    (initial A k).stk=Function.update (fun _=>[]) rawSlot (input A k).reverse:=rfl
theorem outside (A : MatrixCodec.Matrix) (k : ℕ) (j : Slot)
    (hc:j≠contextSlot) (hp:j≠precisionSlot) : finalState A k j=[] := by
  cases j with
  | parse j=>cases j <;> rfl
  | context=>exact (hc rfl).elim
  | precision=>exact (hp rfl).elim
  | _=>rfl
theorem finalState_eq_updates (A : MatrixCodec.Matrix) (k : ℕ) : finalState A k=
    Function.update (Function.update (fun _=>[]) contextSlot (MatrixCodec.encode A).reverse)
      precisionSlot (natBits k).reverse := by
  funext j
  cases j with
  | parse j=>cases j <;> simp [finalState,state,empty,contextSlot,precisionSlot]
  | _=>simp [finalState,state,empty,contextSlot,precisionSlot]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanOriginalInput
