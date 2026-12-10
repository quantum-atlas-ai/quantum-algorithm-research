import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual first-column projection from the original row-major matrix word.
The existing parser reads every natural field, the second column is physically
drained, and the first-column banks are transferred into their original order.
The sole output is the two original Gaussian codecs, with all scratch empty. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixFirstColumn
inductive Slot where
 | front (k : PaidMatrixPrefixInput.Slot) | pack (k : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidMatrixPrefixInput.Label) | drain (i : Fin 4) (l : Fin 1)
 | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidMatrixPrefixInput.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .front PaidMatrixPrefixInput.rawSlot
abbrev outputSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
abbrev input := MatrixCodec.encode
abbrev output := SchmidtSpinorData.columnWord

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidMatrixPrefixInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def columnSlot (row imag : Bool) : Slot := .front (PaidMatrixPrefixInput.bankSlot row false imag)
def drainSlot : Fin 4→Slot
 | 0=>.front (PaidMatrixPrefixInput.bankSlot false true false)
 | 1=>.front (PaidMatrixPrefixInput.bankSlot false true true)
 | 2=>.front (PaidMatrixPrefixInput.bankSlot true true false)
 | _=>.front (PaidMatrixPrefixInput.bankSlot true true true)
def afterDrain (i : Fin 4) : Label :=
 if h:i.val+1<4 then .drain ⟨i.val+1,h⟩ 0 else .pack default

def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>columnSlot false false | .sign=>columnSlot false true
 | .precision=>columnSlot true false | .coordinates=>columnSlot true true
 | k=>.pack k

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.drain 0 0) getFront putFront (PaidMatrixPrefixInput.program l)
 | .drain i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>drainSlot i) (Label.drain i) (afterDrain i)
   getIO putIO (Normalization.drainProgram l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt

def parsed (A : MatrixCodec.Matrix) : Slot→Bits
 | .front k=>PaidMatrixPrefixInput.finalState A [] k | _=>[]
def cleared (A : MatrixCodec.Matrix) : Slot→Bits
 | .front (.bank (row,col,imag))=>if col then [] else
    (RedundantGridTable.encode (MatrixCodec.coordinate A row col imag)).reverse
 | _=>[]
def initial (A : MatrixCodec.Matrix) : Config := TM2.init rawSlot (input A).reverse
def finalState (A : MatrixCodec.Matrix) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output A).reverse

def drainFee (bits : Bits) := bits.length^2+3*bits.length+3
def budget (A : MatrixCodec.Matrix) := 51000*(1+(input A).length)^2

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,get default,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),default,X⟩ ⟨some ret,default,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M program hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem front_call (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A) ⟨some (.drain 0 0),default,parsed A⟩ (PaidMatrixPrefixInput.budget A []) := by
 have hi:initial A=⟨some (.front default),default,
  fun k=>match k with | .front j=>(PaidMatrixPrefixInput.initial A []).stk j | _=>[]⟩:=by
  unfold initial TM2.init PaidMatrixPrefixInput.initial
  simp only [PaidMatrixPrefixInput.input,List.append_nil]
  congr 1
  funext k;cases k with
  | front j=>cases j <;> rfl
  | pack j=>rfl
 rw [hi]
 refine lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.drain 0 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidMatrixPrefixInput.program (fun _=>rfl)
  _ _ _ _ default _ (PaidMatrixPrefixInput.source_exec A []) (fun _=>rfl) (fun _=>rfl) ?_
 intro k hk;cases k with
 | front j=>exact (hk j rfl).elim
 | pack j=>rfl

private theorem drain_call (i : Fin 4) (T : Slot→Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain i 0),default,T⟩
 ⟨some (afterDrain i),default,Function.update T (drainSlot i) []⟩ (drainFee (T (drainSlot i))) := by
 have hr:=Normalization.drain_run (T (drainSlot i)) none
 have hc:=Normalization.drain_clock (T (drainSlot i)) none
 refine lift (fun _ : Fin 1=>drainSlot i) (fun _ _ _=>Subsingleton.elim _ _) (Label.drain i) (afterDrain i)
  getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Normalization.drainProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨(T (drainSlot i)).length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;rfl
 · intro j;fin_cases j;simp
 · intro k hk
   have he:k≠drainSlot i:=by intro he;apply hk 0;exact he.symm
   exact Function.update_of_ne he _ T

private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode,columnSlot,PaidMatrixPrefixInput.bankSlot]

private theorem pack_call (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack default),default,cleared A⟩
 ⟨some .done,default,finalState A⟩
 (PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (A 0 0).1)
  (RedundantGridTable.encode (A 1 0).1) (RedundantGridTable.encode (A 1 0).2)
  (RedundantGridTable.encode (A 0 0).2)) := by
 refine lift packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  _ _ _ _ default _ (PaidIndexedScoreInputPack.source_exec
   (RedundantGridTable.encode (A 0 0).1) (RedundantGridTable.encode (A 1 0).1)
   (RedundantGridTable.encode (A 1 0).2) (RedundantGridTable.encode (A 0 0).2)) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> simp [packCode,columnSlot,finalState,outputSlot,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,output,SchmidtSpinorData.columnWord,GaussianCodec.encode,
    PaidIndexedScoreInputPack.outputWord,List.append_assoc]
 · intro k hk;cases k with
   | pack j=>cases j <;> first | rfl | exact (hk .buffer rfl).elim | exact (hk .output rfl).elim
   | front j=>cases j with
     | bank b=>rcases b with ⟨row,col,imag⟩;cases row <;> cases col <;> cases imag <;>
        first | rfl | exact (hk .target rfl).elim | exact (hk .sign rfl).elim |
          exact (hk .precision rfl).elim | exact (hk .coordinates rfl).elim
     | _=>rfl

private theorem coordinate_length (A : MatrixCodec.Matrix) (row col imag : Bool) :
 (RedundantGridTable.encode (MatrixCodec.coordinate A row col imag)).length ≤ (input A).length := by
 cases row <;> cases col <;> cases imag <;>
  simp [MatrixCodec.coordinate,MatrixCodec.idx,input,MatrixCodec.encode,GaussianCodec.encode] <;> omega

/-- All 32 original natural fields are actually parsed, the four unused
fractions are drained, and the first-column word alone remains. -/
theorem source_exec (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A) ⟨none,default,finalState A⟩ (budget A) := by
 let T0:=parsed A
 let T1:=Function.update T0 (drainSlot 0) []
 let T2:=Function.update T1 (drainSlot 1) []
 let T3:=Function.update T2 (drainSlot 2) []
 let T4:=Function.update T3 (drainSlot 3) []
 have ht:T4=cleared A:=by
  funext k;cases k with
  | front j=>cases j with
    | bank b=>rcases b with ⟨row,col,imag⟩;cases row <;> cases col <;> cases imag <;> rfl
    | _=>rfl
  | _=>rfl
 have e0:=front_call A
 have e1:=drain_call 0 T0
 have e2:=drain_call 1 T1
 have e3:=drain_call 2 T2
 have e4:=drain_call 3 T3
 have e5:=pack_call A
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState A⟩ ⟨none,default,finalState A⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((e0.trans e1).trans e2).trans e3).trans e4))
 have ee':=ee
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A) ⟨some (.pack default),default,T4⟩ _ at ee'
 rw [ht] at ee'
 have ee'':=(ee'.trans e5).trans ed
 apply ee''.mono
 let n:=(input A).length
 have h0:(T0 (drainSlot 0)).length ≤ n:=by
  change (RedundantGridTable.encode (MatrixCodec.coordinate A false true false)).reverse.length ≤ n
  simpa only [List.length_reverse] using coordinate_length A false true false
 have h1:(T1 (drainSlot 1)).length ≤ n:=by
  change (RedundantGridTable.encode (MatrixCodec.coordinate A false true true)).reverse.length ≤ n
  simpa only [List.length_reverse] using coordinate_length A false true true
 have h2:(T2 (drainSlot 2)).length ≤ n:=by
  change (RedundantGridTable.encode (MatrixCodec.coordinate A true true false)).reverse.length ≤ n
  simpa only [List.length_reverse] using coordinate_length A true true false
 have h3:(T3 (drainSlot 3)).length ≤ n:=by
  change (RedundantGridTable.encode (MatrixCodec.coordinate A true true true)).reverse.length ≤ n
  simpa only [List.length_reverse] using coordinate_length A true true true
 have drain_bound : ∀ {bits : Bits},bits.length ≤ n → drainFee bits ≤ 5*(1+n)^2:=by
  intro bits h
  have hs:=Nat.pow_le_pow_left h 2
  unfold drainFee
  nlinarith only [h,hs,Nat.zero_le n,Nat.zero_le (n^2)]
 have hd0:=drain_bound h0
 have hd1:=drain_bound h1
 have hd2:=drain_bound h2
 have hd3:=drain_bound h3
 have hc:(output A).length ≤ n:=SchmidtSpinorData.columnWord_length A
 have hpack:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (A 0 0).1)
  (RedundantGridTable.encode (A 1 0).1) (RedundantGridTable.encode (A 1 0).2)
  (RedundantGridTable.encode (A 0 0).2) ≤ 200*(1+n)^2:=by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left _ 2
  simp only [output,SchmidtSpinorData.columnWord,GaussianCodec.encode,List.length_append] at hc
  omega
 have hp:1≤(1+n)^2:=Nat.one_le_pow _ _ (by omega)
 have hf:PaidMatrixPrefixInput.budget A [] ≤ 50000*(1+n)^2:=by
  simpa only [PaidMatrixPrefixInput.input,List.append_nil] using PaidMatrixPrefixInput.budget_bound A []
 change _ ≤ 51000*(1+n)^2
 omega

theorem budget_bound (A : MatrixCodec.Matrix) : budget A ≤ 51000*(1+(input A).length)^2:=le_rfl
theorem output_only (A : MatrixCodec.Matrix) : finalState A outputSlot=(output A).reverse:=by simp [finalState,outputSlot]
theorem outside (A : MatrixCodec.Matrix) (k : Slot) (h:k≠outputSlot) : finalState A k=[]:=by simp [finalState,h]

/-- One fixed raw machine precedes every original matrix, and no column banks
or field slices are supplied. Parsing, actual deletion and both I/O ends cost. -/
theorem raw_column :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ A : MatrixCodec.Matrix,Runs M (MatrixCodec.encode A) (SchmidtSpinorData.columnWord A)
  (coef*(1+(MatrixCodec.encode A).length)^2) (coef*(1+(MatrixCodec.encode A).length)^2) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨states,51002*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro A
 obtain ⟨ticks,hr,hclock⟩:=source_exec A
 have h:=hM (input A) (output A) ticks default hr
 have ho:(1+(output A).length)^2 ≤ (1+(input A).length)^2:=
  Nat.pow_le_pow_left (Nat.add_le_add_left (SchmidtSpinorData.columnWord_length A) 1) 2
 have hf:C*((1+(input A).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
  (TM2.init rawSlot (input A).reverse)+(1+(output A).length)^2) ≤ (51002*C)*(1+(input A).length)^2:=by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input A).reverse)≤51000*(1+(input A).length)^2 at hclock
  have hh:(1+(input A).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
   (TM2.init rawSlot (input A).reverse)+(1+(output A).length)^2≤51002*(1+(input A).length)^2:=by omega
  exact (Nat.mul_le_mul_left C hh).trans_eq (by ring)
 exact runs_mono h hf hf
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixFirstColumn
