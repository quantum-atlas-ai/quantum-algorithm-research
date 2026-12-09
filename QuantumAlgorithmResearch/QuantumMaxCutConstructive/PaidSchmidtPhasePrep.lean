import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual numerator and denominator preparation from one Gaussian codec.
The square source retains both original squares. Their physical banks feed
the complete addition program, and a handoff appends the denominator to the
actual square output. Arithmetic residues remain for paid caller cleanup. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhasePrep
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley
inductive Slot where
 | square (k : PaidGaussianSquareSource.Slot) | addition (k : PaidFractionAdditionFromCodecs.Slot) | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | square (l : PaidGaussianSquareSource.Label) | addition (l : PaidFractionAdditionFromCodecs.Label) | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.square default⟩
abbrev Local := PaidGaussianSquareSource.Local × PaidFractionAdditionFromCodecs.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev inputSlot : Slot := .square PaidGaussianSquareSource.inputSlot
abbrev outputSlot : Slot := .handoff .input
def addCode : PaidFractionAdditionFromCodecs.Slot→Slot
 | .first=>.square (PaidGaussianSquareSource.squareKey false) | .second=>.square (PaidGaussianSquareSource.squareKey true)
 | k=>.addition k
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.square PaidGaussianSquareSource.outputSlot | .second=>.addition PaidFractionAdditionFromCodecs.outputSlot | k=>.handoff k
def getSquare (v : Local) := v.1
def putSquare (v : Local) (w : PaidGaussianSquareSource.Local) : Local := (w,v.2)
def getAdd (v : Local) := v.2.1
def putAdd (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .square l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.square Label.square (.addition default) getSquare putSquare (PaidGaussianSquareSource.program l)
 | .addition l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt addCode Label.addition (.handoff default) getAdd putAdd (PaidFractionAdditionFromCodecs.program l)
 | .handoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.handoff .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt
def initial (z : Gaussian) : Config := TM2.init inputSlot (GaussianCodec.encode z).reverse
noncomputable def squareState (z : Gaussian) : Slot→Bits | .square k=>PaidGaussianSquareSource.finalState z k | _=>[]
noncomputable def afterAdd (z : Gaussian) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame addCode (squareState z) (PaidFractionAdditionFromCodecs.finalState (PaidGaussianSquareSource.xx z) (PaidGaussianSquareSource.yy z))
noncomputable def finalState (z : Gaussian) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handCode (afterAdd z)
 (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (SchmidtPhaseData.prepOutput z).reverse)
def budget (z : Gaussian) := PaidGaussianSquareSource.budget z + PaidFractionAdditionFromCodecs.budget (PaidGaussianSquareSource.xx z) (PaidGaussianSquareSource.yy z) +
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (GaussianCodec.encode (square z)).reverse
  (RedundantGridTable.encode (SchmidtPhaseData.denominator z)).reverse + 1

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

theorem square_bank (z : Gaussian) (b : Bool) : PaidGaussianSquareSource.finalState z (PaidGaussianSquareSource.squareKey b)=
 (RedundantGridTable.encode (if b then PaidGaussianSquareSource.yy z else PaidGaussianSquareSource.xx z)).reverse := by
 unfold PaidGaussianSquareSource.finalState
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside PaidGaussianSquareSource.joinCode _ _ _ (by intro k;cases k <;> simp [PaidGaussianSquareSource.joinCode,PaidGaussianSquareSource.squareKey])]
 unfold PaidGaussianSquareSource.afterAdd
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside PaidGaussianSquareSource.addCode _ _ _ (by intro k;cases k <;> simp [PaidGaussianSquareSource.addCode,PaidGaussianSquareSource.squareKey])]
 unfold PaidGaussianSquareSource.afterCopy
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside PaidGaussianSquareSource.copyCode _ _ _ (by intro k;simp only [PaidGaussianSquareSource.copyCode];split_ifs <;> simp [PaidGaussianSquareSource.squareKey])]
 cases b
 · change PaidGaussianSquareSource.afterSub z (PaidGaussianSquareSource.subCode PaidFractionSubtraction.sourceXSlot)=_
   rw [PaidGaussianSquareSource.afterSub,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ PaidGaussianSquareSource.subCode_inj]
   exact PaidFractionSubtraction.sourceX _ _
 · change PaidGaussianSquareSource.afterSub z (PaidGaussianSquareSource.subCode PaidFractionSubtraction.sourceYSlot)=_
   rw [PaidGaussianSquareSource.afterSub,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ PaidGaussianSquareSource.subCode_inj]
   exact PaidFractionSubtraction.sourceY _ _

private theorem addCode_inj : Function.Injective addCode := by
 intro a b h;cases a <;> cases b <;> simp_all [addCode,PaidGaussianSquareSource.squareKey]
private theorem handCode_inj : Function.Injective handCode := by
 intro a b h;cases a <;> cases b <;> simp_all [handCode,PaidGaussianSquareSource.outputSlot,PaidFractionAdditionFromCodecs.outputSlot]

private theorem square_call (z : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z) ⟨some (.addition default),default,squareState z⟩ (PaidGaussianSquareSource.budget z) := by
 refine lift Slot.square (fun _ _ h=>Slot.square.inj h) Label.square (.addition default)
  getSquare putSquare (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidGaussianSquareSource.program (fun _=>rfl) _ _ _ _ default _ (PaidGaussianSquareSource.source_exec z) ?_ ?_ ?_
 · intro k
   by_cases hk:k=PaidGaussianSquareSource.inputSlot
   · subst k; simp [inputSlot]
   · simp [inputSlot,hk]
 · intro k;rfl
 · intro k hk;cases k with
   | square j=>exact (hk j rfl).elim
   | addition j=>simp [squareState,inputSlot]
   | handoff j=>simp [squareState,inputSlot]

private theorem add_input (T : PaidGaussianSquareSource.Slot→Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (hx:T (PaidGaussianSquareSource.squareKey false)=(RedundantGridTable.encode x).reverse)
 (hy:T (PaidGaussianSquareSource.squareKey true)=(RedundantGridTable.encode y).reverse) :
 ∀ k, (fun j : Slot=>match j with | .square l=>T l | _=>[]) (addCode k)=(PaidFractionAdditionFromCodecs.initial x y).stk k := by
 intro k
 cases k with
 | temp b=>cases b <;> rfl
 | first=>exact hx
 | second=>exact hy
 | addition k=>rfl

private theorem add_call (z : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.addition default),default,squareState z⟩
  ⟨some (.handoff default),default,afterAdd z⟩ (PaidFractionAdditionFromCodecs.budget (PaidGaussianSquareSource.xx z) (PaidGaussianSquareSource.yy z)) := by
 refine lift addCode addCode_inj Label.addition (.handoff default) getAdd putAdd
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidFractionAdditionFromCodecs.program (fun _=>rfl) _ _ _ _ default _ (PaidFractionAdditionFromCodecs.source_exec (PaidGaussianSquareSource.xx z) (PaidGaussianSquareSource.yy z)) ?_ ?_ ?_
 · exact add_input (PaidGaussianSquareSource.finalState z) _ _ (square_bank z false) (square_bank z true)
 · intro k;exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ addCode_inj k
 · intro k hk;exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ k hk

private theorem square_output_preserved (z : Gaussian) : afterAdd z (.square PaidGaussianSquareSource.outputSlot)=
 (GaussianCodec.encode (square z)).reverse := by
 rw [afterAdd,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside addCode _ _ _ (by intro k;cases k <;> simp [addCode,PaidGaussianSquareSource.squareKey,PaidGaussianSquareSource.outputSlot])]
 exact PaidGaussianSquareSource.output z
private theorem denominator_output (z : Gaussian) : afterAdd z (.addition PaidFractionAdditionFromCodecs.outputSlot)=
 (RedundantGridTable.encode (SchmidtPhaseData.denominator z)).reverse := by
 change afterAdd z (addCode PaidFractionAdditionFromCodecs.outputSlot)=_
 rw [afterAdd,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ addCode_inj,PaidFractionAdditionFromCodecs.output]
 rfl

private theorem hand_input (T : Slot→Bits) (a b : Bits)
 (ha:T (.square PaidGaussianSquareSource.outputSlot)=a.reverse) (hb:T (.addition PaidFractionAdditionFromCodecs.outputSlot)=b.reverse)
 (h0:T (.handoff .tempFirst)=[]) (h1:T (.handoff .tempSecond)=[]) (h2:T outputSlot=[]) :
 ∀ k,T (handCode k)=PaidFractionMultiplicationAdditionHandoff.state a.reverse b.reverse [] [] [] k := by
 intro k;cases k <;> simp [handCode,PaidFractionMultiplicationAdditionHandoff.state,ha,hb,h0,h1,h2]

private theorem hand_call (z : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.handoff default),default,afterAdd z⟩
  ⟨some .done,default,finalState z⟩
  (PaidFractionMultiplicationAdditionHandoff.handoffBudget (GaussianCodec.encode (square z)).reverse
    (RedundantGridTable.encode (SchmidtPhaseData.denominator z)).reverse) := by
 have eh:=PaidFractionMultiplicationAdditionHandoff.source_exec (GaussianCodec.encode (square z)).reverse
  (RedundantGridTable.encode (SchmidtPhaseData.denominator z)).reverse
 simp only [←List.reverse_append] at eh
 refine lift handCode handCode_inj Label.handoff .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  _ _ _ _ default _ eh ?_ ?_ ?_
 · apply hand_input (afterAdd z) _ _ (square_output_preserved z) (denominator_output z)
   all_goals rw [afterAdd,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside addCode _ _ _ (by intro k;cases k <;> simp [addCode])];rfl
 · intro k;exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ handCode_inj k
 · intro k hk;exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ k hk

theorem source_exec (z : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z) ⟨none,default,finalState z⟩ (budget z) := by
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState z⟩ ⟨none,default,finalState z⟩ 1:=⟨1,rfl,le_rfl⟩
 exact ((square_call z).trans (add_call z)).trans (hand_call z) |>.trans ed

private theorem frame_output (T : Slot→Bits) (out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handCode T (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] out) outputSlot=out := by
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handCode T _ (handCode .input)=_
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ handCode_inj];rfl

theorem output_correct (z : Gaussian) : finalState z outputSlot=(SchmidtPhaseData.prepOutput z).reverse :=
 frame_output (afterAdd z) _

theorem budget_cubic (z : Gaussian) : budget z ≤ 10100000000000000*(1+(GaussianCodec.encode z).length)^3 := by
 let n:=(GaussianCodec.encode z).length
 have hz:=GaussianCodec.encode_bound z
 have hs:PaidGaussianSquareSource.budget z ≤ 10000000000000000*(1+n)^3:=
  (PaidGaussianSquareSource.budget_bound hz).trans (PaidGaussianSquareSource.inputBudget_cubic n)
 have hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*n+1) (PaidGaussianSquareSource.xx z):=by simpa only [PaidGaussianSquareSource.xx,two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 hz.1
 have hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*n+1) (PaidGaussianSquareSource.yy z):=by simpa only [PaidGaussianSquareSource.yy,two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 hz.2
 have ha:=PaidFractionAdditionFromCodecs.budget_bound hx hy
 have ho:=PaidGaussianSquareResources.output_length z
 have hd:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*n+4) (SchmidtPhaseData.denominator z):=by
  have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound hx hy
  change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*n+4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (PaidGaussianSquareSource.xx z) (PaidGaussianSquareSource.yy z))
  convert h using 1; omega
 have hdl:=RedundantGridTable.encode_length hd
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=64*n+88)
  (GaussianCodec.encode (square z)).reverse (RedundantGridTable.encode (SchmidtPhaseData.denominator z)).reverse
  (by simpa only [List.length_reverse] using ho) (by simp only [List.length_reverse];omega)
 have hp:1 ≤ (1+n)^3:=Nat.one_le_pow _ _ (by omega)
 unfold budget PaidFractionAdditionFromCodecs.inputBudget at *
 nlinarith only [hs,ha,hh,hp,Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhasePrep
