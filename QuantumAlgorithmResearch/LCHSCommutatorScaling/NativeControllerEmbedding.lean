import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerExecution
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! A paid classical segment can be embedded under an arbitrary protected
stack frame. Only classical source instructions must match the target code.
The live end of the source run prevents crossing any nonclassical shadow halt.
This leaves issue/done labels available for the enclosing controller to override.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerEmbedding
open Turing


abbrev Local := HybridController.Local
abbrev Bits := List Bool

def frameConfig {K L : Type} {pc bankCount : ℕ}
    (E : (K → Bits) → Fin bankCount → Bits) (labels : L → Fin pc)
    (c : TM2.Cfg (fun _ : K => Bool) L Local) :
    HybridController.TapeConfig pc bankCount :=
  ⟨c.l.map labels,c.var,E c.stk⟩

/-- Every actual operand is read from its source port; arbitrary other target
stacks remain in E and need not be short or lie in the bank map's image. -/
theorem mapStmt_step_frame {K L : Type} [DecidableEq K] {pc bankCount : ℕ}
    (banks : K → Fin bankCount) (labels : L → Fin pc)
    (E : (K → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=
      Function.update (E S) (banks k) bits)
    (q : TM2.Stmt (fun _ : K => Bool) L Local) (v : Local) (S : K → Bits) :
    TM2.stepAux (NativeControllerAssembly.mapStmt banks labels q) v (E S)=
      frameConfig E labels (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,TM2.stepAux,hE,←hupdate]
      using ih v (Function.update S k (f v::S k))
  | peek k f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,TM2.stepAux,hE]
      using ih (f v (S k).head?) S
  | pop k f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,TM2.stepAux,hE,←hupdate]
      using ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,TM2.stepAux] using ih (f v) S
  | branch f a b iha ihb =>
    cases h : f v
    · simpa only [NativeControllerAssembly.mapStmt,TM2.stepAux,h,cond_false]
        using ihb v S
    · simpa only [NativeControllerAssembly.mapStmt,TM2.stepAux,h,cond_true]
        using iha v S
  | goto f => rfl
  | halt => rfl

/-- Source sweep clocks are preserved exactly, with no size factor from a
protected external stack and no requirement that the bank map be onto. -/
theorem mapStmt_clock_frame {K L : Type} [DecidableEq K] {pc bankCount : ℕ}
    (banks : K → Fin bankCount) (labels : L → Fin pc)
    (E : (K → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=
      Function.update (E S) (banks k) bits)
    (q : TM2.Stmt (fun _ : K => Bool) L Local) (v : Local) (S : K → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (NativeControllerAssembly.mapStmt banks labels q) v (E S)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock q v S := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hE,←hupdate]
      using congrArg (fun n => 2*(S k).length+3+n)
        (ih v (Function.update S k (f v::S k)))
  | peek k f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hE]
      using congrArg (fun n => 2*(S k).length+2+n) (ih (f v (S k).head?) S)
  | pop k f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hE,←hupdate]
      using congrArg (fun n => (S k).length+(S k).tail.length+2+n)
        (ih (f v (S k).head?) (Function.update S k (S k).tail))
  | load f q ih =>
    simpa only [NativeControllerAssembly.mapStmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock] using ih (f v) S
  | branch f a b iha ihb =>
    cases h : f v
    · simpa only [NativeControllerAssembly.mapStmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,h,Bool.false_eq_true,ite_false]
        using ihb v S
    · simpa only [NativeControllerAssembly.mapStmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,h,ite_true]
        using iha v S
  | goto f => rfl
  | halt => rfl

def classicalProjection {K L : Type}
    (M : L → NativeControllerAssembly.Instruction K L) :
    L → TM2.Stmt (fun _ : K => Bool) L Local := fun l =>
  match M l with
  | .classical body => body
  | _ => .halt

private theorem source_live {K L : Type} [DecidableEq K]
    (M : L → TM2.Stmt (fun _ : K => Bool) L Local) (t : ℕ)
    (first last : TM2.Cfg (fun _ : K => Bool) L Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M t first=some last) (hl : last.l≠none) :
    first.l≠none := by
  intro hf
  cases t with
  | zero =>
    have he : first=last := Option.some.inj hr
    exact hl (he ▸ hf)
  | succ t =>
    rcases first with ⟨q,v,S⟩
    change q=none at hf
    subst q
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr

private theorem first_classical {K L : Type} [DecidableEq K]
    (M : L → NativeControllerAssembly.Instruction K L) (t : ℕ)
    (q : L) (v : Local) (S : K → Bits)
    (last : TM2.Cfg (fun _ : K => Bool) L Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalProjection M) (t+1) ⟨some q,v,S⟩=some last)
    (hl : last.l≠none) :
    ∃ body,M q=.classical body := by
  cases hM : M q
  case classical body => exact ⟨body,rfl⟩
  all_goals
    have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalProjection M) t ⟨none,v,S⟩=some last := by
      simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalProjection,hM,TM2.stepAux] using hr
    exact False.elim (source_live (classicalProjection M) t _ last hn hl rfl)

/-- Matching is needed only for actual classical instructions. No equation is
assumed at a source issue/done label, whose shadow instruction is halt. -/
theorem live_projection_run {K L : Type} [DecidableEq K] {pc bankCount : ℕ}
    (M : L → NativeControllerAssembly.Instruction K L)
    (P : HybridController.Program pc bankCount)
    (banks : K → Fin bankCount) (labels : L → Fin pc)
    (E : (K → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=
      Function.update (E S) (banks k) bits)
    (hcode : ∀ l body,M l=.classical body →
      P.code (labels l)=.classical (NativeControllerAssembly.mapStmt banks labels body))
    (t : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) L Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalProjection M) t first=some last)
    (hl : last.l≠none) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (HybridController.classicalCode P) t (frameConfig E labels first)=
        some (frameConfig E labels last) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (HybridController.classicalCode P) t (frameConfig E labels first)=
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalProjection M) t first := by
  induction t generalizing first with
  | zero =>
    have he : first=last := Option.some.inj hr
    subst first
    exact ⟨rfl,rfl⟩
  | succ t ih =>
    rcases first with ⟨q,v,S⟩
    cases q with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr
    | some q =>
      obtain ⟨body,hM⟩ := first_classical M t q v S last hr hl
      let next := TM2.stepAux body v S
      have hs : TM2.step (classicalProjection M) ⟨some q,v,S⟩=some next := by
        simp only [TM2.step,classicalProjection,hM,next]
      have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalProjection M) t next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      obtain ⟨hRun,hClock⟩ := ih next hn
      have hP := hcode q body hM
      have hsP : TM2.step (HybridController.classicalCode P)
          (frameConfig E labels ⟨some q,v,S⟩)=some (frameConfig E labels next) := by
        change some (TM2.stepAux (HybridController.classicalCode P (labels q)) v (E S))=_
        rw [show HybridController.classicalCode P (labels q)=
          NativeControllerAssembly.mapStmt banks labels body by
            simp only [HybridController.classicalCode,hP]]
        exact congrArg some (mapStmt_step_frame banks labels E hE hupdate body v S)
      constructor
      · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hsP,Option.bind_some] using hRun
      · dsimp only [frameConfig,Option.map_some] at hsP
        simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,frameConfig,Option.map_some,hsP,hs,
          HybridController.classicalCode,hP,classicalProjection,hM]
        rw [mapStmt_clock_frame banks labels E hE hupdate body v S]
        exact congrArg (fun z => 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock body v S+z) hClock

/-- The actual target interaction run is a singleton classical receipt with
the original exact tick count, untouched X, and exact source sweep cost. This
does not require matching at any nonclassical source label or its exit override. -/
theorem classical_run_frame {K L : Type} [DecidableEq K] {pc bankCount n : ℕ}
    (M : L → NativeControllerAssembly.Instruction K L)
    (P : HybridController.Program pc bankCount)
    (banks : K → Fin bankCount) (labels : L → Fin pc)
    (E : (K → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=
      Function.update (E S) (banks k) bits)
    (hcode : ∀ l body,M l=.classical body →
      P.code (labels l)=.classical (NativeControllerAssembly.mapStmt banks labels body))
    (B : Matrix (Reg n) (Reg n) ℂ) (t : ℕ)
    (first last : TM2.Cfg (fun _ : K => Bool) L Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalProjection M) t first=some last)
    (hl : last.l≠none) :
    HybridController.run P B t ⟨frameConfig E labels first,X,.running⟩=
      [HybridController.classicalReceipt (frameConfig E labels last) X t
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalProjection M) t first)] := by
  obtain ⟨hr',hc⟩ := live_projection_run M P banks labels E hE hupdate hcode t first last hr hl
  have hl' : (frameConfig E labels last).l≠none := by
    intro h
    apply hl
    change last.l.map labels=none at h
    exact Option.map_eq_none_iff.mp h
  have hh := HybridController.classical_run P B t _ _ X hr' hl'
  rw [hc] at hh
  exact hh

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerEmbedding
