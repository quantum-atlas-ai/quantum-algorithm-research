import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController
open Matrix Turing


/-- A stopped TM2 configuration cannot return to a live label. -/
theorem source_live {pc bankCount : ℕ}
    (M : Fin pc → TM2.Stmt (fun _ : Fin bankCount => Bool) (Fin pc) Local)
    (t : ℕ) (first last : TapeConfig pc bankCount)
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

/-- The unique execution receipt of a purely classical segment. -/
def classicalReceipt {pc bankCount n : ℕ} (last : TapeConfig pc bankCount)
    (X : Operator (Dimension n)) (ticks price : ℕ) : Execution pc bankCount n :=
  ⟨⟨last,X,.running⟩,{classical := price},List.replicate ticks .classical⟩

theorem step_classical {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (q : Fin pc) (v : Local)
    (S : Fin bankCount → Bits) (X : Operator (Dimension n))
    (body : TM2.Stmt (fun _ : Fin bankCount => Bool) (Fin pc) Local)
    (hc : P.code q=.classical body) :
    step P B ⟨⟨some q,v,S⟩,X,.running⟩ =
      [classicalReceipt (TM2.stepAux body v S) X 1
        (1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock body v S)] := by
  simp [step,single,classicalReceipt,classicalCode,hc,TM2.step]

/-- A successful shadow run ending at a live continuation is genuinely
classical throughout: every nonclassical shadow instruction halts, so it
cannot be crossed by such a run. No extra prefix-code certificate is needed.
The actual quantum operator is untouched; every tick and sweep is preserved. -/
theorem classical_run {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (t : ℕ)
    (first last : TapeConfig pc bankCount) (X : Operator (Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t first=some last)
    (hl : last.l≠none) :
    run P B t ⟨first,X,.running⟩ =
      [classicalReceipt last X t
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) t first)] := by
  induction t generalizing first with
  | zero =>
    have he : first=last := Option.some.inj hr
    subst first
    rfl
  | succ t ih =>
    rcases first with ⟨l,v,S⟩
    cases l with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr
    | some q =>
      cases hc : P.code q with
      | classical body =>
        let next := TM2.stepAux body v S
        have hs : TM2.step (classicalCode P) ⟨some q,v,S⟩=some next := by
          simp [TM2.step,classicalCode,hc,next]
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t next=some last := by
          simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
        have ht := ih next hn
        dsimp only [next] at ht
        rw [run,step_classical P B q v S X body hc]
        simp [classicalReceipt,ht,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs,classicalCode,hc,
          Charge.add,List.replicate_succ]
        rfl
      | coin destination continuation =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)
      | forward continuation =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)
      | backward continuation =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)
      | known tag continuation =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)
      | measure zero one =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)
      | note mark continuation =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)
      | halt accepted =>
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,classicalCode,hc,TM2.stepAux] using hr
        exact False.elim (source_live (classicalCode P) t _ last hn hl rfl)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly
open Turing


def classicalCode {Bank Label : Type} (P : Program Bank Label) :
    Label → TM2.Stmt (fun _ : Bank => Bool) Label Local := fun q =>
  match P.code q with
  | .classical body => body
  | _ => .halt

def renamedProgram {Bank Bank' Label Label' : Type}
    (banks : Bank ≃ Bank') (labels : Label ≃ Label')
    (M : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local) :
    Label' → TM2.Stmt (fun _ : Bank' => Bool) Label' Local := fun q =>
  mapStmt banks labels (M (labels.symm q))

theorem map_step {Bank Bank' Label Label' : Type}
    [DecidableEq Bank] [DecidableEq Bank']
    (banks : Bank ≃ Bank') (labels : Label ≃ Label')
    (M : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (c : TM2.Cfg (fun _ : Bank => Bool) Label Local) :
    TM2.step (renamedProgram banks labels M) (mapConfig banks labels c) =
      (TM2.step M c).map (mapConfig banks labels) := by
  rcases c with ⟨q,v,S⟩
  cases q with
  | none => rfl
  | some q =>
    simp only [TM2.step,mapConfig,Option.map_some,renamedProgram,
      Equiv.symm_apply_apply,mapStmt_step]

theorem map_run {Bank Bank' Label Label' : Type}
    [DecidableEq Bank] [DecidableEq Bank']
    (banks : Bank ≃ Bank') (labels : Label ≃ Label')
    (M : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (t : ℕ) (c : TM2.Cfg (fun _ : Bank => Bool) Label Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (renamedProgram banks labels M) t (mapConfig banks labels c) =
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M t c).map (mapConfig banks labels) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,map_step,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun]
    cases hs : TM2.step M c with
    | none => rfl
    | some next => simpa only [Option.map_some,Option.bind_some] using ih next

theorem map_clock {Bank Bank' Label Label' : Type}
    [DecidableEq Bank] [DecidableEq Bank']
    (banks : Bank ≃ Bank') (labels : Label ≃ Label')
    (M : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (t : ℕ) (c : TM2.Cfg (fun _ : Bank => Bool) Label Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (renamedProgram banks labels M) t (mapConfig banks labels c) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rcases c with ⟨q,v,S⟩
    cases q with
    | none => rfl
    | some q =>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,mapConfig,Option.map_some,
        renamedProgram,Equiv.symm_apply_apply]
      rw [mapStmt_step,mapStmt_clock]
      exact congrArg (fun z => 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (M q) v S+z) (ih _)

theorem lower_classical_code {Bank Label : Type} [Fintype Bank] [Fintype Label]
    (P : Program Bank Label) :
    HybridController.classicalCode P.lower =
      renamedProgram (Fintype.equivFin Bank) (Fintype.equivFin Label) (classicalCode P) := by
  funext q
  dsimp [HybridController.classicalCode,Program.lower,renamedProgram,classicalCode]
  cases P.code ((Fintype.equivFin Label).symm q) <;> rfl

/-- Actual symbolic source runs transport to the frozen interactive backend
without an extra code-range hypothesis, quantum operation or sweep factor. -/
theorem lower_classical_run {Bank Label : Type}
    [Fintype Bank] [Fintype Label] [DecidableEq Bank]
    (P : Program Bank Label) (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (t : ℕ) (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (X : Qatlib.Foundations.PureStateMath.Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) t first=some last) (hl : last.l≠none) :
    HybridController.run P.lower B t
      ⟨mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label) first,X,.running⟩ =
      [HybridController.classicalReceipt
        (mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label) last) X t
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) t first)] := by
  let banks := Fintype.equivFin Bank
  let labels := Fintype.equivFin Label
  have hr' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (HybridController.classicalCode P.lower) t
      (mapConfig banks labels first)=some (mapConfig banks labels last) := by
    rw [lower_classical_code,map_run,hr]
    rfl
  have hl' : (mapConfig banks labels last).l≠none := by
    intro h
    apply hl
    change last.l.map labels=none at h
    exact Option.map_eq_none_iff.mp h
  have h := HybridController.classical_run P.lower B t _ _ X hr' hl'
  rw [lower_classical_code,map_clock] at h
  exact h

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController
open Matrix

theorem Charge.add_assoc (a b c : Charge) : (a.add b).add c=a.add (b.add c) := by
  cases a; cases b; cases c
  simp [Charge.add,Nat.add_assoc]

/-- Exact concatenation of reached execution segments and their paid ledgers. -/
theorem run_add {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (a b : ℕ) (c : Configuration pc bankCount n) :
    run P B (a+b) c = (run P B a c).flatMap fun first =>
      (run P B b first.last).map fun rest =>
        ⟨rest.last,first.charge.add rest.charge,first.events++rest.events⟩ := by
  induction a generalizing c with
  | zero =>
    simp only [Nat.zero_add,run,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have hid : (fun rest : Execution pc bankCount n =>
        (⟨rest.last,({} : Charge).add rest.charge,[]++rest.events⟩ : Execution pc bankCount n))=id := by
      funext rest
      cases rest with
      | mk last charge events =>
        cases charge
        simp [Charge.add]
    rw [hid,List.map_id]
  | succ a ih =>
    simp only [Nat.succ_add,run,ih,List.flatMap_assoc,List.map_flatMap,
      List.flatMap_map,List.map_map,Function.comp_def]
    congr 1
    funext first
    congr 1
    funext middle
    congr 1
    funext last
    simp [Charge.add_assoc,List.append_assoc]

/-- Padding after a real halt is an absorbing zero-charge segment. -/
theorem run_stopped {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (t : ℕ) (c : Configuration pc bankCount n)
    (hc : c.stop≠.running) : run P B t c=[⟨c,{},[]⟩] := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run,step,hc,ih,Charge.add]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController
