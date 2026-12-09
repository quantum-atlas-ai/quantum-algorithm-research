import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrontier
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainderDefs
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Compress an actual deterministic classical stretch inside a first-hit
frontier. The no-hit condition concerns every genuine proper source prefix;
it must be discharged from the fixed callee's labels by its concrete caller.
No uniform duration is assumed across different incoming tape contents.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.FrontierCalls


private theorem actual_run_one {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n) :
    HybridController.run P B 1 c=step P B c := by
  change (step P B c).flatMap (fun first =>
    [Frontier.appendReceipt first (Frontier.emptyReceipt first.last)])=step P B c
  simp only [Frontier.appendReceipt_empty_right,List.flatMap_singleton']

theorem classicalReceipt_append {pc bankCount n : ℕ}
    (middle last : TapeConfig pc bankCount) (X : Operator (Dimension n))
    (a b priceA priceB : ℕ) :
    Frontier.appendReceipt (classicalReceipt middle X a priceA)
        (classicalReceipt last X b priceB)=
      classicalReceipt last X (a+b) (priceA+priceB) := by
  simp only [Frontier.appendReceipt,classicalReceipt,Charge.add,List.replicate_add]

/-- An actual classical source run reaches this first-hit frontier at its own
exact duration, even when its duration depends on its incoming tapes. Every
proper prefix is checked; merely exhibiting the endpoint would be insufficient.
The target's later continuation is not run or padded by this theorem. -/
theorem classical_first_hit {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (ticks extra : ℕ) (first last : TapeConfig pc bankCount)
    (X : Operator (Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) ticks first=some last)
    (hl : last.l≠none)
    (hNoHit : ∀ j<ticks,∀ d : TapeConfig pc bankCount,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) j first=some d →
        hit ⟨d,X,.running⟩=false)
    (hHit : hit ⟨last,X,.running⟩=true) :
    Frontier.run P B hit (ticks+extra) ⟨first,X,.running⟩=
      [⟨ticks,classicalReceipt last X ticks
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) ticks first)⟩] := by
  induction ticks generalizing first with
  | zero =>
    have he : first=last := Option.some.inj hr
    subst first
    simpa only [Nat.zero_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,classicalReceipt,Frontier.emptyReceipt,List.replicate_zero]
      using Frontier.run_of_hit P B hit extra ⟨last,X,.running⟩ hHit
  | succ ticks ih =>
    cases hs : Turing.TM2.step (classicalCode P) first with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none,reduceCtorEq] at hr
    | some next =>
      have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) ticks next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      have hnext : next.l≠none := source_live (classicalCode P) ticks next last hn hl
      have hOne : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) 1 first=some next := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one] using hs
      have hStep : step P B ⟨first,X,.running⟩=
          [classicalReceipt next X 1
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) 1 first)] := by
        rw [←actual_run_one P B ⟨first,X,.running⟩]
        exact classical_run P B 1 first next X hOne hnext
      have hNoHitNext : ∀ j<ticks,∀ d : TapeConfig pc bankCount,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) j next=some d →
            hit ⟨d,X,.running⟩=false := by
        intro j hj d hd
        apply hNoHit (j+1) (by omega) d
        simpa only [show j+1=1+j by omega,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hOne,Option.bind_some] using hd
      have hTail := ih next hn hNoHitNext
      have h0 : hit ⟨first,X,.running⟩=false := hNoHit 0 (by omega) first rfl
      simp only [Nat.succ_add]
      rw [Frontier.run]
      simp only [h0,Bool.false_eq_true,if_false,hStep,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      change (Frontier.run P B hit (ticks+extra) ⟨next,X,.running⟩).map _ = _
      rw [hTail]
      simp only [List.map_cons,List.map_nil,Frontier.lift]
      rw [classicalReceipt_append]
      have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) (ticks+1) first=
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) 1 first+
            Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) ticks next := by
        simpa only [Nat.one_add] using
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add (classicalCode P) 1 ticks first next hOne
      rw [show 1+ticks=ticks+1 by omega,←hclock]

/-- Prefix a later frontier leaf by a real, already paid classical segment. -/
def prepend {pc bankCount n : ℕ} (ticks : ℕ) (receipt : Execution pc bankCount n)
    (u : Frontier.Leaf pc bankCount n) : Frontier.Leaf pc bankCount n :=
  ⟨ticks+u.elapsed,Frontier.appendReceipt receipt u.receipt⟩

theorem prepend_zero {pc bankCount n : ℕ} (c : Configuration pc bankCount n)
    (u : Frontier.Leaf pc bankCount n) : prepend 0 (Frontier.emptyReceipt c) u=u := by
  cases u with
  | mk elapsed receipt =>
    simp only [prepend,Nat.zero_add,Frontier.appendReceipt_empty_left]

theorem lift_prepend {pc bankCount n : ℕ} (first receipt : Execution pc bankCount n)
    (ticks : ℕ) (u : Frontier.Leaf pc bankCount n) :
    Frontier.lift first (prepend ticks receipt u)=
      prepend (ticks+1) (Frontier.appendReceipt first receipt) u := by
  simp only [Frontier.lift,prepend]
  rw [show ticks+u.elapsed+1=(ticks+1)+u.elapsed by omega,
    ←Frontier.appendReceipt_assoc]

/-- A long classical segment may end before the final cut. Resume the exact
remaining frontier there; neither a final hit nor absorbing behavior at the
callee return is required. Every original proper prefix must avoid the cut. -/
theorem classical_prefix {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (ticks extra : ℕ) (first last : TapeConfig pc bankCount)
    (X : Operator (Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) ticks first=some last)
    (hl : last.l≠none)
    (hNoHit : ∀ j<ticks,∀ d : TapeConfig pc bankCount,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) j first=some d →
        hit ⟨d,X,.running⟩=false) :
    Frontier.run P B hit (ticks+extra) ⟨first,X,.running⟩=
      (Frontier.run P B hit extra ⟨last,X,.running⟩).map
        (prepend ticks (classicalReceipt last X ticks
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) ticks first))) := by
  induction ticks generalizing first with
  | zero =>
    have he : first=last := Option.some.inj hr
    subst first
    have hid : prepend 0 (classicalReceipt last X 0
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) 0 last))=id := by
      funext u
      exact prepend_zero ⟨last,X,.running⟩ u
    simp only [Nat.zero_add,hid,List.map_id]
  | succ ticks ih =>
    cases hs : Turing.TM2.step (classicalCode P) first with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none,reduceCtorEq] at hr
    | some next =>
      have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) ticks next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      have hnext : next.l≠none := source_live (classicalCode P) ticks next last hn hl
      have hOne : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) 1 first=some next := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one] using hs
      have hStep : step P B ⟨first,X,.running⟩=
          [classicalReceipt next X 1
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) 1 first)] := by
        rw [←actual_run_one P B ⟨first,X,.running⟩]
        exact classical_run P B 1 first next X hOne hnext
      have hNoHitNext : ∀ j<ticks,∀ d : TapeConfig pc bankCount,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) j next=some d →
            hit ⟨d,X,.running⟩=false := by
        intro j hj d hd
        apply hNoHit (j+1) (by omega) d
        simpa only [show j+1=1+j by omega,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hOne,Option.bind_some] using hd
      have hTail := ih next hn hNoHitNext
      have h0 : hit ⟨first,X,.running⟩=false := hNoHit 0 (by omega) first rfl
      simp only [Nat.succ_add]
      rw [Frontier.run]
      simp only [h0,Bool.false_eq_true,if_false,hStep,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      change (Frontier.run P B hit (ticks+extra) ⟨next,X,.running⟩).map _ = _
      rw [hTail,List.map_map]
      congr 1
      funext u
      simp only [Function.comp_def]
      rw [lift_prepend,classicalReceipt_append]
      have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) (ticks+1) first=
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) 1 first+
            Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (classicalCode P) ticks next := by
        simpa only [Nat.one_add] using
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add (classicalCode P) 1 ticks first next hOne
      rw [show 1+ticks=ticks+1 by omega,←hclock]

/-- A proper prefix of a live-ending classical source run cannot already be
at a shadow halt. This covers cuts consisting of ordinary interactions; a
classical pack label instead needs the actual callee-label separation proof. -/
theorem source_prefix_code_ne_halt {pc bankCount : ℕ} (P : Program pc bankCount)
    (ticks : ℕ) (first last : TapeConfig pc bankCount)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) ticks first=some last) (hl : last.l≠none)
    (j : ℕ) (hj : j<ticks) (d : TapeConfig pc bankCount)
    (hd : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) j first=some d)
    (q : Fin pc) (hq : d.l=some q) : classicalCode P q≠.halt := by
  intro hhalt
  have hsplit : j+(ticks-j)=ticks := by omega
  have hrest : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) (ticks-j) d=some last := by
    have hh := hr
    rw [←hsplit,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hd,Option.bind_some] at hh
    exact hh
  have hstep : Turing.TM2.step (classicalCode P) d=some ⟨none,d.var,d.stk⟩ := by
    rcases d with ⟨l,v,S⟩
    change l=some q at hq
    subst l
    simp only [Turing.TM2.step,hhalt,Turing.TM2.stepAux]
  cases hrem : ticks-j with
  | zero => omega
  | succ k =>
    have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) k ⟨none,d.var,d.stk⟩=some last := by
      have hh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) (k+1) d=some last := by
        simpa only [hrem] using hrest
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hstep,Option.bind_some] using hh
    exact source_live (classicalCode P) k _ last hn hl rfl

theorem noHit_of_shadow_halt {pc bankCount n : ℕ} (P : Program pc bankCount)
    (hit : Configuration pc bankCount n → Bool) (ticks : ℕ)
    (first last : TapeConfig pc bankCount) (X : Operator (Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) ticks first=some last) (hl : last.l≠none)
    (hcut : ∀ d : TapeConfig pc bankCount,hit ⟨d,X,.running⟩=true →
      ∃ q,d.l=some q ∧ classicalCode P q=.halt) :
    ∀ j<ticks,∀ d : TapeConfig pc bankCount,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (classicalCode P) j first=some d → hit ⟨d,X,.running⟩=false := by
  intro j hj d hd
  cases hh : hit ⟨d,X,.running⟩ with
  | false => rfl
  | true =>
    obtain ⟨q,hq,hhalt⟩ := hcut d hh
    exact False.elim (source_prefix_code_ne_halt P ticks first last hr hl j hj d hd q hq hhalt)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.FrontierCalls
