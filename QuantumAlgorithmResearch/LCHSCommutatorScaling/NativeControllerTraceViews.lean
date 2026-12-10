import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerInitializationTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTraceSegments
set_option backward.isDefEq.respectTransparency false
/-! Actual initialization contributes one trialBegin. The word parser ignores
that mark, while the attempt counter retains it. These selector identities
use actual event support, independently of quantum or public-price equality. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.TraceViews
open NativeController
open scoped Classical

def OnlyBegin (events : List Event) : Prop :=
  ∀ mark s,Event.note mark s∈events → mark=.trialBegin

theorem only_begin_tail (x : Event) (xs : List Event)
    (h : OnlyBegin (x::xs)) : OnlyBegin xs := by
  intro mark s hs
  exact h mark s (List.mem_cons_of_mem x hs)

theorem skip_only_begin (xs ys : List Event) (h : OnlyBegin xs) :
    wordSegments (xs++ys)=wordSegments ys ∧
    actualReadouts (xs++ys)=actualReadouts ys ∧
    labelHistory (xs++ys)=labelHistory ys ∧
    setupSnapshots (xs++ys)=setupSnapshots ys := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    have hi := ih (only_begin_tail x xs h)
    cases x with
    | note mark s =>
      have hm := h mark s (List.mem_cons_self ..)
      subst mark
      simpa [wordSegments,actualReadouts,labelHistory,setupSnapshots] using hi
    | _ => simpa [wordSegments,actualReadouts,labelHistory,setupSnapshots] using hi

theorem attempts_append (xs ys : List Event) :
    attempts (xs++ys)=attempts xs+attempts ys := by
  simp only [attempts,List.filter_append,List.length_append]

theorem attempts_note_events (xs : List Event) :
    attempts xs=((InitializationTrace.noteEvents xs).filter
      (fun e => decide (e.1=Mark.trialBegin))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | note mark s => cases mark <;> simpa [attempts,InitializationTrace.noteEvents] using ih
    | _ => simpa [attempts,InitializationTrace.noteEvents] using ih

theorem only_begin_of_one (n : ℕ) (S : Store) (xs : List Event)
    (h : InitializationTrace.OneBegin n S xs) : OnlyBegin xs := by
  intro mark s hs
  have hm : (mark,s)∈InitializationTrace.noteEvents xs := by
    simp only [InitializationTrace.noteEvents,List.mem_filterMap]
    exact ⟨Event.note mark s,hs,rfl⟩
  rw [h.2] at hm
  exact congrArg Prod.fst (List.mem_singleton.mp hm)

theorem one_begin_views (n : ℕ) (S : Store) (xs ys : List Event)
    (h : InitializationTrace.OneBegin n S xs) :
    wordSegments (xs++ys)=wordSegments ys ∧
    actualReadouts (xs++ys)=actualReadouts ys ∧
    labelHistory (xs++ys)=labelHistory ys ∧
    setupSnapshots (xs++ys)=setupSnapshots ys ∧
    attempts (xs++ys)=1+attempts ys := by
  obtain ⟨hw,hr,hl,hs⟩ := skip_only_begin xs ys (only_begin_of_one n S xs h)
  refine ⟨hw,hr,hl,hs,?_⟩
  rw [attempts_append,attempts_note_events,h.2]
  rfl

theorem no_notes_attempts (xs : List Event) (h : NativeDispatch.Trace.NoNotes xs) :
    attempts xs=0 := by
  rw [attempts_note_events,InitializationTrace.no_notes_note_events xs h]
  rfl

theorem no_notes_attempts_append (xs ys : List Event)
    (h : NativeDispatch.Trace.NoNotes xs) : attempts (xs++ys)=attempts ys := by
  rw [attempts_append,no_notes_attempts xs h,Nat.zero_add]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.TraceViews
