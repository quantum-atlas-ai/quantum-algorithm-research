import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatchTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerMask
set_option backward.isDefEq.respectTransparency false
/-! The frozen trace parsers recognize a complete actual word/readout block.
The support hypotheses are discharged by the independent paid dispatch trace
and public event-ledger proofs. They are not original-input caller promises.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.TraceSegments
open scoped Classical
abbrev NoNotes := NativeDispatch.Trace.NoNotes

theorem tail_no_notes (x : Event) (xs : List Event) (h : NoNotes (x::xs)) : NoNotes xs := by
  intro mark s hs
  exact h mark s (List.mem_cons_of_mem x hs)

theorem before_readout_append (xs ys : List Event) (h : NoNotes xs) :
    beforeReadout (xs++ys)=xs++beforeReadout ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := tail_no_notes x xs h
    have hi := ih ht
    have hc := congrArg (List.cons x) hi
    cases x with
    | note mark s => exact False.elim (h mark s (List.mem_cons_self ..))
    | _ => simpa [beforeReadout] using hc

theorem skip_no_notes (xs ys : List Event) (h : NoNotes xs) :
    wordSegments (xs++ys)=wordSegments ys ∧
    actualReadouts (xs++ys)=actualReadouts ys ∧
    labelHistory (xs++ys)=labelHistory ys ∧
    setupSnapshots (xs++ys)=setupSnapshots ys := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    have hi := ih (tail_no_notes x xs h)
    cases x with
    | note mark s => exact False.elim (h mark s (List.mem_cons_self ..))
    | _ => simpa [wordSegments,actualReadouts,labelHistory,setupSnapshots] using hi

def readoutPrefix (a b : Bool) : List Event :=
  [.measure [] a,.classical,.measure [true] b,.classical]

def readoutTail (s : Snapshot) (a b : Bool) : List Event :=
  readoutPrefix a b++[.note .readoutDone s,.classical]

theorem readout_prefix_no_notes (a b : Bool) : NoNotes (readoutPrefix a b) := by
  intro mark s
  simp [readoutPrefix]

def wordTrace (s finish : Snapshot) (events : List Event) (a b : Bool)
    (rest : List Event) : List Event :=
  .note .wordReady s::(events++(readoutTail finish a b++rest))

theorem label_before_readout (events : List Event) :
    (events.takeWhile fun e => !isReadoutEnd e)=beforeReadout events := by
  unfold beforeReadout
  congr 1
  funext e
  cases e <;> try rfl
  rename_i mark snapshot
  cases mark <;> rfl

theorem word_block_views (s finish : Snapshot) (events : List Event) (a b : Bool)
    (rest : List Event) (hn : NoNotes events) (hm : measurementEvents events=[]) :
    wordSegments (wordTrace s finish events a b rest)=
      (s,requestRecords events)::wordSegments rest ∧
    actualReadouts (wordTrace s finish events a b rest)=
      [([],a),([true],b)]::actualReadouts rest ∧
    labelHistory (wordTrace s finish events a b rest)=(a,b)::labelHistory rest ∧
    setupSnapshots (wordTrace s finish events a b rest)=setupSnapshots rest := by
  have hb := before_readout_append events (readoutTail finish a b++rest) hn
  have hs := skip_no_notes events (readoutTail finish a b++rest) hn
  have ht := skip_no_notes (readoutPrefix a b) ([.note .readoutDone finish,.classical]++rest)
    (readout_prefix_no_notes a b)
  have hbefore : beforeReadout (events++(readoutTail finish a b++rest))=
      events++readoutPrefix a b := by
    rw [hb]
    simp [beforeReadout,readoutTail,readoutPrefix]
  have hwords : wordSegments (events++(readoutTail finish a b++rest))=wordSegments rest := by
    rw [hs.1]
    simpa [readoutTail,List.append_assoc,wordSegments] using ht.1
  have hreadouts : actualReadouts (events++(readoutTail finish a b++rest))=actualReadouts rest := by
    rw [hs.2.1]
    simpa [readoutTail,List.append_assoc,actualReadouts] using ht.2.1
  have hlabels : labelHistory (events++(readoutTail finish a b++rest))=labelHistory rest := by
    rw [hs.2.2.1]
    simpa [readoutTail,List.append_assoc,labelHistory] using ht.2.2.1
  have hsetup : setupSnapshots (events++(readoutTail finish a b++rest))=setupSnapshots rest := by
    rw [hs.2.2.2]
    simpa [readoutTail,List.append_assoc,setupSnapshots] using ht.2.2.2
  have hmeasure : measurementEvents (events++readoutPrefix a b)=[([],a),([true],b)] := by
    have ha : measurementEvents (events++readoutPrefix a b)=
        measurementEvents events++measurementEvents (readoutPrefix a b) := by
      simp only [measurementEvents,List.filterMap_append]
    rw [ha,hm]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · change (s,requestRecords (beforeReadout (events++(readoutTail finish a b++rest))))::
      wordSegments (events++(readoutTail finish a b++rest))=_
    rw [hbefore,hwords,NativeController.Mask.requests_append]
    simp [requestRecords,readoutPrefix]
  · change measurementEvents (beforeReadout (events++(readoutTail finish a b++rest)))::
      actualReadouts (events++(readoutTail finish a b++rest))=_
    rw [hbefore,hmeasure,hreadouts]
  · change (match measurementEvents
      ((events++(readoutTail finish a b++rest)).takeWhile fun e => !isReadoutEnd e) with
      | [(_,x),(_,y)] => (x,y)::labelHistory (events++(readoutTail finish a b++rest))
      | _ => labelHistory (events++(readoutTail finish a b++rest)))=_
    rw [label_before_readout,hbefore,hmeasure,hlabels]
  · change setupSnapshots (events++(readoutTail finish a b++rest))=_
    exact hsetup

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.TraceSegments
