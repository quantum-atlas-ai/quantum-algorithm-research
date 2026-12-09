import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredMeasurement
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The actual measurement pause and both supplied-bit continuations of the
scan controller. Typed feedback is not a claim that a raw machine obtains a
physical measurement result. No raw composition crosses the quantum pause.
The event-prefix removal, pending-envelope reversal and feedback-packet
preparation between the two canonical endpoints are not yet paid. The
physical source of the result bit and its tape write are separate obligations. -/
namespace Tests.CouplingCPScanMeasureFeedback
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
    (ts : List (Task N)) :
    advance W ws V (.running (.erase (w::rest)::ts)) none =
      .ok (.measure w,.pending w (.erase rest::ts)) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    advance W ws V (.pending w tail) (some 0) =
      .ok (.silent,.running tail) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    advance W ws V (.pending w tail) (some 1) =
      .ok (.silent,.running (.word [.x w.val]::tail)) := rfl

-- Pending records retain the current wire and the empty erasure task even
-- when rest is empty. Neither the task suffix nor its configuration is lost.
example {N : ℕ} (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) :
    RegisteredScanControlBits.state (.pending w (.erase rest::ts)) =
      [true,false]++natBits w.val++[true,true,false]++
        RegisteredScanControlBits.natList (rest.map Fin.val)++
        RegisteredScanControlBits.tasks ts := by
  simp [RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,List.append_assoc]

example {N : ℕ} (tail : List (Task N)) :
    RegisteredScanControlBits.state (.running tail) =
      [false]++RegisteredScanControlBits.tasks tail := rfl

example {N : ℕ} (w : Fin N) (tail : List (Task N)) :
    RegisteredScanControlBits.state (.running (.word [.x w.val]::tail)) =
      [false,true,false]++natBits 1++natBits w.val++natBits 5++
        RegisteredScanControlBits.tasks tail := by
  simp [RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,RegisteredScanControlBits.word,
    RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
    RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,List.append_assoc]

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    RegisteredScanConfiguredGate.envelope W ws V (.pending w tail) =
      [true,false]++natBits w.val++RegisteredScanControlBits.tasks tail++
        RegisteredScanConfiguredGate.configBits W ws V := by
  simp only [RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
    List.append_assoc]

-- The same physical reset wire is five in both branches; five is address
-- data, and the one branch schedules a genuine X5 gate event afterwards.
example : advance [.h 0] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
    (.running [.erase [⟨5,by decide⟩],.word [.cx 0 5],.repeat 3]) none =
      .ok (.measure ⟨5,by decide⟩,
        .pending ⟨5,by decide⟩ [.erase [],.word [.cx 0 5],.repeat 3]) := rfl

example : advance [.h 0] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
    (.pending ⟨5,by decide⟩ [.erase [],.word [.cx 0 5],.repeat 3]) (some 0) =
      .ok (.silent,.running [.erase [],.word [.cx 0 5],.repeat 3]) := rfl

example : advance [.h 0] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
    (.pending ⟨5,by decide⟩ [.erase [],.word [.cx 0 5],.repeat 3]) (some 1) =
      .ok (.silent,.running [.word [.x 5],.erase [],.word [.cx 0 5],.repeat 3]) := rfl

example : advance [.h 0] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
    (.running [.word [.x 5],.erase [],.word [.cx 0 5],.repeat 3]) none =
      .ok (.gate (.x 5),.running [.word [],.erase [],.word [.cx 0 5],.repeat 3]) := rfl

-- These are existing typed-protocol errors, not malformed-byte rejection.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    advance W ws V (.pending w tail) none=.error .missingFeedback := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (tail : List (Task N)) (o : Fin 2) :
    advance W ws V (.running tail) (some o)=.error .unsolicitedFeedback := rfl

-- Classical event records retain gate bytes exactly. Measurement/finish
-- tags 5/6 are not new quantum-gate constructors or a paid CPU parser.
example (g : FiniteGateCode) :
    RegisteredScanEventRecord.bits (.gate g)=RegisteredScanGateRecord.bits g := rfl

example (code : RegisteredScanEventRecord.Code) (tail : Bits) :
    RegisteredScanEventRecord.read (RegisteredScanEventRecord.bits code++tail)=
      some (code,tail) := RegisteredScanEventRecord.read_complete code tail

example (input : Bits) (code : RegisteredScanEventRecord.Code) (tail : Bits)
    (h : RegisteredScanEventRecord.read input=some (code,tail)) :
    input=RegisteredScanEventRecord.bits code++tail :=
  RegisteredScanEventRecord.read_sound input code tail h

example (a b : RegisteredScanEventRecord.Code) (s t : Bits)
    (h : RegisteredScanEventRecord.bits a++s=RegisteredScanEventRecord.bits b++t) :
    a=b ∧ s=t := RegisteredScanEventRecord.prefix_unique a b s t h

example (tail : Bits) : RegisteredScanEventRecord.read (natBits 5++natBits 5++tail)=
    some (.measure 5,tail) := RegisteredScanEventRecord.read_complete (.measure 5) tail

example (tail : Bits) : RegisteredScanEventRecord.read (natBits 6++tail)=
    some (.finish,tail) := RegisteredScanEventRecord.read_complete .finish tail

example (tail : Bits) : RegisteredScanEventRecord.read (natBits 7++tail)=none := by
  apply RegisteredScanEventRecord.read_unknown_tag (natBits 7++tail) 7 tail
  · exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat_complete 7 tail
  · decide

-- Both are uniform real raw machines, with the whole opaque suffix paid.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (wire : ℕ) (tail : Bits),
      Runs M (RegisteredScanMeasureMachine.header++natBits wire++tail).reverse
        (RegisteredScanMeasureMachine.response wire tail)
        (C*(1+(natBits wire).length+tail.length)^2)
        (C*(1+(natBits wire).length+tail.length)^2) :=
  RegisteredScanMeasureMachine.raw_machine

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (wire : ℕ) (tail : Bits) (bit : Bool),
      Runs M ([true,bit,true,false]++natBits wire++tail).reverse
        (RegisteredScanPendingMachine.nextBytes wire tail bit)
        (C*(1+(natBits wire).length+tail.length)^2)
        (C*(1+(natBits wire).length+tail.length)^2) :=
  RegisteredScanPendingMachine.raw_machine

-- Configured measurement preserves all task/configuration bytes and leaves
-- the requested event visible alongside the matching pending state.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)),
      let after := State.pending w (.erase rest::ts)
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running (.erase (w::rest)::ts)))
        (RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts)) (C*D^2) (C*D^2) ∧
      advance W ws V (.running (.erase (w::rest)::ts)) none=.ok (.measure w,after) ∧
      RegisteredScanEventRecord.read (RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts))=
        some (.measure w.val,RegisteredScanConfiguredGate.envelope W ws V after) :=
  RegisteredScanConfiguredMeasurement.raw_measurement

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) (o : Fin 2),
      let after := State.running (supply w o tail)
      let D := 1+(natBits w.val).length+(RegisteredScanControlBits.tasks tail).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs M (RegisteredScanConfiguredMeasurement.feedbackRequest W ws V w tail o)
        (RegisteredScanConfiguredGate.request W ws V after) (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after=FixedAngle.labelResetMeasured w o (denote W ws V tail) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanConfiguredMeasurement.raw_feedback
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V w tail o
  exact ⟨(hM W ws V w tail o).1,(hM W ws V w tail o).2,
    pending_branch W ws V w tail o⟩

-- Actual-source application of the two separate canonical endpoints. The
-- erased wire is from the same physical seed list as the source word and
-- swap. The list split is classical data, not a quantum-output certificate.
example :
    ∃ (qa : ℕ) (A : TM0.Machine Symbol (Fin (qa+1))) (Ca : ℕ)
      (qf : ℕ) (F : TM0.Machine Symbol (Fin (qf+1))) (Cf : ℕ),
      0<Ca ∧ 0<Cf ∧
      ∀ {m B R J p κ : ℕ}
        (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
        (k : ℕ) (hB : 0<B) (hcap : R+J=p+1) (b : ℕ) (hb : 0<b) (j : ℕ),
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      ∀ (w : Fin L) (rest : List (Fin L)), ws=w::rest →
      let ts : List (Task L) := [.word V,.repeat j]
      let tail : List (Task L) := .erase rest::ts
      let Da := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      let Df := 1+(natBits w.val).length+(RegisteredScanControlBits.tasks tail).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      (Runs A (RegisteredScanConfiguredGate.request W ws V (.running (.erase ws::ts)))
        (RegisteredScanConfiguredMeasurement.response W ws V w tail) (Ca*Da^2) (Ca*Da^2) ∧
        advance W ws V (.running (.erase ws::ts)) none=.ok (.measure w,.pending w tail)) ∧
      (∀ o : Fin 2, Runs F (RegisteredScanConfiguredMeasurement.feedbackRequest W ws V w tail o)
        (RegisteredScanConfiguredGate.request W ws V (.running (supply w o tail)))
        (Cf*Df^2) (Cf*Df^2) ∧
        advance W ws V (.pending w tail) (some o)=.ok (.silent,.running (supply w o tail))) := by
  obtain ⟨qa,A,Ca,hCa,hA⟩ := RegisteredScanConfiguredMeasurement.raw_measurement
  obtain ⟨qf,F,Cf,hCf,hF⟩ := RegisteredScanConfiguredMeasurement.raw_feedback
  refine ⟨qa,A,Ca,qf,F,Cf,hCa,hCf,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j
  dsimp only
  intro w rest hsplit
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  let ts : List (Task (RegisteredScanCleanupLayout.Width g b hb pre.nodes
      (GrandDAGScan.block image pre).nodes)) := [.word V,.repeat j]
  have hm := hA W ws V w rest ts
  have hs : ws=w::rest := hsplit
  rw [← hs] at hm
  exact ⟨⟨hm.1,hm.2.1⟩,fun o => hF W ws V w (.erase rest::ts) o⟩

end Tests.CouplingCPScanMeasureFeedback
