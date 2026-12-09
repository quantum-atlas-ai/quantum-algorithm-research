import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredMeasurement
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementContinuation
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Post-measurement classical delivery begins with an actual supplied bit
cell followed by the complete forward measurement response. Extracting the
pending envelope or reversing it is not free caller work. The physical source
of that bit and its port write remain separate obligations; no ordinary raw
composition crosses the external quantum action. -/
namespace Tests.CouplingCPScanMeasurementDelivery
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

-- The incoming cell precedes the full event and pending-state envelope.
-- It is not an already-extracted/reversed feedback packet.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
    (ts : List (Task N)) (bit : Bool) :
    bit::RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts) =
      bit::(natBits 5++natBits w.val++[true,false]++natBits w.val++[true,true,false]++
        (RegisteredScanControlBits.natList (rest.map Fin.val)++
          RegisteredScanControlBits.tasks ts++RegisteredScanConfiguredGate.configBits W ws V)) :=
  congrArg (List.cons bit)
    (RegisteredScanConfiguredMeasurement.response_factor W ws V w rest ts)

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) (o : Fin 2) :
    RegisteredScanEventRecord.read
      ((decide (o≠0)::RegisteredScanConfiguredMeasurement.response W ws V w tail).tail) =
      some (.measure w.val,RegisteredScanConfiguredGate.envelope W ws V (.pending w tail)) :=
  RegisteredScanConfiguredMeasurement.response_read W ws V w tail

-- Both outcomes preserve the pending continuation; the one branch schedules
-- an X, whose quantum execution is still an external action.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    advance W ws V (.pending w tail) (some 0)=.ok (.silent,.running tail) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    advance W ws V (.pending w tail) (some 1)=
      .ok (.silent,.running (.word [.x w.val]::tail)) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) (o : Fin 2) :
    stateDenote W ws V (.running (supply w o tail))=
      FixedAngle.labelResetMeasured w o (denote W ws V tail) :=
  pending_branch W ws V w tail o

-- Wire five is event data and pending-state data. Empty rest leaves its
-- actual erase task and the subsequent CX/repeat continuation intact.
example : RegisteredScanConfiguredMeasurement.response [.h 0]
    ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5] ⟨5,by decide⟩
    [.erase [],.word [.cx 0 5],.repeat 3] =
      natBits 5++natBits 5++RegisteredScanConfiguredGate.envelope [.h 0]
        ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
        (.pending ⟨5,by decide⟩ [.erase [],.word [.cx 0 5],.repeat 3]) := rfl

example : advance [.h 0] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
    (.pending ⟨5,by decide⟩ [.erase [],.word [.cx 0 5],.repeat 3]) (some 0)=
      .ok (.silent,.running [.erase [],.word [.cx 0 5],.repeat 3]) := rfl

example : advance [.h 0] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 0 5]
    (.pending ⟨5,by decide⟩ [.erase [],.word [.cx 0 5],.repeat 3]) (some 1)=
      .ok (.silent,.running [.word [.x 5],.erase [],.word [.cx 0 5],.repeat 3]) := rfl

-- The actual header overwrites an opposite saved Bool with the supplied
-- tape bit. The seven tag bits are consumed, not passed to the caller to strip.
example (bit : Bool) (payload : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanMeasurementDelivery.program
      ⟨some .header,(!bit,default),RegisteredScanMeasurementDelivery.store
        [] [] [] [] (bit::(natBits 5++payload))⟩
      ⟨some (.copy (.read (.read .unary))),(bit,default),
        RegisteredScanMeasurementDelivery.store [] [] [] [] payload⟩
      (16*payload.length+100) :=
  RegisteredScanMeasurementDelivery.header_call bit payload (!bit,default)

-- Full execution pays the initial reading-direction restoration, the
-- actual event-wire scan, draining its copies and the final packet prefix.
example (tail : Bits) (bit : Bool) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanMeasurementDelivery.program
      ⟨some (.transfer 0),(!bit,default),RegisteredScanMeasurementDelivery.store
        (bit::RegisteredScanMeasureMachine.response 5 tail).reverse [] [] [] []⟩
      ⟨none,last,RegisteredScanMeasurementDelivery.store [] [] [] []
        (RegisteredScanMeasurementDelivery.packet 5 tail bit).reverse⟩
      (1000000*(1+(natBits 5).length+tail.length)^2) :=
  RegisteredScanMeasurementDelivery.complete_poly 5 tail bit (!bit,default)

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (wire : ℕ) (tail : Bits) (bit : Bool),
      Runs M (bit::RegisteredScanMeasureMachine.response wire tail)
        (RegisteredScanMeasurementDelivery.packet wire tail bit)
        (C*(1+(natBits wire).length+tail.length)^2)
        (C*(1+(natBits wire).length+tail.length)^2) :=
  RegisteredScanMeasurementDelivery.raw_machine

-- Composition starts strictly after the supplied bit exists. It consumes
-- the complete forward response and emits the actual reversed next request.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (wire : ℕ) (tail : Bits) (bit : Bool),
      Runs M (bit::RegisteredScanMeasureMachine.response wire tail)
        (RegisteredScanPendingMachine.nextBytes wire ([true,true,false]++tail) bit)
        (C*(1+(natBits wire).length+tail.length)^2)
        (C*(1+(natBits wire).length+tail.length)^2) :=
  RegisteredScanMeasurementContinuation.raw_continuation

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
        (ts : List (Task N)) (o : Fin 2),
      let after := State.running (supply w o (.erase rest::ts))
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs M (decide (o≠0)::RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts))
        (RegisteredScanConfiguredGate.request W ws V after) (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w (.erase rest::ts)) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after=
        FixedAngle.labelResetMeasured w o (denote W ws V (.erase rest::ts)) :=
  RegisteredScanMeasurementContinuation.raw_configured_continuation

-- Literal outcomes retain empty rest, the later CX, and the repeat counter.
example : RegisteredScanPendingMachine.nextBytes 5
    ([true,true,false]++RegisteredScanControlBits.natList []++
      RegisteredScanControlBits.tasks ([.word [.cx 0 5],.repeat 3] : List (Task 6))) false =
      (false::([true,true,false]++RegisteredScanControlBits.natList []++
        RegisteredScanControlBits.tasks ([.word [.cx 0 5],.repeat 3] : List (Task 6)))).reverse := rfl

example : RegisteredScanPendingMachine.nextBytes 5
    ([true,true,false]++RegisteredScanControlBits.natList []++
      RegisteredScanControlBits.tasks ([.word [.cx 0 5],.repeat 3] : List (Task 6))) true =
      ([false,true,false]++natBits 1++natBits 5++natBits 5++[true,true,false]++
        RegisteredScanControlBits.natList []++
        RegisteredScanControlBits.tasks ([.word [.cx 0 5],.repeat 3] : List (Task 6))).reverse := rfl

-- The same source layout supplies its actual word, seed list and swap.
-- The first equality checks the seed split against the actual typed request;
-- the raw run still begins only with the post-pause bit and complete response.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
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
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      ∀ o : Fin 2,
      advance W ws V (.running (.erase ws::ts)) none=.ok (.measure w,.pending w tail) ∧
      Runs M (decide (o≠0)::RegisteredScanConfiguredMeasurement.response W ws V w tail)
        (RegisteredScanConfiguredGate.request W ws V (.running (supply w o tail)))
        (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,.running (supply w o tail)) ∧
      stateDenote W ws V (.running (supply w o tail))=
        FixedAngle.labelResetMeasured w o (denote W ws V tail) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanMeasurementContinuation.raw_configured_continuation
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j
  dsimp only
  intro w rest hsplit o
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  let ts : List (Task (RegisteredScanCleanupLayout.Width g b hb pre.nodes
      (GrandDAGScan.block image pre).nodes)) := [.word V,.repeat j]
  have hs : ws=w::rest := hsplit
  have hm : advance W ws V (.running (.erase ws::ts)) none=
      .ok (.measure w,.pending w (.erase rest::ts)) := by rw [hs]; rfl
  exact ⟨hm,hM W ws V w rest ts o⟩

end Tests.CouplingCPScanMeasurementDelivery
