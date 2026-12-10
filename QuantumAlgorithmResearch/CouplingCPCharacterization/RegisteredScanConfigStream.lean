import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! A monadic consumer of the complete original configuration. Only the current
natural field or gate record is made into a bit list before invoking the sink.
The consumer never constructs a list of all chunks or the complete config bit
list. Its Id trace theorem fixes every bit, including both word terminators
and the separate wire-list markers. It is not a uniform host-clock theorem,
and a caller must still pay for its chosen sink and for producing W/ws/V. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfigStream
set_option autoImplicit false


variable {M : Type → Type} [Monad M] {σ : Type} {N : ℕ}

/-- Consume each actual finite-gate record in list order. No terminator is
inserted here, so splitting a word into several calls preserves its syntax. -/
def foldGatesM (f : σ → Bits → M σ) (initial : σ)
    (gs : List FiniteGateCode) : M σ :=
  gs.foldlM (fun s g => f s (RegisteredScanGateRecord.bits g)) initial

/-- Each wire has its own cons marker. The final nil marker belongs to the
configuration consumer, rather than to an individual wire chunk. -/
def foldWiresM (f : σ → Bits → M σ) (initial : σ)
    (ws : List (Fin N)) : M σ :=
  ws.foldlM (fun s w => f s (true :: natBits w.val)) initial

/-- A sink can write or verify one chunk and release it before the next call.
The same function supports IO and the complete literal trace interpretation. -/
def foldConfigM (f : σ → Bits → M σ) (initial : σ)
    (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : M σ := do
  let s ← f initial (natBits N)
  let s ← foldGatesM f s W
  let s ← f s (natBits 5)
  let s ← foldWiresM f s ws
  let s ← f s [false]
  let s ← foldGatesM f s V
  f s (natBits 5)

theorem foldGatesM_trace (gs : List FiniteGateCode) (prior : Bits) :
    foldGatesM (M:=Id) (fun acc chunk => pure (acc ++ chunk)) prior gs =
      prior ++ gs.flatMap RegisteredScanGateRecord.bits := by
  induction gs generalizing prior with
  | nil =>
    change prior = prior ++ []
    exact (List.append_nil prior).symm
  | cons g gs ih =>
    change foldGatesM (M:=Id) (fun acc chunk => pure (acc ++ chunk))
      (prior ++ RegisteredScanGateRecord.bits g) gs = _
    rw [ih]
    simp only [List.flatMap_cons,List.append_assoc]

theorem foldWiresM_trace (ws : List (Fin N)) (prior : Bits) :
    foldWiresM (M:=Id) (fun acc chunk => pure (acc ++ chunk)) prior ws =
      prior ++ ws.flatMap (fun w => true :: natBits w.val) := by
  induction ws generalizing prior with
  | nil =>
    change prior = prior ++ []
    exact (List.append_nil prior).symm
  | cons w ws ih =>
    change foldWiresM (M:=Id) (fun acc chunk => pure (acc ++ chunk))
      (prior ++ (true :: natBits w.val)) ws = _
    rw [ih]
    simp only [List.flatMap_cons,List.append_assoc]

/-- The wire-list grammar is separate from gate tags: wire value 5 is data. -/
theorem natList_eq_chunks (values : List ℕ) :
    RegisteredScanControlBits.natList values =
      values.flatMap (fun n => true :: natBits n) ++ [false] := by
  induction values with
  | nil => rfl
  | cons n values ih =>
    simp only [RegisteredScanControlBits.natList,List.flatMap_cons,ih,
      List.cons_append,List.nil_append,List.append_assoc]

/-- Complete literal output, with an arbitrary previously emitted prefix.
Only this specification interpretation accumulates the whole output list;
the executable consumer above can use an IO sink with a bounded buffer. -/
theorem foldConfigM_trace (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (prior : Bits) :
    foldConfigM (M:=Id) (fun acc chunk => pure (acc ++ chunk)) prior W ws V =
      prior ++ RegisteredScanConfiguredGate.configBits W ws V := by
  change (foldGatesM (M:=Id) (fun acc chunk => pure (acc ++ chunk))
    ((foldWiresM (M:=Id) (fun acc chunk => pure (acc ++ chunk))
      ((foldGatesM (M:=Id) (fun acc chunk => pure (acc ++ chunk))
        (prior ++ natBits N) W).run ++ natBits 5) ws).run ++ [false]) V).run ++ natBits 5 = _
  rw [foldGatesM_trace,foldWiresM_trace,foldGatesM_trace]
  simp only [Id.run,RegisteredScanConfiguredGate.configBits,RegisteredScanControlBits.word,
    natList_eq_chunks,List.flatMap_map,List.append_assoc,List.cons_append,List.nil_append]

theorem natList_length (values : List ℕ) :
    (RegisteredScanControlBits.natList values).length =
      (values.map (fun n => 1+(natBits n).length)).sum+1 := by
  induction values with
  | nil => rfl
  | cons n values ih =>
    simp only [RegisteredScanControlBits.natList,List.length_append,
      List.length_singleton,List.map_cons,List.sum_cons,ih]
    omega

/-- A size identity for the same complete output, including its delimiters.
It does not replace emitting or traversing the actual configuration bits. -/
theorem configBits_length (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    (RegisteredScanConfiguredGate.configBits W ws V).length =
      (natBits N).length+
      (W.map (fun g => (RegisteredScanGateRecord.bits g).length)).sum+
      (V.map (fun g => (RegisteredScanGateRecord.bits g).length)).sum+
      (ws.map (fun w => 1+(natBits w.val).length)).sum+15 := by
  rw [RegisteredScanConfiguredGate.configBits_length,
    RegisteredScanControlBits.word_length,RegisteredScanControlBits.word_length,
    natList_length]
  simp only [List.map_map,Function.comp_def]
  have hstop : (natBits 5).length=7 := rfl
  rw [hstop]
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfigStream
