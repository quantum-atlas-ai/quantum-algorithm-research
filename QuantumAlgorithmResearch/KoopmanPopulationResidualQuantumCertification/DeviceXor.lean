module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MargulisDetector

/-!

Reversible compute/swap/uncompute for the designated transport call in each
signal block, with a raw XOR ledger on the expanded phase-estimation trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.DeviceXor

/-- An encoded device word uses a fixed-width Boolean register. -/
abbrev Register (width : ℕ) := Fin width → Bool

/-- Bitwise XOR on equal-width words. -/
def registerXor {width : ℕ} (x y : Register width) : Register width :=
  fun j => x j ^^ y j

/-- Clearing a word by XOR requires exactly its own bits. -/
theorem registerXor_self {width : ℕ} (x : Register width) :
    registerXor x x = fun _ => false := by
  funext j
  unfold registerXor
  cases x j <;> rfl

/-- A clean destination returns precisely the queried value. -/
theorem registerXor_zero {width : ℕ} (x : Register width) :
    registerXor (fun _ => false) x = x := by
  funext j
  unfold registerXor
  cases x j <;> rfl

/-- These are the instructions in the designated reversible transport call. -/
inductive Gate
  | xorForward
  | xorInverse
  | swapWords
  deriving DecidableEq

/-- Each XOR query is an actual Boolean gate on the addressed value word. -/
def applyGate {width : ℕ} (perm : Equiv.Perm (Register width))
    (s : Register width × Register width) : Gate → Register width × Register width
  | .xorForward => (s.1, registerXor s.2 (perm s.1))
  | .xorInverse => (s.1, registerXor s.2 (perm.symm s.1))
  | .swapWords => (s.2,s.1)

/-- The same tape format is interpreted for either call direction. -/
def execute {width : ℕ} (perm : Equiv.Perm (Register width)) (gates : List Gate)
    (input : Register width × Register width) : Register width × Register width :=
  gates.foldl (applyGate perm) input

/-- Compute the promised input's image, exchange registers, and clear the old input. -/
def forward : List Gate := [.xorForward,.swapWords,.xorInverse]

/-- The reverse tape exchanges the roles of the two raw XOR directions. -/
def backward : List Gate := [.xorInverse,.swapWords,.xorForward]

/-- The forward transport is in-place on every basis word with a clean work register. -/
theorem execute_forward {width : ℕ} (perm : Equiv.Perm (Register width)) (x : Register width) :
    execute perm forward (x,fun _ => false) = (perm x,fun _ => false) := by
  simp [execute, forward, applyGate, registerXor_zero, registerXor_self]

/-- The inverse transport clears the same work register on every basis word. -/
theorem execute_backward {width : ℕ} (perm : Equiv.Perm (Register width)) (x : Register width) :
    execute perm backward (x,fun _ => false) = (perm.symm x,fun _ => false) := by
  simp [execute, backward, applyGate, registerXor_zero, registerXor_self]

/-- Transport of the concrete signed Margulis snapshot acts on exact finite words. -/
noncomputable def encodedMargulis {n L width : ℕ} (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (encode : Seed (MGGVertex n) (MGGSlot × Fin L) ≃ Register width) :
    Equiv.Perm (Register width) :=
  encode.symm.trans ((margulisTransport n L defect).trans encode)

/-- The encoded circuit has precisely the original snapshot semantics and a clean scratch word. -/
theorem encoded_margulis_forward {n L width : ℕ}
    (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (encode : Seed (MGGVertex n) (MGGSlot × Fin L) ≃ Register width)
    (s : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    execute (encodedMargulis defect encode) forward (encode s,fun _ => false) =
      (encode (margulisTransport n L defect s),fun _ => false) := by
  rw [execute_forward]
  simp [encodedMargulis]

/-- The device-bearing instructions expand to compute/swap/uncompute. -/
def instructionTape : PhaseEstimation.Instruction → List Gate
  | .deviceForward => forward
  | .deviceInverse => backward
  | _ => []

/-- Retain the exact XOR and swap subsequences associated with the transport
    calls of the logical Fourier program. -/
def transportTape : List PhaseEstimation.Instruction → List Gate
  | [] => []
  | g::p => instructionTape g ++ transportTape p

/-- Each designated block contains precisely one XOR of each direction. -/
theorem transportTape_counts (p : List PhaseEstimation.Instruction) :
    (transportTape p).count .xorForward =
      p.count .deviceForward + p.count .deviceInverse ∧
    (transportTape p).count .xorInverse =
      p.count .deviceForward + p.count .deviceInverse := by
  induction p with
  | nil => decide
  | cons g p ih =>
    obtain ⟨hf,hi⟩ := ih
    simp only [transportTape, List.count_append, hf, hi]
    cases g <;> simp [instructionTape, forward, backward]
    all_goals omega

/-- The public b-bit Fourier program pays exactly four raw XOR calls per
    expanded controlled double-reflection. -/
theorem program_raw_transport_calls (b : ℕ) :
    let trace := transportTape (PhaseEstimation.program b)
    trace.count .xorForward + trace.count .xorInverse + 4 = 4*2^b := by
  obtain ⟨hf,hi⟩ := PhaseEstimation.program_calls b
  obtain ⟨h₀,h₁⟩ := transportTape_counts (PhaseEstimation.program b)
  dsimp only
  rw [h₀,h₁]
  omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.DeviceXor
