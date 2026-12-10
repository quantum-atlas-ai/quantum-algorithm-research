module

/-!

# Executable Bloch search program

The IR and the raw bitwise operation use Lean's executable core. Keeping
them independent of the spectral proofs also permits code-only import.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- A circuit wire is indexed in one of its three physical registers. -/
public inductive SearchWire where
  | address (index : Nat)
  | word (index : Nat)
  | scratch (index : Nat)
  deriving DecidableEq, Repr

/-- The emitted search IR uses elementary gates, raw word XOR access, and
classical measurement and validation. -/
public inductive SearchInstruction where
  | hadamard (wire : SearchWire)
  | flip (wire : SearchWire)
  | phase (wire : SearchWire)
  | toffoli (left right target : SearchWire)
  | rawXor
  | measureAddress
  | acceptWordBit (index : Nat)
  deriving DecidableEq, Repr

/-- Record each raw material query, forward or inverse, as one charged call. -/
@[expose] public def SearchInstruction.isRaw : SearchInstruction → Bool
  | .rawXor => true
  | _ => false

/-- The public preparation and its inverse visit each address wire exactly once. -/
@[expose] public def uniformIR (m : Nat) : List SearchInstruction :=
  (List.range m).map fun i => .hadamard (.address i)

/-- Decompose the sign change on the all-zero address into X, Z and Toffoli
gates. Scratch wire i holds the first i controls' AND during the forward pass. -/
@[expose] public def zeroPhaseIR (m : Nat) : List SearchInstruction :=
  let invert := (List.range m).map fun i => SearchInstruction.flip (.address i)
  let chain := (List.range m).map fun i =>
    SearchInstruction.toffoli (.scratch i) (.address i) (.scratch (i + 1))
  invert ++ [.flip (.scratch 0)] ++ chain ++ [.phase (.scratch m)] ++
    chain.reverse ++ [.flip (.scratch 0)] ++ invert

/-- Load the representative word, apply its distinguishing bit's phase,
unload, and perform the decomposed diffusion reflection. -/
@[expose] public def groverIR (m : Nat) : List SearchInstruction :=
  [.rawXor, .phase (.word 13), .rawXor] ++ uniformIR m ++ zeroPhaseIR m ++ uniformIR m

/-- Convert a wire to its position in the packed address, word and scratch
registers. The raw word operation uses the same address and word positions. -/
@[expose] public def SearchWire.offset (m b : Nat) : SearchWire → Nat
  | .address i => i
  | .word i => m + i
  | .scratch i => m + b + i

/-- Serialize elementary instructions for circuit execution or audit. -/
@[expose] public def SearchInstruction.encode (m b : Nat) : SearchInstruction → List Nat
  | .hadamard i => [0, i.offset m b]
  | .flip i => [1, i.offset m b]
  | .phase i => [2, i.offset m b]
  | .toffoli i j k => [3, i.offset m b, j.offset m b, k.offset m b]
  | .rawXor => [4]
  | .measureAddress => [5]
  | .acceptWordBit i => [6, m + i]

/-- Compute floor(3 sqrt(M) / 4) by integer square root. -/
@[expose] public def searchRounds (M : Nat) : Nat := Nat.sqrt (9 * M) / 4

/-- Emit a circuit without knowing the material label. Validation uses the
measured address and one fresh raw read to discriminate an empty result. -/
@[expose] public def blochSearchIR (m : Nat) : List SearchInstruction :=
  uniformIR m ++ (List.replicate (searchRounds (2^m)) (groverIR m)).flatten ++
    [.measureAddress, .rawXor, .acceptWordBit 13]

/-- Representative material words encode the low strip on the unit tangential
arc. A single exchange toggles the known distinguishing bit. -/
@[expose] public def representativeWord {M : Nat} (label : Option (Fin M)) (i : Fin M) : Nat :=
  if label = some i then 8192 else 4096

/-- The actual reversible raw operation on an arbitrary word register. -/
@[expose] public def readRepresentative {M : Nat} (label : Option (Fin M))
    (i : Fin M) (wordRegister : Nat) : Nat :=
  wordRegister ^^^ representativeWord label i

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
