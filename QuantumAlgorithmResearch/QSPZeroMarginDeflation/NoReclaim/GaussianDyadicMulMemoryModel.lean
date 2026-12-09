module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDivisionMemoryModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Binary multiplication in the division arena's no-reclamation interpretation.
The original inputs and shared literal scalars are borrowed. Before descent each
frame saves its tail prefix and bit (the five-slot bank includes frame control).
On return it allocates the actual scanned double, the conditional scanned sum,
the scanned round counter, copied numerical output fields and a record/control
bank. The base initializes and copies its zero fields, even for an empty radix.
The immutable y is never recopied in a natural frame.

The signed wrapper materializes both magnitudes, retains sign/control bits,
casts the computed magnitude, conditionally negates it, and copies the corrected
signed result and rounds into a fresh output record. No old multiplication run
is executed alongside this one: its complete receipt is accumulated from the
single child's record. As in division, fee fields, ledger/list structure and
the interpreter's Lean records are proof instrumentation. The program cells
represented by the ledger are counted; this is not a host allocator/GC claim.
Structural references/field selection use the same local convention as division.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

def gaussianSignedMulInputBits (x y : ℤ) : ℕ :=
  x.natAbs.size + y.natAbs.size + 4

def gaussianMemoryMulStep (y tailInput : ℕ) (bit : Bool) (r : GaussianNaturalMulRun) :
    GaussianDivisionMemoryResult GaussianNaturalMulRun :=
  let twice := gaussianScanNatAdd r.value r.value
  let sum := if bit then gaussianScanNatAdd twice.value y else ⟨twice.value, 0⟩
  let rounds := gaussianScanNatAdd r.rounds 1
  let cells := [.natural twice.value] ++
    (if bit then [.natural sum.value] else []) ++
    [.natural rounds.value, .natural sum.value, .natural rounds.value, .control 16]
  ⟨⟨sum.value, rounds.value, r.charge + gaussianMulStepCharge y tailInput bit r⟩,
    twice.charge + sum.charge + rounds.charge + gaussianDivisionAllocated cells, cells⟩

def gaussianMemoryNaturalMul (x y : Nat) : GaussianDivisionMemoryResult GaussianNaturalMulRun :=
  Nat.binaryRec (motive := fun _ => GaussianDivisionMemoryResult GaussianNaturalMulRun)
    ⟨⟨0, 0, y.size + 1⟩, y.size + 1,
      [.natural 0, .natural 0, .natural 0, .natural 0, .control 16]⟩
    (fun bit tailInput r =>
      let step := gaussianMemoryMulStep y tailInput bit r.erasure
      ⟨step.erasure, r.scanCharge + step.scanCharge + 4 * (tailInput.size + 1),
        [.natural tailInput, .control 5] ++ r.allocations ++ step.allocations⟩) x

def gaussianMemorySignedMul (x y : Int) : GaussianDivisionMemoryResult GaussianBinaryMulRun :=
  let r := gaussianMemoryNaturalMul x.natAbs y.natAbs
  let cast := gaussianScanNatCast r.erasure.value
  let negative := if x < 0 then decide (¬y < 0) else decide (y < 0)
  let corrected := if negative then gaussianScanIntNeg cast.value else ⟨cast.value, 0⟩
  let cells := [.natural x.natAbs, .natural y.natAbs, .control 32] ++ r.allocations ++
    [.integer cast.value] ++ (if negative then [.integer corrected.value] else []) ++
    [.integer corrected.value, .natural r.erasure.rounds, .control 8]
  ⟨⟨corrected.value, r.erasure.rounds,
      r.erasure.charge + 6 * (x.natAbs.size + y.natAbs.size + 2)⟩,
    r.scanCharge + cast.charge + corrected.charge + gaussianDivisionAllocated
      ([.natural x.natAbs, .natural y.natAbs, .control 32,
        .integer corrected.value, .natural r.erasure.rounds, .control 8]), cells⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
