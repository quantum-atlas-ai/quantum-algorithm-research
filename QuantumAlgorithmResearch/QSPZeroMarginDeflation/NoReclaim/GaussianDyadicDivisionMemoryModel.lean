module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! An explicit, deliberately conservative, no-reclamation bit arena for binary
division. This is a declared allocation interpretation, not Lean/GMP/GC memory.

Each natural cell has magnitude bits plus one header; each integer cell has
magnitude bits plus a sign and a header (including zero). `control k` allocates
k single-bit control/header slots. Primitives are ripple scans into fresh output
cells with a fixed finite control bank; input operands are borrowed. Addition,
subtraction, casts and negation below use the shared scanned primitive VALUES.
There is no second execution of the reference division.

The immutable divisor is borrowed by every recursive frame and stored ONCE in
the initial arena. Local structural references/field selection are part of this
abstract arena convention, not globally addressed machine pointers. Each frame
copies its tail prefix and stores its bit before descending. All primitive
outputs, intermediates, counters and returned record fields are fresh cells.
The base/call control banks include literal 0/1 and carry/borrow/control slots.
Comparison scans borrow their inputs and retain one result bit. No cell is ever
released, even when unreachable. Thus the trace also retains completed frames.

The trace, its sizes, both fee receipts and the interpretation's Lean records
are proof instrumentation, excluded just as the existing scan fee interpreter
is excluded. Program cells represented BY the trace are counted. `scanCharge`
sums the executed shared primitive fees plus inspection/copy allowances;
`erasure.charge` preserves the entire older declared division fee. Neither is
a measurement of interpreter runtime. No pipeline space claim is made. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

inductive GaussianDivisionCell where
  | natural (value : ℕ)
  | integer (value : ℤ)
  | control (bits : ℕ)
  deriving Repr, DecidableEq

def GaussianDivisionCell.bits : GaussianDivisionCell → ℕ
  | .natural n => n.size + 1
  | .integer n => n.natAbs.size + 2
  | .control k => k

def gaussianDivisionAllocated : List GaussianDivisionCell → ℕ
  | [] => 0
  | c :: cs => c.bits + gaussianDivisionAllocated cs

/-- Maximum arena occupancy over every prefix, including the initial state.
Every transition only adds the newly allocated cell, and never releases. -/
def gaussianDivisionArenaPeak (initial : ℕ) : List GaussianDivisionCell → ℕ
  | [] => initial
  | c :: cs => max initial (gaussianDivisionArenaPeak (initial + c.bits) cs)

structure GaussianDivisionMemoryResult (α : Type) where
  erasure : α
  scanCharge : ℕ
  allocations : List GaussianDivisionCell
  deriving Repr, DecidableEq

def gaussianNaturalDivisionInputBits (D n : ℕ) : ℕ := n.size + 1 + (D.size + 1)
def gaussianSignedDivisionInputBits (n : ℤ) (D : ℕ) : ℕ := n.natAbs.size + 2 + (D.size + 1)

/-- Only executed intermediates are recorded; in particular subtraction is
allocated only on the taken branch. The final three cells are output copies. -/
def gaussianMemoryDivisionStep (D : ℕ) (bit : Bool) (r : GaussianNaturalDivisionRun) :
    GaussianDivisionMemoryResult GaussianNaturalDivisionRun :=
  let twiceR := gaussianScanNatAdd r.remainder r.remainder
  let trial := gaussianScanNatAdd twiceR.value bit.toNat
  let twiceQ := gaussianScanNatAdd r.quotient r.quotient
  let take := decide (D ≤ trial.value)
  let q := gaussianScanNatAdd twiceQ.value take.toNat
  let rem := if take then gaussianScanNatSub trial.value D else ⟨trial.value, 0⟩
  let rounds := gaussianScanNatAdd r.rounds 1
  let cells := [.natural twiceR.value, .natural trial.value, .natural twiceQ.value,
    .natural q.value, .natural rounds.value, .control 16] ++
    (if take then [.natural rem.value] else []) ++
    [.natural q.value, .natural rem.value, .natural rounds.value]
  ⟨⟨q.value, rem.value, rounds.value⟩,
    twiceR.charge + trial.charge + twiceQ.charge + q.charge + rem.charge + rounds.charge +
      max D.size trial.value.size + 1 + gaussianDivisionAllocated cells, cells⟩

/-- The ledger order saves the prefix BEFORE recursively evaluating the child.
The actual state and both scan receipts are obtained from that single child. -/
def gaussianMemoryNaturalDivision (D n : ℕ) :
    GaussianDivisionMemoryResult GaussianNaturalDivisionCharged :=
  Nat.binaryRec (motive := fun _ => GaussianDivisionMemoryResult GaussianNaturalDivisionCharged)
    ⟨⟨⟨0, 0, 0⟩, D.size + 1⟩, D.size + 1,
      [.natural 0, .natural 0, .natural 0, .control 16]⟩
    (fun bit tailInput r =>
      let step := gaussianMemoryDivisionStep D bit r.erasure.value
      ⟨⟨step.erasure, r.erasure.charge + gaussianDivisionStepCharge D tailInput bit r.erasure.value⟩,
        r.scanCharge + step.scanCharge + 4 * (tailInput.size + 1),
        [.natural tailInput, .control 5] ++ r.allocations ++ step.allocations⟩) n

/-- Signed casts and correction also come from the scanned primitive values.
The nonzero wrapper materializes |n| once. D remains borrowed; its cast is a
fresh integer cell only when correction requires it. Zero D exits immediately,
copying the original signed remainder and both zero output fields. -/
def gaussianMemorySignedDivision (n : ℤ) (D : ℕ) :
    GaussianDivisionMemoryResult GaussianSignedDivisionCharged :=
  if D = 0 then
    let cells := [.integer 0, .integer n, .natural 0, .control 16]
    ⟨⟨⟨0, n, 0⟩, n.natAbs.size + 1⟩, gaussianDivisionAllocated cells, cells⟩
  else
    let r := gaussianMemoryNaturalDivision D n.natAbs
    let q := gaussianScanNatCast r.erasure.value.quotient
    let rem := gaussianScanNatCast r.erasure.value.remainder
    let finish : GaussianDivisionMemoryResult GaussianSignedDivisionRun :=
      if 0 ≤ n then
        ⟨⟨q.value, rem.value, r.erasure.value.rounds⟩, q.charge + rem.charge,
          [.integer q.value, .integer rem.value]⟩
      else
        let neg := gaussianScanIntNeg q.value
        if r.erasure.value.remainder = 0 then
          ⟨⟨neg.value, 0, r.erasure.value.rounds⟩, q.charge + rem.charge + neg.charge,
            [.integer q.value, .integer rem.value, .integer neg.value]⟩
        else
          let dc := gaussianScanNatCast D
          let cq := gaussianScanIntSub neg.value 1
          let cr := gaussianScanIntSub dc.value rem.value
          ⟨⟨cq.value, cr.value, r.erasure.value.rounds⟩,
            q.charge + rem.charge + neg.charge + dc.charge + cq.charge + cr.charge,
            [.integer q.value, .integer rem.value, .integer neg.value,
              .integer dc.value, .integer cq.value, .integer cr.value]⟩
    let cells := [.natural n.natAbs, .control 32] ++ r.allocations ++ finish.allocations ++
      [.integer finish.erasure.quotient, .integer finish.erasure.remainder,
        .natural finish.erasure.rounds]
    ⟨⟨finish.erasure, r.erasure.charge + 6 * (n.natAbs.size + D.size + 2)⟩,
      r.scanCharge + finish.scanCharge + n.natAbs.size + 1 + 32 +
        finish.erasure.quotient.natAbs.size + 2 + finish.erasure.remainder.natAbs.size + 2 +
        finish.erasure.rounds.size + 1, cells⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
