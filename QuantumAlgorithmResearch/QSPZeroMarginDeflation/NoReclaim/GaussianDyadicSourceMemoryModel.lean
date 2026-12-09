module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDivisionMemoryModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySourceModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicMulMemoryModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual finite SOURCE conversion in the existing no-reclamation bit arena.

An integer is magnitude+sign+header and a natural is magnitude+header, as in
DivisionMemory. Initial storage contains every input integer, four pair-local
structural-reference/control bits per coefficient, the encoded source exponent,
target precision and array length, plus thirteen array/index/control bits.
Thus `gaussianSourceArrayInputBits` is payload + six bits per input pair +
encoded target/length + sixteen. Local structural references are bounded local
handles, not globally addressed pointers. The source exponent is stored once
in binary; its numeric value is never an initial-space term.

The per-index trace copies the two selected input integers, retains an index,
executes both scalar conversions once, retains a returned pair and finally
copies it into the actual output array. These are separate production cells;
the old scalar returns are not discarded for free. Array headers and loop/branch
bits are retained. All cells persist, even after becoming unreachable.
Fee receipts, tracing lists and interpreter records are excluded instrumentation
under the same convention as DivisionMemory; their represented program cells
are counted. This certifies only SOURCE, not the following QSP execution.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

def gaussianSourceArrayInputBits (d b : ℕ) (input : GaussianDyadicArray d) : ℕ :=
  gaussianArrayPayload input + 6 * (d + 1) + b.size + (d + 1).size + 16

/-- The returned pair and output-array pair have distinct integer cells. -/
def gaussianSourceMemoryPairCells (z : GaussianDyadicScalar) : List GaussianDivisionCell :=
  [.integer z.1, .integer z.2, .control 4]

/-- The thirteen fixed slots include the initial zero index, array/header,
branch state and local references. Each original integer and pair is present. -/
def gaussianSourceArrayInitialCells (d b : ℕ) (input : GaussianDyadicArray d) :
    List GaussianDivisionCell :=
  [.natural input.precision, .natural b, .natural (d + 1), .control 13] ++
    (List.ofFn (fun i : Fin (d + 1) => gaussianSourceMemoryPairCells input.coefficients[i.val])).flatten

/-- Comparison/subtraction precede the branch. In the short downward branch
there is NO power constructor or multiplication/division call. The fixed bank
includes branch results, sign inspection, literal zero/one and local handles.
All numeric arithmetic outputs come from scanned primitive values. -/
def gaussianMemorySourceScalar (e b : ℕ) (n : ℤ) :
    GaussianDivisionMemoryResult GaussianSourceScalarRun :=
  let width := gaussianScanNatSize n.natAbs
  let base := 8 * (n.natAbs.size + e.size + b.size + b + 2)
  if e ≤ b then
    let shift := gaussianScanNatSub b e
    let power := gaussianScanNatPow2 shift.value
    let cast := gaussianScanNatCast power.value
    let r := gaussianMemorySignedMul n cast.value
    let cells := [.natural n.natAbs, .natural width.value, .natural shift.value,
      .control 32, .natural power.value, .integer cast.value] ++ r.allocations ++
      [.integer r.erasure.value, .control 4]
    ⟨⟨r.erasure.value, base + (shift.value + 1) + r.erasure.charge⟩,
      width.charge + shift.charge + power.charge + cast.charge + r.scanCharge +
        e.size + b.size + gaussianDivisionAllocated cells, cells⟩
  else
    let shift := gaussianScanNatSub e b
    let localCells := [.natural n.natAbs, .natural width.value, .natural shift.value, .control 32]
    if width.value ≤ shift.value then
      let out := if n < 0 then gaussianScanIntNeg 1 else ⟨0, 0⟩
      let cells := localCells ++ [.integer out.value, .integer out.value, .control 4]
      ⟨⟨out.value, base + 2⟩,
        width.charge + shift.charge + out.charge + e.size + b.size +
          width.value.size + shift.value.size + gaussianDivisionAllocated cells, cells⟩
    else
      let power := gaussianScanNatPow2 shift.value
      let r := gaussianMemorySignedDivision n power.value
      let cells := localCells ++ [.natural power.value] ++ r.allocations ++
        [.integer r.erasure.value.quotient, .control 4]
      ⟨⟨r.erasure.value.quotient, base + (shift.value + 1) + r.erasure.charge⟩,
        width.charge + shift.charge + power.charge + r.scanCharge + e.size + b.size +
          width.value.size + shift.value.size + gaussianDivisionAllocated cells, cells⟩

/-- A single coefficient visit: the next-index output is scanned; both reads,
the returned scalar cells, and a retained returned pair are allocated. -/
def gaussianSourceMemoryFrame (index : ℕ) (z : GaussianDyadicScalar)
    (re im : GaussianDivisionMemoryResult GaussianSourceScalarRun) : List GaussianDivisionCell :=
  let next := gaussianScanNatAdd index 1
  [.natural index, .natural next.value, .integer z.1, .integer z.2, .control 16] ++
    re.allocations ++ im.allocations ++ gaussianSourceMemoryPairCells (re.erasure.value, im.erasure.value)

/-- Two actual maps: scalar returns/retained pairs first, then the output array.
Only receipt and trace bookkeeping are instrumentation. The returned `values`
are the same materialized scalar values represented by the last trace cells. -/
def gaussianMemorySourceArray (d b : ℕ) (input : GaussianDyadicArray d) :
    GaussianDivisionMemoryResult (GaussianSourceArrayRun d) :=
  let runs := input.coefficients.map (fun z =>
    (gaussianMemorySourceScalar input.precision b z.1,
      gaussianMemorySourceScalar input.precision b z.2))
  let values := runs.map (fun r => (r.1.erasure.value, r.2.erasure.value))
  let cells := [.natural (d + 1), .natural b, .control 32] ++
    (List.ofFn (fun i : Fin (d + 1) =>
      gaussianSourceMemoryFrame i.val input.coefficients[i.val] runs[i.val].1 runs[i.val].2)).flatten ++
    (List.ofFn (fun i : Fin (d + 1) => gaussianSourceMemoryPairCells values[i.val])).flatten
  ⟨⟨values, input.precision.size + b.size + 2 + ∑ i : Fin (d + 1),
      (runs[i.val].1.erasure.charge + runs[i.val].2.erasure.charge + 4 * ((d + 1).size + 1))⟩,
    (∑ i : Fin (d + 1), (runs[i.val].1.scanCharge + runs[i.val].2.scanCharge +
      (gaussianScanNatAdd i.val 1).charge)) + gaussianDivisionAllocated cells, cells⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
