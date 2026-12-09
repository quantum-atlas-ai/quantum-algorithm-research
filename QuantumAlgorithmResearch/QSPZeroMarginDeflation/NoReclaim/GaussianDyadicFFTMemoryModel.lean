module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicMulMemoryModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual controlled FFT in the division arena. Inputs, denominator and table
payload are borrowed. Structural references are local, as in DivisionMemory;
they are not unbounded flat machine addresses. Nothing is reclaimed.

`ScalarCells` includes both signed payload cells and the pair's three header /
field-reference slots. Vector headers contain a length and four structural
slots. Each node allocates a fresh lower-table vector with k borrowed-array
references, fresh even/odd vectors, a retained product-result vector, output
vector, recursive-frame/result references, and all numerical counter copies.
The split payload ledger is interleaved in original input order: each input
entry is copied once into its even or odd destination. Per-entry control banks
reserve sixteen (k+3)-bit local index/control registers, including scanned
double/successor, source/destination indices and routing subtraction. These
fixed-width banks count all intermediate local index cells even at k=0.
They are fresh per entry, never reused or reclaimed. Prefix-reference and
frame banks retain the references to all completed children and products. The
prefix-copy loop's indices occupy spare index-bank slots of the first k split
entries (k ≤ 2^(k+1)). Headers are allocated for both the retained butterfly
result vector and its output projection; the positive wrapper similarly counts
all four input/result/projection vectors. Projection maps share the already
allocated scalar pairs through fresh local references; they do not recopy the
integer payloads. The per-entry banks include these additional reference slots.

All scalar arithmetic uses scanned values; four memory signed products and
two memory signed divisions are executed per complex product. No reference
FFT or complex producer supplies values or counters. The complete legacy fees
are accumulated from these same children. Fee receipts, ledger/list structure,
and the interpreter's Lean records are excluded instrumentation consistently
with DivisionMemory; numerical FFT counters are program data and ARE counted.
This is a conservative local-reference arena, not Lean/GMP/GC or machine time.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

def gaussianFFTMemoryScalarCells (x : GaussianDyadicScalar) : List GaussianDivisionCell :=
  [.integer x.1, .integer x.2, .control 3]

def gaussianMemoryComplexMul (D : ℕ) (x y : GaussianDyadicScalar) :
    GaussianDivisionMemoryResult GaussianBinaryScalarRun :=
  let ac := gaussianMemorySignedMul x.1 y.1
  let bd := gaussianMemorySignedMul x.2 y.2
  let ad := gaussianMemorySignedMul x.1 y.2
  let bc := gaussianMemorySignedMul x.2 y.1
  let nr := gaussianScanIntSub ac.erasure.value bd.erasure.value
  let ni := gaussianScanIntAdd ad.erasure.value bc.erasure.value
  let re := gaussianMemorySignedDivision nr.value D
  let im := gaussianMemorySignedDivision ni.value D
  let cells := ac.allocations ++ bd.allocations ++ ad.allocations ++ bc.allocations ++
    [.integer nr.value, .integer ni.value, .control 64] ++ re.allocations ++ im.allocations ++
    gaussianFFTMemoryScalarCells (re.erasure.value.quotient, im.erasure.value.quotient)
  let adds := 2 * (max ac.erasure.value.natAbs.size bd.erasure.value.natAbs.size + 1) +
    2 * (max ad.erasure.value.natAbs.size bc.erasure.value.natAbs.size + 1)
  ⟨⟨(re.erasure.value.quotient, im.erasure.value.quotient),
      ac.erasure.charge + bd.erasure.charge + ad.erasure.charge + bc.erasure.charge +
        adds + re.erasure.charge + im.erasure.charge⟩,
    ac.scanCharge + bd.scanCharge + ad.scanCharge + bc.scanCharge + nr.charge + ni.charge +
      re.scanCharge + im.scanCharge, cells⟩

/-- Finite materialization, retaining the trace of each single evaluation. -/
def gaussianFFTMemoryCollect {n : ℕ} {α : Type}
    (runs : Vector (GaussianDivisionMemoryResult α) n) : List GaussianDivisionCell :=
  (List.ofFn (fun j : Fin n => runs[j.val].allocations)).flatten

def gaussianFFTMemoryEntry (k : ℕ) (x : GaussianDyadicScalar) : List GaussianDivisionCell :=
  gaussianFFTMemoryScalarCells x ++ [.control (16 * (k + 3))]

def gaussianFFTMemoryEntries {n : ℕ} (k : ℕ)
    (xs : Vector GaussianDyadicScalar n) : List GaussianDivisionCell :=
  (List.ofFn (fun j : Fin n => gaussianFFTMemoryEntry k xs[j.val])).flatten

def gaussianMemoryFFTButterfly (k : ℕ) (subtract : Bool) (x y : GaussianDyadicScalar) :
    GaussianDivisionMemoryResult GaussianDyadicScalar :=
  let re := if subtract then gaussianScanIntSub x.1 y.1 else gaussianScanIntAdd x.1 y.1
  let im := if subtract then gaussianScanIntSub x.2 y.2 else gaussianScanIntAdd x.2 y.2
  ⟨(re.value, im.value), re.charge + im.charge,
    gaussianFFTMemoryEntry k x ++ gaussianFFTMemoryScalarCells y ++
      [.integer re.value, .integer im.value] ++ gaussianFFTMemoryScalarCells (re.value, im.value)⟩

/-- Both counter additions are actual scanned values, followed by output copies.
The header also owns the three fresh vector headers (split pair and products),
the output header, lower-prefix references, powers, and recursive frames. -/
def gaussianFFTMemoryNodeCells (k : ℕ) (ep op ea oa : ℕ) : List GaussianDivisionCell :=
  let next := gaussianScanNatAdd k 1
  let half := gaussianScanNatPow2 k
  let full := gaussianScanNatPow2 next.value
  let ps := gaussianScanNatAdd ep op
  let pc := gaussianScanNatAdd ps.value half.value
  let as_ := gaussianScanNatAdd ea oa
  let ac := gaussianScanNatAdd as_.value full.value
  [.natural next.value, .natural half.value, .natural full.value,
    .natural k, .natural half.value, .natural half.value, .natural half.value,
    .natural full.value, .natural full.value,
    .natural ps.value, .natural pc.value, .natural as_.value, .natural ac.value,
    .natural pc.value, .natural ac.value, .control (k + 64)]

def gaussianMemoryFFTControl (D : ℕ) : (k : ℕ) → GaussianFFTStoredTable k →
    Vector GaussianDyadicScalar (2 ^ k) → GaussianDivisionMemoryResult (GaussianFFTControlRun k)
  | 0, _, xs =>
    let values := xs.map (fun x => (x.1, x.2))
    let cells := [.natural 0, .natural 1, .natural 1, .natural 0, .natural 0, .control 32] ++
      gaussianFFTMemoryEntries 0 xs
    ⟨⟨⟨⟨values, 0, 0⟩, 0⟩, gaussianFFTHeaderCharge D 0 +
      (∑ j : Fin (2 ^ 0), gaussianFFTMoveCharge 0 xs[j.val])⟩, 0, cells⟩
  | k + 1, t, xs =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) =>
      xs[(gaussianScanNatAdd j.val j.val).value]'(by
        simp only [gaussianScanNatAdd]; rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) =>
      xs[(gaussianScanNatAdd (gaussianScanNatAdd j.val j.val).value 1).value]'(by
        simp only [gaussianScanNatAdd]; rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianMemoryFFTControl D k lower ev
    let o := gaussianMemoryFFTControl D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianMemoryComplexMul D (gaussianFFTTableRead t (Fin.last k) j) o.erasure.binary.run.values[j.val])
    let butterflies := Vector.ofFn (fun j : Fin (2 ^ (k + 1)) =>
      let i := gaussianFFTRoute k j
      gaussianMemoryFFTButterfly (k + 1) (decide (¬j.val < 2 ^ k))
        e.erasure.binary.run.values[i.val] products[i.val].erasure.value)
    let values := butterflies.map (fun r => r.erasure)
    let ps := gaussianScanNatAdd e.erasure.binary.run.products o.erasure.binary.run.products
    let pc := gaussianScanNatAdd ps.value (gaussianScanNatPow2 k).value
    let as_ := gaussianScanNatAdd e.erasure.binary.run.additions o.erasure.binary.run.additions
    let ac := gaussianScanNatAdd as_.value (gaussianScanNatPow2 (gaussianScanNatAdd k 1).value).value
    let numeric := e.erasure.binary.charge + o.erasure.binary.charge +
      (∑ j : Fin (2 ^ k), products[j.val].erasure.charge) +
      (∑ j : Fin (2 ^ (k + 1)), gaussianButterflyCharge
        e.erasure.binary.run.values[(gaussianFFTRoute k j).val] products[(gaussianFFTRoute k j).val].erasure.value)
    let copies := (∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]) +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
        gaussianFFTMoveCharge (k + 1) o.erasure.binary.run.values[j.val] +
        gaussianFFTMoveCharge (k + 1) products[j.val].erasure.value)) +
      (∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.erasure.binary.run.values[(gaussianFFTRoute k j).val] +
        gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].erasure.value +
        gaussianFFTMoveCharge (k + 1) values[j.val]))
    let productCopies := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianFFTMemoryEntry (k + 1) (gaussianFFTTableRead t (Fin.last k) j) ++
        gaussianFFTMemoryScalarCells o.erasure.binary.run.values[j.val] ++ [.control 4])
    let cells := gaussianFFTMemoryNodeCells k e.erasure.binary.run.products o.erasure.binary.run.products
        e.erasure.binary.run.additions o.erasure.binary.run.additions ++
      gaussianFFTMemoryEntries (k + 1) xs ++ e.allocations ++ o.allocations ++
      (List.ofFn (fun j : Fin (2 ^ k) => productCopies[j.val])).flatten ++
      gaussianFFTMemoryCollect products ++ gaussianFFTMemoryCollect butterflies
    ⟨⟨⟨⟨values, pc.value, ac.value⟩, numeric⟩,
      e.erasure.controlCharge + o.erasure.controlCharge + gaussianFFTHeaderCharge D (k + 1) + copies⟩,
      e.scanCharge + o.scanCharge +
        (∑ j : Fin (2 ^ k), products[j.val].scanCharge) +
        (∑ j : Fin (2 ^ (k + 1)), butterflies[j.val].scanCharge), cells⟩

def gaussianMemoryFFTConjugate (k : ℕ) (x : GaussianDyadicScalar) :
    GaussianDivisionMemoryResult GaussianDyadicScalar :=
  let neg := gaussianScanIntNeg x.2
  ⟨(x.1, neg.value), neg.charge,
    gaussianFFTMemoryEntry k x ++ [.integer neg.value] ++ gaussianFFTMemoryScalarCells (x.1, neg.value)⟩

def gaussianMemoryFFTControlPositive (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) : GaussianDivisionMemoryResult (GaussianFFTControlRun k) :=
  let inputs := xs.map (gaussianMemoryFFTConjugate k)
  let ys := inputs.map (fun r => r.erasure)
  let r := gaussianMemoryFFTControl D k t ys
  let outputs := r.erasure.binary.run.values.map (gaussianMemoryFFTConjugate k)
  let values := outputs.map (fun r => r.erasure)
  let cells := [.natural (gaussianScanNatPow2 k).value, .natural (gaussianScanNatPow2 k).value,
      .natural (gaussianScanNatPow2 k).value, .natural (gaussianScanNatPow2 k).value,
      .natural r.erasure.binary.run.products, .natural r.erasure.binary.run.additions, .control 32] ++
    gaussianFFTMemoryCollect inputs ++ r.allocations ++ gaussianFFTMemoryCollect outputs
  ⟨⟨⟨⟨values, r.erasure.binary.run.products, r.erasure.binary.run.additions⟩,
    r.erasure.binary.charge + (∑ j : Fin (2 ^ k), (xs[j.val].2.natAbs.size + 1)) +
      (∑ j : Fin (2 ^ k), (r.erasure.binary.run.values[j.val].2.natAbs.size + 1))⟩,
    r.erasure.controlCharge + (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) +
      (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.erasure.binary.run.values[j.val])⟩,
    r.scanCharge + (∑ j : Fin (2 ^ k), inputs[j.val].scanCharge) +
      (∑ j : Fin (2 ^ k), outputs[j.val].scanCharge), cells⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
