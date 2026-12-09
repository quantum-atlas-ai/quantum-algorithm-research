import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def tableGenerationRowWords (row : Array GaussianDyadicScalar) : ℕ := row.size.size + 1 + gaussianStoredRowBits row

def tableGenerationPiWords (r : GaussianCountedPi) : ℕ := r.value.numerator.natAbs.size + r.value.denominator.size + r.arithmetic.multiplications.size + r.arithmetic.additions.size + r.arithmetic.divisions.size + 5

def tableGenerationRow (pi : GaussianLogFraction) (b level : ℕ) :
    GaussianPrimitiveLiveRun (GaussianExpScalarExtension (GaussianScanResult (Array GaussianDyadicScalar))) :=
  let count := gaussianScanNatPow2 level
  let entries := Vector.ofFn (fun j : Fin count.value => tableGenerationEntry pi b level j.val)
  let previous : GaussianScanResult (Array GaussianDyadicScalar) :=
    ⟨(entries.map (fun r => r.previous.previous.value)).toArray,
      count.charge + 8 * (b.size + level.size + count.value.size + 8) +
      ∑ j : Fin count.value, (entries[j.val].previous.previous.charge +
        8 * (j.val.size + entries[j.val].previous.previous.value.1.natAbs.size +
          entries[j.val].previous.previous.value.2.natAbs.size + 8))⟩
  let old : GaussianExpScalarExtension (GaussianScanResult (Array GaussianDyadicScalar)) := ⟨previous, Finset.univ.sup (fun j : Fin count.value => entries[j.val].previous.expScalarPeak)⟩
  let inputs := b.size + level.size + pi.numerator.natAbs.size + pi.denominator.size + count.value.size + 16
  ⟨old, inputs + 2 * tableGenerationRowWords previous.value +
    Finset.univ.sup (fun j : Fin count.value => entries[j.val].peak)⟩


def tableGenerationStorage (b k : ℕ) :
    GaussianPrimitiveLiveRun (GaussianExpScalarExtension (GaussianTableScanExtension (GaussianPiExtension (GaussianFFTStoredTable k)))) :=
  let p := gaussianScanNatAdd b 4
  let pi := gaussianScanPi p.value
  let rows := Vector.ofFn (fun l : Fin k => tableGenerationRow pi.value.value b l.val)
  let previous : GaussianTableScanExtension (GaussianPiExtension (GaussianFFTStoredTable k)) :=
    ⟨⟨rows.map (fun r => r.previous.previous.value), pi.charge⟩,
      p.charge + 8 * (b.size + k.size + k + 8) +
      ∑ l : Fin k, (rows[l.val].previous.previous.charge + 8 * (k.size + l.val.size + 8))⟩
  let old : GaussianExpScalarExtension (GaussianTableScanExtension (GaussianPiExtension (GaussianFFTStoredTable k))) := ⟨previous, Finset.univ.sup (fun l : Fin k => rows[l.val].previous.expScalarPeak)⟩
  let base := b.size + k.size + p.value.size + tableGenerationPiWords pi.value + 16
  ⟨old, base + 2 * gaussianStoredTableFootprint previous.previous.previous +
    Finset.univ.sup (fun l : Fin k => rows[l.val].peak)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
