import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurMatrixData
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer 3x3 determinant and adjugate over bounded Schur entries

Each 2x2 cofactor and the first-row determinant expansion execute actual binary
multiplications and declared integer scan additions/subtractions, charging all
input and output word copies. Finite signed division and operator rounding
remain separate algorithms.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

structure Q1IntegerAdjugateRun where
  determinant : ℤ
  adjugate : Matrix (Fin 3) (Fin 3) ℤ
  charge : ℕ

/-- Explicit 3x3 cofactors and first-row determinant expansion with full scan accounting. -/
def q1IntegerAdjugateScan (M : Matrix (Fin 3) (Fin 3) ℤ) : Q1IntegerAdjugateRun :=
  let inputs := ∑ i : Fin 3, ∑ j : Fin 3, ((M i j).natAbs.size + 1)
  let p₀₀a := gaussianScanIntMul (M 1 1) (M 2 2)
  let p₀₀b := gaussianScanIntMul (M 1 2) (M 2 1)
  let c₀₀ := gaussianScanIntSub p₀₀a.value p₀₀b.value
  let p₀₁a := gaussianScanIntMul (M 1 2) (M 2 0)
  let p₀₁b := gaussianScanIntMul (M 1 0) (M 2 2)
  let c₀₁ := gaussianScanIntSub p₀₁a.value p₀₁b.value
  let p₀₂a := gaussianScanIntMul (M 1 0) (M 2 1)
  let p₀₂b := gaussianScanIntMul (M 1 1) (M 2 0)
  let c₀₂ := gaussianScanIntSub p₀₂a.value p₀₂b.value
  let p₁₀a := gaussianScanIntMul (M 0 2) (M 2 1)
  let p₁₀b := gaussianScanIntMul (M 0 1) (M 2 2)
  let c₁₀ := gaussianScanIntSub p₁₀a.value p₁₀b.value
  let p₁₁a := gaussianScanIntMul (M 0 0) (M 2 2)
  let p₁₁b := gaussianScanIntMul (M 0 2) (M 2 0)
  let c₁₁ := gaussianScanIntSub p₁₁a.value p₁₁b.value
  let p₁₂a := gaussianScanIntMul (M 0 1) (M 2 0)
  let p₁₂b := gaussianScanIntMul (M 0 0) (M 2 1)
  let c₁₂ := gaussianScanIntSub p₁₂a.value p₁₂b.value
  let p₂₀a := gaussianScanIntMul (M 0 1) (M 1 2)
  let p₂₀b := gaussianScanIntMul (M 0 2) (M 1 1)
  let c₂₀ := gaussianScanIntSub p₂₀a.value p₂₀b.value
  let p₂₁a := gaussianScanIntMul (M 0 2) (M 1 0)
  let p₂₁b := gaussianScanIntMul (M 0 0) (M 1 2)
  let c₂₁ := gaussianScanIntSub p₂₁a.value p₂₁b.value
  let p₂₂a := gaussianScanIntMul (M 0 0) (M 1 1)
  let p₂₂b := gaussianScanIntMul (M 0 1) (M 1 0)
  let c₂₂ := gaussianScanIntSub p₂₂a.value p₂₂b.value
  let d₀ := gaussianScanIntMul (M 0 0) c₀₀.value
  let d₁ := gaussianScanIntMul (M 0 1) c₀₁.value
  let d₂ := gaussianScanIntMul (M 0 2) c₀₂.value
  let d₀₁ := gaussianScanIntAdd d₀.value d₁.value
  let det := gaussianScanIntAdd d₀₁.value d₂.value
  let adjugate := !![c₀₀.value, c₁₀.value, c₂₀.value;
    c₀₁.value, c₁₁.value, c₂₁.value; c₀₂.value, c₁₂.value, c₂₂.value]
  let copies := det.value.natAbs.size + 1 + ∑ i : Fin 3, ∑ j : Fin 3, ((adjugate i j).natAbs.size + 1)
  ⟨det.value, adjugate, inputs +
    p₀₀a.charge + p₀₀b.charge + c₀₀.charge +
    p₀₁a.charge + p₀₁b.charge + c₀₁.charge +
    p₀₂a.charge + p₀₂b.charge + c₀₂.charge +
    p₁₀a.charge + p₁₀b.charge + c₁₀.charge +
    p₁₁a.charge + p₁₁b.charge + c₁₁.charge +
    p₁₂a.charge + p₁₂b.charge + c₁₂.charge +
    p₂₀a.charge + p₂₀b.charge + c₂₀.charge +
    p₂₁a.charge + p₂₁b.charge + c₂₁.charge +
    p₂₂a.charge + p₂₂b.charge + c₂₂.charge +
    d₀.charge + d₁.charge + d₂.charge + d₀₁.charge + det.charge + copies⟩

/-- Adjugate and determinant run over the executed integer Schur matrix of a frequency pair. -/
def q1AngleSchurAdjugateScan (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Q1IntegerAdjugateRun :=
  q1IntegerAdjugateScan (q1AngleSchurMatrixScan N j l B).entries

end QuantumAlgorithmResearch.RitzQuantumAccess
