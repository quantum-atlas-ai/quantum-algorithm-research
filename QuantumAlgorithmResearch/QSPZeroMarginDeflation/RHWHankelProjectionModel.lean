module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! This finite-data stage pays its actual integer copy/add children and declared
index/output scans. It does not include a matrix solve, arctangent evaluation,
observer evaluation, host allocation or a whole-machine claim. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure RHWHankelProjection (d : ℕ) where
  output : GaussianDyadicArray d
  stages : Vector (GaussianScanResult ℤ) (d+1)
  charge : ℕ

def rhwHankelProjection (d : ℕ) (input : GaussianDyadicArray d) : RHWHankelProjection d :=
  let stages := input.coefficients.map (fun x => gaussianScanIntAdd 0 x.2)
  let values := stages.map (fun r => ((0:ℤ),r.value))
  let output : GaussianDyadicArray d := ⟨input.precision,values⟩
  let charge := 8*(input.precision.size+(d+1).size+8)+∑ j : Fin (d+1),
    (stages[j.val].charge+8*(j.val.size+input.coefficients[j.val].2.natAbs.size+
      values[j.val].2.natAbs.size+4))
  ⟨output,stages,charge⟩

/-- Imaginary coordinate of the actual finite record, not a target-value oracle. -/
noncomputable def rhwHankelDecoded {d : ℕ} (input : GaussianDyadicArray d) (j : Fin (d+1)) : ℝ :=
  (input.coefficients[j.val].2:ℝ)/(2:ℝ)^input.precision

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
