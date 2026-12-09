import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellGridParameters
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
/-! Monotonicity of the actual runtime-index parameter-generation allowance.
This changes only the declared allowance; the same machines still produce
the original pair, denominator and certified precision.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellParameterResourceMonotonicity

theorem sizeBudget_mono (H c : ℕ) {k K : ℕ} (hk : k ≤ K) :
    PaidPellGridParameters.sizeBudget H c k ≤ PaidPellGridParameters.sizeBudget H c K := by
  dsimp only [PaidPellGridParameters.sizeBudget, PaidPellParameters.sizeBudget,
    PellRuntimeData.sizeBase, PellRuntimeData.width, PaidPellPrecision.sizeBudget,
    PaidPellPrecision.sourceSize, PaidPellPrecision.width, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget]
  gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellParameterResourceMonotonicity
