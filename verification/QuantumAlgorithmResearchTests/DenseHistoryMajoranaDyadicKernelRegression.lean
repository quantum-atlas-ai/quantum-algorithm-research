import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicKernel
set_option backward.isDefEq.respectTransparency false
/-! A signed exact case distinguishes simultaneous OLD-state evaluation
from incorrectly using the new squared matrix in the vector average. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaDyadicKernelRegression

open Matrix QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicKernel

private def signedOld : State 1 where
  Z := Vector.ofFn (fun _ => Vector.ofFn (fun _ => -1))
  z := Vector.ofFn (fun _ => 1)

example : entry (double 0 signedOld) ⟨0,by decide⟩ ⟨0,by decide⟩=1 := by decide
example : coordinate (double 0 signedOld) ⟨0,by decide⟩=0 := by decide

private def negativeFloor : State 1 where
  Z := Vector.ofFn (fun _ => Vector.ofFn (fun _ => -1))
  z := Vector.ofFn (fun _ => -1)

example : coordinate (double 1 negativeFloor) ⟨0,by decide⟩= -1 := by decide

example (p : ℕ) (old : State 0) : (decodedVectorArray p (double p old)).size=0 :=
  decodedVectorArray_size p (double p old)

example {d : ℕ} (p : ℕ) (old : State d) :
    decodeVector p (double p old)=fun i =>
      QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock.dyadicRound p
        ((decodeVector p old i+(decodeMatrix p old*ᵥdecodeVector p old) i)/2) :=
  double_decodeVector_eq p old

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaDyadicKernelRegression
