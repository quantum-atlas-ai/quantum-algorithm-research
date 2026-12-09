import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaLinear
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Actual Pauli-chain CAR, norm transport and signed finite packet boundaries.
The empty Majorana sum and empty-tensor observable are deliberately distinct. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryBoundaryMajoranaRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory BoundaryMajoranaAlgebra TaylorTreeRotation
open scoped Matrix.Norms.L2Operator

example (n : ℕ) (h J : ℕ → ℝ) :
    FilteredEvolution.PauliChain.full n h J=
      (∑ j : Fin n,h j.val • (Complex.I • (gamma (j,false)*gamma (j,true))))+
        ∑ j : Fin (n-1),J j.val •
          (Complex.I • (gamma (bondLeft j,true)*gamma (bondRight j,false))) :=
  full_reconstruction n h J

example {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    ‖BoundaryMajoranaLinear.observable v-BoundaryMajoranaLinear.observable w‖=
      Real.sqrt (∑ a,(v a-w a)^2) :=
  BoundaryMajoranaLinear.difference_norm v w

example (v : MajoranaIndex 0 → ℝ) :
    BoundaryMajoranaLinear.observable v=0 ∧
      PaidLocalY.localTarget 0=(1 : Matrix (Reg 0) (Reg 0) ℂ) :=
  ⟨BoundaryMajoranaLinear.observable_zero_qubits v,boundary_zero⟩

-- A negative isolated pivot requires a signed half turn, not identity.
example : BoundaryMajoranaGivensData.signedHalfData 1 1 0 true false=(0,1) := by
  norm_num [BoundaryMajoranaGivensData.signedHalfData,BoundaryMajoranaGivensData.signedData,
    BoundaryMajoranaGivensData.swapData,TaylorControlledNode.halfPacket,
    packet,RawRotation.data,massRoot]

-- The error concerns the full squared rotation; the finite half angle is
-- never assumed to equal the ideal algebraic half angle.
example (A D b : ℕ) (nc ns : Bool) (hD : 0<D) (hAD : A≤D) :
    ‖realRotation (BoundaryMajoranaGivensData.signedHalfData A D b nc ns)*
        realRotation (BoundaryMajoranaGivensData.signedHalfData A D b nc ns)-
      TaylorTreeRotation.planeRotation
        (BoundaryMajoranaGivensData.signReal nc*Real.sqrt ((A:ℝ)/D))
        (BoundaryMajoranaGivensData.signReal ns*Real.sqrt (1-(A:ℝ)/D))‖ ≤4/(2:ℝ)^b :=
  BoundaryMajoranaGivensData.signedHalfData_square_error A D b nc ns hD hAD

end QuantumAlgorithmResearchTests.DenseHistoryBoundaryMajoranaRegression
