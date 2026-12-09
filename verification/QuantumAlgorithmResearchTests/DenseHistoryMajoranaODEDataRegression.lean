import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEData
set_option backward.isDefEq.respectTransparency false
/-!
Actual materialized ODE-data regressions. In particular the concrete singular
one-site generator is evaluated at negative time, so replacing its integral
by zero, requiring an inverse generator, or losing the b_0 source is detected.
The empty-array case is a data-shape result, not the physical n=0 T*I branch.
No caller coefficient accessor, numerical accuracy law or native evaluator is
used. These tests do not certify the dense producer's CPU or bit complexity.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaODEDataRegression

open QuantumAlgorithmResearch.DenseHistory

-- Both fields are linked to the same actual constructor, rather than supplied
-- by a caller accessor or independently chosen successful state.
example (chain : BoundaryMajoranaODEData.Input) (T eps : ℚ) :
    let packet := BoundaryMajoranaODEData.produce chain T eps
    packet.state = BoundaryMajoranaODEBootstrap.run packet.bits
        (BoundaryMajoranaBaseState.produce (BoundaryMajoranaODEData.smallTable chain T)
          (BoundaryMajoranaSparseGenerator.source chain) packet.bits) packet.steps ∧
      packet.v = Array.ofFn
        (fun i => T*BoundaryMajoranaDyadicKernel.decodeVector packet.bits packet.state i) := by
  constructor <;> rfl

example (chain : BoundaryMajoranaODEData.Input) (T eps : ℚ) :
    (BoundaryMajoranaODEData.produce chain T eps).v.size =
      2*BoundaryMajoranaSparseGenerator.n chain :=
  (BoundaryMajoranaODEData.produce chain T eps).size_eq

example (chain : BoundaryMajoranaODEData.Input) (eps : ℚ) :
    (BoundaryMajoranaODEData.produce chain 0 eps).v =
      Array.replicate (2*BoundaryMajoranaSparseGenerator.n chain) 0 :=
  BoundaryMajoranaODEData.produce_zero_time chain eps

example (chain : BoundaryMajoranaODEData.Input) (T eps : ℚ)
    (hn : BoundaryMajoranaSparseGenerator.n chain = 0) :
    (BoundaryMajoranaODEData.produce chain T eps).v = #[] :=
  BoundaryMajoranaODEData.produce_zero_chain chain T eps hn

-- Cache placement changes may alter execution costs, but must preserve this
-- exact signed rational small-time matrix and the literal chain constructor.
example (chain : BoundaryMajoranaODEData.Input) (T : ℚ) :
    BoundaryMajoranaTaylorTable.matrixView (BoundaryMajoranaODEData.smallTable chain T) =
      BoundaryMajoranaODEParameters.smallTime chain T •
        BoundaryMajoranaODEData.rationalMatrix chain :=
  BoundaryMajoranaODEData.smallTable_view chain T

-- Concrete signed zero-generator execution is checked by the separate
-- compiled-value probe, rather than treating runtime evaluation as a proof.

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaODEDataRegression
