import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEAccuracy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Strict consumers of the actual finite ODE packet and original full-H/Y0
integral. No numerical-success or coefficient-value law is supplied. These
tests do not assert CPU/bit costs or a sampled readout algorithm. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaODEAccuracyRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- The complete same-array observable is compared with the literal original
-- Bochner matrix integral, not a caller-supplied target or successful ODE.
example (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    ‖BoundaryMajoranaLinear.observable
        (BoundaryMajoranaArrayNorm.arrayCoefficients (BoundaryMajoranaODEData.tailInput x T eps))-
      (∫ t in (0 : ℝ)..(T : ℝ),
        (FilteredEvolution.hamiltonianDynamics
          (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
          (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
            (FilteredEvolution.PauliChain.single (n x) .Y 0))‖ ≤ (eps : ℝ)/16 :=
  BoundaryMajoranaODEAccuracy.observable_integral_error x T eps heps hn

private def negativeField : Input where
  fields := #[(-1 : ℚ)]
  bonds := #[]
  bonds_size := by decide

-- The column generator is K-transpose: negative h reverses the two onsite
-- signs, by the actual producer's onsite identity and the literal signed input.
example :
    BoundaryMajoranaSparseGenerator.tableEntry negativeField ⟨0,by decide⟩ ⟨1,by decide⟩=2 ∧
    BoundaryMajoranaSparseGenerator.tableEntry negativeField ⟨1,by decide⟩ ⟨0,by decide⟩= -2 := by
  have hu := BoundaryMajoranaSparseGenerator.onsite_upper negativeField (⟨0,by decide⟩ : Fin (n negativeField))
  have hl := BoundaryMajoranaSparseGenerator.onsite_lower negativeField (⟨0,by decide⟩ : Fin (n negativeField))
  norm_num [BoundaryMajoranaSparseGenerator.field,BoundaryMajoranaTailData.coefficient,negativeField] at hu hl
  exact ⟨hu,hl⟩

-- Zero time emits the actual full-length stored zero array.
example (x : Input) (eps : ℚ) :
    (BoundaryMajoranaODEData.produce x 0 eps).v=Array.replicate (2*n x) 0 :=
  BoundaryMajoranaODEData.produce_zero_time x eps

-- Empty coefficient storage and the original scalar T*I are different
-- objects; both branches are retained without constructing a Fin 0 seed.
example (x : Input) (T eps : ℚ) (hn : n x=0) :
    (BoundaryMajoranaODEData.produce x T eps).v=#[] ∧
      (∫ t in (0 : ℝ)..(T : ℝ),
        (FilteredEvolution.hamiltonianDynamics
          (FilteredEvolution.PauliChain.full 0 (fieldsReal x) (bondsReal x))
          (FilteredEvolution.PauliChain.full_hermitian 0 (fieldsReal x) (bondsReal x))).flow t
            (FilteredEvolution.PauliChain.single 0 .Y 0))=
        (T : ℝ) • (1 : Matrix (Reg 0) (Reg 0) ℂ) :=
  ⟨BoundaryMajoranaODEData.produce_zero_chain x T eps hn,
    BoundaryMajoranaIntegral.zero_boundary_integral (fieldsReal x) (bondsReal x) (T : ℝ)⟩

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaODEAccuracyRegression
