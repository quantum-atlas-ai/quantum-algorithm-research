import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel
set_option backward.isDefEq.respectTransparency false
/-! Source-only executable dispatch among the three unchanged actual producers.
The reference uses exactly the same source guards, but is mathematical only and
fixed BEFORE all target precisions. No root, canonical, gcd or proof executes. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

inductive BoundaryCayleyGeneralResult where
  | known (payload : BoundaryCayleyKnownPoleResult)
  | whole (payload : BoundaryCayleyFiniteResult)
  | linear (payload : BoundaryCayleyRotationResult)
  deriving Repr, DecidableEq

def boundaryCayleyGeneralOutput : BoundaryCayleyGeneralResult → GaussianDyadicArray 2
  | .known k => boundaryCayleyKnownPoleOutput k
  | .whole w => w.output
  | .linear t => t.output

/-- Only integer guards and old actual payloads are used. The whole result is
exactly the old FiniteBuild on this actual recognized block, not a chosen root. -/
def boundaryCayleyGeneralRun (p : BoundaryCayleyInput) (s : ℕ) :
    Option BoundaryCayleyGeneralResult :=
  if (boundaryCayleyDefect p).c4 = 0 then
    (boundaryCayleyKnownPoleRun p s).map BoundaryCayleyGeneralResult.known
  else
    match boundaryCayleyRecognize p with
    | some b => some (.whole (boundaryCayleyFiniteBuild p b s))
    | none => (boundaryCayleyRotationRun p s).map BoundaryCayleyGeneralResult.linear

/-- No precision parameter and no executable access to this comparison. The
original P is not amplitude-reduced and the comparison is never scaled to W. -/
noncomputable def boundaryCayleyGeneralReference (p : BoundaryCayleyInput) : Polynomial ℂ :=
  if (boundaryCayleyDefect p).c4 = 0 then boundaryCayleyKnownPoleReference p
  else
    match boundaryCayleyRecognize p with
    | some b => boundaryCayleyComplement p b
    | none => boundaryCayleyRotationReference p

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
