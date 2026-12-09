import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEuclidModel
/-! Execution regressions for the recovered, not-yet-generically-certified
Euclid program. These ground kernel checks do NOT prove general division/gcd
correctness, completeness, source contact geometry or a bit-cost bound. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryCayleyEuclidExecutionRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

example : boundaryCayleyRatTrim [0,1,0,0] = [0,1] := by decide +kernel
example : boundaryCayleyRatTrim [0,0] = [] := by decide +kernel
example : boundaryCayleyRatDivRun [1,2] [0,0] = none := by decide +kernel
example : boundaryCayleyRatDivRun [0,0] [1] = some ⟨[],[]⟩ := by decide +kernel
example : boundaryCayleyRatDivRun [1,1,1,1,1] [1] =
    some ⟨[1,1,1,1,1],[]⟩ := by decide +kernel
example : boundaryCayleyRatDivAux 4 [1,1,1,1,1] [1] [] = none := by decide +kernel
example : boundaryCayleyRatDivRun [1,1,1,1,1,1] [1] = none := by decide +kernel

-- All-zero input is a valid zero gcd; returned associates need not be monic.
example : boundaryCayleyRatEuclidRun [0,0] [] = some [] := by decide +kernel
example : boundaryCayleyRatEuclidRun [2] [4] = some [4] := by decide +kernel

-- Tight outer fuel: first swap followed by four actual divisions.
example : boundaryCayleyRatEuclidRun [0,2,0,1] [1,0,3,0,1] = some [1] := by decide +kernel
example : boundaryCayleyRatEuclidAux 4 [0,2,0,1] [1,0,3,0,1] = none := by decide +kernel

private def unknownContact : BoundaryCayleyInput := ⟨50,-25,100,-50,-38,-41,200⟩

-- Independently calculated with rational long division, not copied from #eval.
example : boundaryCayleyDefect unknownContact = ⟨32000,0,32000,48000,14000⟩ := by
  decide +kernel
example : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource unknownContact)
    (boundaryCayleyRatDerivativeSource unknownContact) =
      some [33600000/169,16800000/169] := by decide +kernel
example : boundaryCayleyContactRun unknownContact =
    some ⟨[33600000/169,16800000/169],-2,3,4,5⟩ := by decide +kernel

-- The c4 guard excludes a hidden contact at infinity (the point z=1).
example : boundaryCayleyContactRun ⟨1,0,0,0,1,0,2⟩ = none := by decide +kernel
example : boundaryCayleyContactRun ⟨0,0,0,0,0,0,0⟩ = none := by decide +kernel
example : boundaryCayleyContactRun ⟨0,0,0,0,0,0,1⟩ = none := by decide +kernel

-- Native code generation is exercised separately; the equalities above are
-- kernel proofs, never native_decide or a reflection axiom.
#eval (boundaryCayleyContactRun unknownContact).map (fun r =>
  (r.coordinate, r.etaRe, r.etaIm, r.etaDen))

end Qatlib.Tests.QSPBoundaryCayleyEuclidExecutionRegression
