import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIdealFold
set_option backward.isDefEq.respectTransparency false
/-! The same producer order and original signed array, with the essential
dimension restriction. A negative singleton must retain its sign. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaIdealFoldRegression

open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaTailData BoundaryMajoranaIdealFold
open scoped Classical

example (v : Array ℚ) (b : ℕ) (hv : 2 ≤ v.size) :
    (produce v b).foldl (fun u p => stepAt v p.pivot.val u)
      (fun i : Fin v.size => (coefficient v i.val:ℝ))=
      (fun i : Fin v.size => if i.val=0 then Real.sqrt (tailMass v 0:ℝ) else 0) :=
  producedIdealFold_eliminates v b hv

example : idealFold (#[-1]:Array ℚ) ⟨0,by decide⟩=(-1:ℝ) := by
  norm_num [idealFold,original,coefficient]

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaIdealFoldRegression
