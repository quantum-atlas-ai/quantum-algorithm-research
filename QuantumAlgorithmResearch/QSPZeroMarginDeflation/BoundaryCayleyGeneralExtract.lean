import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyGeneralModel
set_option backward.isDefEq.respectTransparency false
/-! The actual source guards and child executions of the general selector.
References follow the same source guards and do not depend on precision. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem boundary_cayley_general_run_extract (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyGeneralResult) (hr : boundaryCayleyGeneralRun p s = some r) :
    match r with
    | .known k =>
      (boundaryCayleyDefect p).c4 = 0 ∧
      boundaryCayleyKnownPoleRun p s = some k ∧
      boundaryCayleyGeneralReference p = boundaryCayleyKnownPoleReference p
    | .whole w =>
      (boundaryCayleyDefect p).c4 ≠ 0 ∧
      boundaryCayleyRecognize p = some w.block ∧
      boundaryCayleyFiniteRun p s = some w ∧
      w = boundaryCayleyFiniteBuild p w.block s ∧
      boundaryCayleyGeneralReference p = boundaryCayleyComplement p w.block
    | .linear t =>
      (boundaryCayleyDefect p).c4 ≠ 0 ∧
      boundaryCayleyRecognize p = none ∧
      boundaryCayleyRotationRun p s = some t ∧
      boundaryCayleyGeneralReference p = boundaryCayleyRotationReference p := by
  by_cases hc : (boundaryCayleyDefect p).c4 = 0
  · cases hk : boundaryCayleyKnownPoleRun p s with
    | none =>
      simp only [boundaryCayleyGeneralRun,if_pos hc,hk,Option.map_none] at hr
      cases hr
    | some k =>
      have he : BoundaryCayleyGeneralResult.known k = r := by
        simpa only [boundaryCayleyGeneralRun,if_pos hc,hk,Option.map_some,
          Option.some.injEq] using hr
      subst r
      exact ⟨hc,rfl,by simp only [boundaryCayleyGeneralReference,if_pos hc]⟩
  · cases hb : boundaryCayleyRecognize p with
    | some b =>
      have he : BoundaryCayleyGeneralResult.whole (boundaryCayleyFiniteBuild p b s) = r := by
        simpa only [boundaryCayleyGeneralRun,if_neg hc,hb,Option.some.injEq] using hr
      subst r
      refine ⟨hc,rfl,?_,rfl,?_⟩
      · simp only [boundaryCayleyFiniteRun,hb]
      · simp only [boundaryCayleyGeneralReference,if_neg hc,hb]
        rfl
    | none =>
      cases ht : boundaryCayleyRotationRun p s with
      | none =>
        simp only [boundaryCayleyGeneralRun,if_neg hc,hb,ht,Option.map_none] at hr
        cases hr
      | some t =>
        have he : BoundaryCayleyGeneralResult.linear t = r := by
          simpa only [boundaryCayleyGeneralRun,if_neg hc,hb,ht,Option.map_some,
            Option.some.injEq] using hr
        subst r
        exact ⟨hc,rfl,rfl,by simp only [boundaryCayleyGeneralReference,if_neg hc,hb]⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
