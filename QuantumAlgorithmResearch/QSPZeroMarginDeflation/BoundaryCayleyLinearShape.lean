import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearSourceModel
set_option backward.isDefEq.respectTransparency false
/-! Exact finite-chart shape of every successful executable contact packet. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Extract the actual nonzero linear Euclid output, without a source promise. -/
theorem boundary_cayley_linear_contact_extract (p : BoundaryCayleyInput)
    (r : BoundaryCayleyContactResult) (hrun : boundaryCayleyContactRun p = some r) :
    ∃ a b : ℚ, 0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4 ∧ b ≠ 0 ∧
      boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) = some [a,b] ∧
      r = boundaryCayleyContactBuild [a,b] a b := by
  by_cases hp : 0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4
  · rw [boundaryCayleyContactRun,if_pos hp] at hrun
    cases hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) with
    | none => rw [hg] at hrun; contradiction
    | some g =>
      rw [hg] at hrun
      cases g with
      | nil => cases hrun
      | cons a as =>
        cases as with
        | nil => cases hrun
        | cons b bs =>
          cases bs with
          | cons c cs => cases hrun
          | nil =>
            dsimp only at hrun
            by_cases hb : b = 0
            · rw [if_pos hb] at hrun
              contradiction
            · rw [if_neg hb] at hrun
              exact ⟨a,b,hp.1,hp.2,hb,rfl,(Option.some.inj hrun).symm⟩
  · rw [boundaryCayleyContactRun,if_neg hp] at hrun
    contradiction

private theorem finite_cayley_point_ne_one (t : ℝ) : boundaryCayleyPoint t ≠ 1 := by
  have hd : (t : ℂ) + Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  intro h
  have he := (div_eq_iff hd).mp h
  have hi := congrArg Complex.im he
  norm_num at hi

/-- Full G3: the stored point is exactly the finite Cayley-chart point. -/
theorem boundary_cayley_linear_contact_chart_certificate :
    ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      boundaryCayleyContactRun p = some r →
      0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
        boundaryCayleyContactPoint r = boundaryCayleyPoint (r.coordinate : ℝ) := by
  intro p r hrun
  obtain ⟨a,b,_,_,_,_,hr⟩ := boundary_cayley_linear_contact_extract p r hrun
  subst r
  refine ⟨boundary_cayley_rat_contact_build_den_pos [a,b] a b, ?_, ?_⟩
  · rw [boundary_cayley_rat_contact_build_point]
    exact finite_cayley_point_ne_one _
  · exact boundary_cayley_rat_contact_build_point [a,b] a b

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
