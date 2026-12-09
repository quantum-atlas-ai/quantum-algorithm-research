module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationPairBound
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Actual source cross weights versus population weights

These scalar inequalities bound the magnitude of a matched coherence edge
by the arithmetic mean of the two population-fiber edge weights. They do not
assert a Loewner comparison from entrywise bounds: the later complex-vector
absolute-value argument is a separate obligation.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The undamped cross coefficient is bounded by the sum of the two actual
population weights, including coincident frequencies and arbitrary real beta. -/
theorem fullPopulation_sourceCross_cosh_le_self_add (β d e : ℝ) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e * Real.cosh (β * (d - e) / 4) ≤
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β e e := by
  let x := Real.exp (-(β ^ 2 / 8) * d ^ 2)
  let y := Real.exp (-(β ^ 2 / 8) * e ^ 2)
  let t := β * (d - e) / 4
  have hd : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * x * x := by
    dsimp only [x]
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have he : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β e e = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * y * y := by
    dsimp only [y]
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hcross : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * x * y * Real.exp (-(t ^ 2)) := by
    dsimp only [x, y, t]
    rw [show Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(β ^ 2 / 8) * d ^ 2) *
        Real.exp (-(β ^ 2 / 8) * e ^ 2) * Real.exp (-((β * (d - e) / 4) ^ 2)) =
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Real.exp (-(β ^ 2 / 8) * d ^ 2) *
          Real.exp (-(β ^ 2 / 8) * e ^ 2) *
          Real.exp (-((β * (d - e) / 4) ^ 2))) by ring,
      ← Real.exp_add, ← Real.exp_add, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight]
    congr 2
    ring
  have hx : 0 ≤ x := Real.exp_nonneg _
  have hy : 0 ≤ y := Real.exp_nonneg _
  have hσ := mul_le_mul_of_nonneg_left
    (fullPopulation_exp_neg_sq_mul_cosh_le_one t)
    (mul_nonneg (mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le hx) hy)
  have ham : 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * x * y ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * x * x + Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * y * y := by
    nlinarith [mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (sq_nonneg (x - y))]
  change 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e * Real.cosh t ≤ _
  rw [hcross, hd, he]
  nlinarith only [hσ, ham]

/-- The damped coefficient obeys the same population-fiber magnitude bound. -/
theorem fullPopulation_sourceCross_le_self_add (β d e : ℝ) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e ≤
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β e e := by
  have ht : 1 ≤ Real.cosh (β * (d - e) / 4) := by
    have hp := Real.cosh_pos (β * (d - e) / 4)
    have hs := Real.cosh_sq_sub_sinh_sq (β * (d - e) / 4)
    nlinarith [sq_nonneg (Real.sinh (β * (d - e) / 4))]
  calc
    _ = 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e * 1 := by ring
    _ ≤ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e * Real.cosh (β * (d - e) / 4) :=
      mul_le_mul_of_nonneg_left ht
        (mul_nonneg (by norm_num) (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β d e).le)
    _ ≤ _ := fullPopulation_sourceCross_cosh_le_self_add β d e

end QuantumAlgorithmResearch.GibbsParentHamiltonian
