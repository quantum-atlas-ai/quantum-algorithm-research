import QuantumAlgorithmResearch.GibbsParentHamiltonian.PairedShellClock

open QuantumAlgorithmResearch.GibbsParentHamiltonian

-- The physical 4|J| difference is evaluated at the actual physical time.
-- Its characteristic function has no extra factor of two.
example (β J : ℝ) (h : 0 < J) :
    Real.cos ((4*J) * pairedShellTime β (4*J)) =
      Real.exp (-(β^2*J^2)) / Real.cosh (β*J) := by
  rw [pairedShellTime_cos β (4*J) (4*J) (by positivity) (Or.inr (Or.inl rfl))]
  unfold fullClockSymbol
  congr 2 <;> ring

#print axioms ckgSourceDampedForm_eq_pairedShell
#print axioms physicalCkgDampedEnergy_eq_pairedShell_nodes
