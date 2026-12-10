import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGap
set_option backward.isDefEq.respectTransparency false
/-! The canonical projector promise follows from actual spectral support.
Neither an eigenvector ordering nor a caller spectral-support law is supplied. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryOneSiteCanonicalGapRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical Matrix.Norms.L2Operator

example (a ω Δ : ℝ) (hω : 0<ω) (hωa : ω ≤ a)
    (hΔ : 0<Δ) (hΔω : Δ ≤ ω) (O : Matrix Bool Bool ℂ) :
    FilteredEvolution.ObservableBohrGap (OneSiteHalmosOracle.hamiltonian a (ω/2))
      (OneSiteHalmosGap.hamiltonian_hermitian a ω hω hωa) O Δ :=
  OneSiteHalmosGap.actual_observableBohrGap a ω Δ hω hωa hΔ hΔω O

example (a ω : ℝ)
    (hH : (OneSiteHalmosOracle.hamiltonian a (ω/2)).IsHermitian) (j : Bool) :
    hH.eigenvalues j=a ∨ hH.eigenvalues j=a-ω :=
  OneSiteHalmosGap.eigenvalue_support a ω hH j

end QuantumAlgorithmResearchTests.DenseHistoryOneSiteCanonicalGapRegression
