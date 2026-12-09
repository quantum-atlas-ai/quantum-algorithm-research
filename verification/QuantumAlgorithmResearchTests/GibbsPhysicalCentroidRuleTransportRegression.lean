import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidRuleTransport
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


open Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- An empty cell family puts all mass at zero. -/
example : physicalCentroidWeight (fun _ : Fin 0 => (0:ℝ)) none = 1 := by
  simp [physicalCentroidWeight]

/-- A purely scalar 259/32000 plain-energy budget certifies one percent in
the actual positive spectrum under the stated law and cell hypotheses. -/
example
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (τ : Measure ℝ) [IsFiniteMeasure τ] (ν : ξ → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : physicalConvolvedTimeLaw β = τ + ∑ j, ν j)
    (l r z R q e v a : ξ → ℝ) (T : ℝ)
    (hz : ∀ j, z j ∈ Icc (l j) (r j))
    (hs : ∀ j, ∀ᵐ u ∂ν j, u ∈ Icc (l j) (r j))
    (hR : ∀ j, ∀ u ∈ Icc (l j) (r j), |u| ≤ R j)
    (he : ∀ j, |∫ u, u-z j ∂ν j| ≤ e j) (hv : ∀ j, (∫ u, (u-z j)^2 ∂ν j) ≤ v j)
    (ha : ∀ j, |(ν j).real univ-q j| ≤ a j)
    (htI : Integrable (fun u : ℝ => dllCentroidBudgetGrowth |u|) τ)
    (ht : (∫ u : ℝ, dllCentroidBudgetGrowth |u| ∂τ) ≤ T)
    (hq : ∀ j, 0 ≤ q j) (hqs : ∑ j, q j ≤ 1)
    (hbudget : physicalCentroidBudget (|β| * (k:ℝ) * K) z R e v a T ≤ 259/32000) :
    (99/100:ℝ) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalCentroidWeight q i) (physicalCentroidTime β z) ∧
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalCentroidWeight q i) (physicalCentroidTime β z) ≤
      (101/100:ℝ) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h := physicalPauliProduct_centroidRule_gap_oneTenth hn w J hH hβ K hK0 k hk1 hk hK hsmall
    τ ν hsplit l r z R q e v a T hz hs hR he hv ha htI ht hq hqs
    (b := 259/32000) (η := 1/100) (by norm_num) hbudget (by norm_num) (by norm_num)
  simpa only [show (1:ℝ)-1/100=99/100 by norm_num, show (1:ℝ)+1/100=101/100 by norm_num] using h

#print axioms physicalCentroidWeight_nonnegative
#print axioms physicalPauliProduct_centroidRule_error_oneTenth
#print axioms physicalPauliProduct_centroidRule_gap_oneTenth

end QuantumAlgorithmResearch.GibbsParentHamiltonian
