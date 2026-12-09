import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleAtomGapOrder
import QuantumAlgorithmResearch.GibbsParentHamiltonian.OneAtomQuadraticAccuracy
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! # Precision, kernel and one-sided spectral bracket for a single physical time atom -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The literal, one-node energy has precisely the Gibbs square-root null line. -/
theorem physicalPauliProduct_singleDllAtom_kernel_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  rw [physicalDllNodeEnergy_oneAtom_zero, ← physicalLocalPauliCkgDampedEnergy_eq_zero_iff hn _ hH hβ]
  have he := physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  have hn0 := mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    (physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
  have hg := physicalCkgDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  constructor <;> intro hz <;> linarith only [he.1, he.2, hz, hn0, hg]

/-- A prescribed full-space relative precision follows from the square-root window. -/
theorem physicalPauliProduct_singleDllAtom_epsilon
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) (htol : 5*(|β| * (k : ℝ) * K) ≤ Real.sqrt ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ε * physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  rw [physicalDllNodeEnergy_oneAtom_zero]
  apply (physicalPauliProduct_singleDllAtom_relative_xsq hn w J hH hβ K hK0 k hk1 hk hK hsmall X).trans
  apply mul_le_mul_of_nonneg_right _ (physicalCkgDampedEnergy_nonneg _ hH hβ _ X)
  have hs := pow_le_pow_left₀ (show 0 ≤ 5*(|β| * (k : ℝ) * K) by positivity) htol 2
  rw [Real.sq_sqrt hε] at hs
  nlinarith only [hs]

/-- The upper energy bound improves the lower spectral endpoint by testing an
attained DLL minimizer. Upper spectral order comes from the Gaussian average. -/
theorem physicalPauliProduct_singleDllAtom_gap_bracket
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ)) :
    (320/387:ℝ)*physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ∧
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ≤
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ)<1) (one_lt_localPauliDimension hn))
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let W := CFC.sqrt (hermGibbs H hH β)
  let δ := physicalLocalPauliCkgDampedPositiveGap n H hH β
  have hcmp (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
    (physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X).2
  have ho := physicalPauliProduct_singleDllAtom_exact_gap_order_oneTenth hn w J hH hβ K hK0 k hk1 hk hK hsmall
  refine ⟨?_, ho.2.1.trans ho.2.2⟩
  rw [ho.1]
  have hfg : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β A) W
      (((320/387:ℝ)*δ)/Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) := by
    intro X
    have hu := (physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hsmall X).2
    have hl := physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ X
    change δ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar W X ≤ physicalCkgDampedEnergy H hH β A X at hl
    change physicalCkgDampedEnergy H hH β A X ≤
      (387/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*physicalDllPlainEnergy H hH β A X) at hu
    change (((320/387:ℝ)*δ)/Qatlib.Concepts.GibbsSource.CkgBounds.ckgC)*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar W X ≤ physicalDllPlainEnergy H hH β A X
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos).mpr
    nlinarith only [hl, hu]
  obtain ⟨i,hip,hi⟩ := physicalLocalPauliDllPlainPositiveGap_attained_of_comparison
    hn H hH hβ hcmp
  have hle : ((320/387:ℝ)*δ)/Qatlib.Concepts.GibbsSource.CkgBounds.ckgC ≤ physicalLocalPauliDllPlainPositiveGap n H hH β := by
    rw [←hi]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _ (physicalDllPlainParentOp_selfAdjoint H hH β A) _
      (physicalDllPlainEnergy_eq_parentOp H hH β A) W (physicalDllPlainParentOp_gibbsRoot H hH β A)
      _ _ hfg hip.ne' _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
  exact ((div_le_iff₀ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos).mp hle).trans_eq (mul_comm _ _)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
