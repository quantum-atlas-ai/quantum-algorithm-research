import QuantumAlgorithmResearch.GibbsParentHamiltonian.FusedProposalNorm
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Interpolate the absolute physical CKG cap with a relative real-time growth
bound, then integrate against the original normalized sech law. -/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem le_geometric_of_two_bounds {z a b θ : ℝ} (hz : 0 ≤ z)
    (ha : z ≤ a) (hb : z ≤ b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    z ≤ a ^ (1-θ) * b ^ θ := by
  calc
    z = z ^ (1-θ) * z ^ θ := by
      rw [← Real.rpow_add_of_nonneg hz (sub_nonneg.mpr hθ') hθ, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz ha (sub_nonneg.mpr hθ'))
      (Real.rpow_le_rpow hz hb hθ) (Real.rpow_nonneg hz _) (Real.rpow_nonneg (hz.trans ha) _)

/-- Only the specified unit input needs to obey the true plain-time growth hypothesis. -/
theorem physicalCkgDampedEnergy_le_growthMoment {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β K v θ : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hmoment : β * (v*θ) < 2*Real.pi) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re = 1)
    (hgrowth : ∀ t : ℝ, physicalCkgTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      K * Real.exp (v*|t|) * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (8 / (2*Real.pi - β*(v*θ))) * (1/Real.sqrt 2)^(1-θ) *
      (K * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)^θ := by
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let E := physicalCkgPlainEnergy H hH β A X
  let B := 1 / Real.sqrt 2
  let C := B^(1-θ) * (K*E)^θ
  have hE : 0 ≤ E := physicalCkgPlainEnergy_nonneg_frame _ _ _ _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hKE := mul_nonneg hK hE
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hKE _)
  have hp (t : ℝ) : physicalCkgTimePlainEnergy H hH β t A X ≤
      Real.exp ((v*θ)*|t|) * C := by
    have hcap := physicalCkgPlainEnergy_le_fusedCap hn H hH hβ (physicalRealTimeEvolution H hH (-t) X)
    rw [hsInner_physicalRealTimeEvolution, hX, mul_one] at hcap
    have hz := physicalCkgPlainEnergy_nonneg_frame H hH β A (physicalRealTimeEvolution H hH (-t) X)
    rw [← physicalCkgTimePlainEnergy_eq_evolved] at hz
    change physicalCkgPlainEnergy H hH β A (physicalRealTimeEvolution H hH (-t) X) ≤ B at hcap
    rw [← physicalCkgTimePlainEnergy_eq_evolved] at hcap
    have hg : physicalCkgTimePlainEnergy H hH β t A X ≤ (K*E)*Real.exp (v*|t|) :=
      (hgrowth t).trans_eq (by dsimp [E,A]; ring)
    apply (le_geometric_of_two_bounds hz hcap hg hθ hθ').trans_eq
    rw [Real.mul_rpow hKE (Real.exp_nonneg _), ← Real.exp_mul,
      show v * |t| * θ = (v*θ)*|t| by ring]
    dsimp only [C]
    ring
  rw [physicalCkgDampedEnergy_eq_timePlainAverage hβ]
  calc
    _ ≤ ∫ t : ℝ, (2*sechTimeDensity β t*Real.exp ((v*θ)*|t|))*C := by
      apply integral_mono (physicalCkgTimePlainEnergy_sech_integrable hβ _ _ _ _)
        ((sechTime_expMoment_integrable hβ hmoment).mul_const C)
      intro t
      exact (mul_le_mul_of_nonneg_left (hp t) (mul_nonneg (by norm_num)
        (sechTimeDensity_pos hβ t).le)).trans_eq (by ring)
    _ = (∫ t : ℝ, 2*sechTimeDensity β t*Real.exp ((v*θ)*|t|)) * C := integral_mul_const _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right (integral_sechTime_expMoment_le hβ hmoment) hC).trans_eq (by
      dsimp [C,B,E,A]; ring)

/-- Spectral conclusion for the original full physical gaps under relative real-time growth.
The pointwise estimate is evaluated at one actual HS-normalized least plain excitation. -/
theorem physicalLocalPauliCkgGaps_le_growthMoment {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β K v θ : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hmoment : β * (v*θ) < 2*Real.pi)
    (hgrowth : ∀ (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ),
      physicalCkgTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        K * Real.exp (v*|t|) * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (8 / (2*Real.pi - β*(v*θ))) * (1/Real.sqrt 2)^(1-θ) *
        (K * physicalLocalPauliCkgPlainPositiveGap n H hH β)^θ := by
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let L := physicalCkgPlainParentOp H hH β A
  let hL := physicalCkgPlainParentOp_selfAdjoint H hH β A
  obtain ⟨i, _, he⟩ := physicalLocalPauliCkgPlainPositiveGap_attained hn H hH hβ
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i
  have hX : L X = (physicalLocalPauliCkgPlainPositiveGap n H hH β : ℂ) • X := by
    rw [← he]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i
  have horth := physicalCkgPlainParent_eigenvector_orthogonal H hH β A X
    (Complex.ofReal_ne_zero.mpr (physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ).ne') hX
  have hunit : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re = 1 := by rw [sourceEigenoperator_hsInner_self L hL i]; rfl
  have he0 : physicalCkgPlainEnergy H hH β A X = physicalLocalPauliCkgPlainPositiveGap n H hH β := by
    rw [physicalCkgPlainEnergy_eq_parentOp]
    change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re = _
    rw [hX, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re, hunit, mul_one]
  have hspec := physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ X
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar,horth] at hspec
  simp only [map_zero,zero_div,sub_zero,hunit,mul_one] at hspec
  have h := physicalCkgDampedEnergy_le_growthMoment hn H hH hβ hK hθ hθ' hmoment X hunit (hgrowth X)
  rw [show physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = _ from he0] at h
  exact hspec.trans h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
