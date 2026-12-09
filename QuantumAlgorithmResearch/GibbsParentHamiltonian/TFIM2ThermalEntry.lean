module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePlainEntry
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ThetaEntries
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Thermal coordinates for every actual full-parent entry

This is the common source bridge used by the population and coherence
sectors. Its coordinates are arbitrary pairs in `Fin 4 × Fin 4`; only
the proposal contraction is left for each sector to evaluate.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

theorem tfim2FullLam_scaled_gap (J h β : ℝ) (i j : Fin 4) :
    β * (tfim2FullLam J h i - tfim2FullLam J h j) =
      tfim2ThermalLam (tfim2FullX J h β) (tfim2FullY J β) i -
        tfim2ThermalLam (tfim2FullX J h β) (tfim2FullY J β) j := by
  rw [mul_sub, tfim2FullLam_scaled, tfim2FullLam_scaled]

theorem tfim2FullPlainMatrix_thermal_entry (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    tfim2FullPlainMatrix J h β p q =
      let ε := tfim2ThermalLam (tfim2FullX J h β) (tfim2FullY J β)
      let Θ := tfim2PlainThetaModel (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h)
      (if p.2 = q.2 then Θ p.1 q.1 else 0) +
      (if p.1 = q.1 then Θ q.2 p.2 else 0) -
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (ε q.1 - ε p.1) (ε q.2 - ε p.2) *
        Real.cosh (((ε q.1 - ε p.1) - (ε q.2 - ε p.2)) / 4) : ℝ) : ℂ) *
        (∑ P : Fin 6, tfim2FullProposal J h P p.1 q.1 *
          tfim2FullProposal J h P q.2 p.2) := by
  dsimp only
  unfold tfim2FullPlainMatrix tfim2FullMatrix
  rw [fullGramMatrix_plain_entry _ _ _ (fun P => tfim2FullProposal_conjTranspose J h P),
    tfim2FullPlainTheta_eq J h β hJ hh]
  rw [tfim2SourceWeight_rescale, tfim2FullLam_scaled_gap, tfim2FullLam_scaled_gap]
  rw [mul_sub, tfim2FullLam_scaled_gap, tfim2FullLam_scaled_gap]

/-- The physical comparison matrix in thermal coordinates, for all 256
entries and arbitrary beta. It uses the actual complete Gram and Theta. -/
theorem tfim2FullDifferenceMatrix_thermal_entry (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    tfim2FullDifferenceMatrix J h β p q =
      let ε := tfim2ThermalLam (tfim2FullX J h β) (tfim2FullY J β)
      let Θ := tfim2PlainThetaModel (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h)
      (((3 / 2 : ℝ) - 1 / Real.cosh ((ε p.1 - ε p.2 - (ε q.1 - ε q.2)) / 4) : ℝ) : ℂ) *
        ((if p.2 = q.2 then Θ p.1 q.1 else 0) +
          (if p.1 = q.1 then Θ q.2 p.2 else 0) -
          ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (ε q.1 - ε p.1) (ε q.2 - ε p.2) *
            Real.cosh (((ε q.1 - ε p.1) - (ε q.2 - ε p.2)) / 4) : ℝ) : ℂ) *
            (∑ P : Fin 6, tfim2FullProposal J h P p.1 q.1 *
              tfim2FullProposal J h P q.2 p.2)) := by
  dsimp only
  rw [tfim2FullDifferenceMatrix_entry,
    tfim2FullPlainMatrix_thermal_entry J h β hJ hh, tfim2Full_damping]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, mul_sub, tfim2FullLam_scaled]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
