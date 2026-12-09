module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliGradient
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Real-time transport of the complete physical Gibbs source

The evolution uses the same automatically selected spectrum and eigenbasis as
`hermGibbs` and the physical Bohr components. All statements are on the complete
matrix space. The last theorem has the exact `1/(6*n)` proposal/time factor.
This module proves pointwise time identities; the sech Fourier integral is a
separate analytic statement and is not assumed here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Real-time conjugation in the original coordinates, using the actual H spectrum. -/
noncomputable def physicalRealTimeEvolution (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) (Y : Operator D) : Operator D :=
  Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
    (bohrEvolution hH.eigenvalues t (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y))

theorem hermEnergyCoordinates_physicalRealTimeEvolution
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (Y : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (physicalRealTimeEvolution H hH t Y) =
      bohrEvolution hH.eigenvalues t (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y) := by
  exact Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse H hH _

theorem thermalSandwich_unitary_conj (U ρ Y : Operator D)
    (hU : Uᴴ * U = 1) (hρ : 0 ≤ ρ) :
    thermalSandwich (U * ρ * Uᴴ) (U * Y * Uᴴ) =
      U * thermalSandwich ρ Y * Uᴴ := by
  unfold thermalSandwich
  rw [fourthRoot_conj U ρ hU hρ, conj_mul_conj, hU, Matrix.mul_one,
    conj_mul_conj, hU, Matrix.mul_one]

theorem thermalSandwich_hermPhysicalCoordinates
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (Y : Operator D) :
    thermalSandwich (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH Y) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (thermalSandwich (gibbsDiag hH.eigenvalues β) Y) :=
  thermalSandwich_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β) Y
    (hermUnitary_star_mul H hH) (gibbsDiag_nonneg hH.eigenvalues β)

theorem hermEnergyCoordinates_thermalSandwich
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (Y : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (thermalSandwich (hermGibbs H hH β) Y) =
      thermalSandwich (gibbsDiag hH.eigenvalues β) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y) := by
  have h := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH)
    (thermalSandwich_hermPhysicalCoordinates H hH β (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y))
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse] using h

theorem thermalSandwich_gibbsDiag_bohrEvolution
    (lam : Fin D → ℝ) (β t : ℝ) (Y : Operator D) :
    thermalSandwich (gibbsDiag lam β) (bohrEvolution lam t Y) =
      bohrEvolution lam t (thermalSandwich (gibbsDiag lam β) Y) := by
  have hR : fourthRoot (gibbsDiag lam β) =
      Matrix.diagonal (fun i =>
        ((Real.sqrt (Real.sqrt (Real.exp (-(β * lam i)) /
          ∑ j : Fin D, Real.exp (-(β * lam j))))) : ℂ)) := by
    unfold gibbsDiag
    exact fourthRoot_diagonal _ (fun i => gibbsDiag_entry_nonneg lam β i)
  ext i j
  simp only [thermalSandwich, hR, Matrix.mul_diagonal, Matrix.diagonal_mul,
    bohrEvolution]
  ring

/-- The actual physical real-time flow preserves the same quarter-Gibbs sandwich. -/
theorem thermalSandwich_physicalRealTimeEvolution
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (Y : Operator D) :
    thermalSandwich (hermGibbs H hH β) (physicalRealTimeEvolution H hH t Y) =
      physicalRealTimeEvolution H hH t (thermalSandwich (hermGibbs H hH β) Y) := by
  unfold physicalRealTimeEvolution
  rw [thermalSandwich_hermPhysicalCoordinates,
    hermEnergyCoordinates_thermalSandwich, thermalSandwich_gibbsDiag_bohrEvolution]

theorem hsInner_physicalRealTimeEvolution
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (Y Z : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (physicalRealTimeEvolution H hH t Y)
        (physicalRealTimeEvolution H hH t Z) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Z := by
  unfold physicalRealTimeEvolution Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [hsInner_unitary_conj _ _ _ (hermUnitary_star_mul H hH), hsInner_bohrEvolution]
  have hU := hermUnitary_star_mul H hH
  have hUU : hermUnitary H hH * (hermUnitary H hH)ᴴ = 1 :=
    mul_eq_one_comm.mp hU
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.conjTranspose_conjTranspose] using
    hsInner_unitary_conj (hermUnitary H hH)ᴴ Y Z
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hUU)

/-- Weighted isometry uses the total Gibbs state, not another reference state. -/
theorem kmsInner_physicalRealTimeEvolution
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (Y Z : Operator D) :
    kmsInner (hermGibbs H hH β) (physicalRealTimeEvolution H hH t Y)
        (physicalRealTimeEvolution H hH t Z) = kmsInner (hermGibbs H hH β) Y Z := by
  rw [← hsInner_thermalSandwich, ← hsInner_thermalSandwich,
    thermalSandwich_physicalRealTimeEvolution, thermalSandwich_physicalRealTimeEvolution,
    hsInner_physicalRealTimeEvolution]

section PhasedPhysicalSource

variable [NeZero D]

omit [NeZero D] in
theorem bohrPhased_hermPhysicalBohrFamily
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
        (hermPhysicalBohrFamily H hH A) =
      fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
        (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
          (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) a) := by
  funext a
  simp only [bohrPhasedFamily, hermPhysicalBohrFamily, hermPhysicalCoordinates_smul]

/-- The phased source in original coordinates is the same unphased source at -t. -/
theorem wplainForm_phased_hermPhysicalBohrFamily
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (W : (Fin D × Fin D) → (Fin D × Fin D) → ℝ) (A X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (hermGibbs H hH β)
        (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
          (hermPhysicalBohrFamily H hH A)) X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (hermGibbs H hH β) (hermPhysicalBohrFamily H hH A)
        (physicalRealTimeEvolution H hH (-t) X) := by
  rw [bohrPhased_hermPhysicalBohrFamily,
    wplainForm_hermPhysicalBohrFamily, hermEnergyCoordinates_physicalRealTimeEvolution]
  conv_lhs => rw [← Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse H hH X]
  rw [show hermGibbs H hH β =
    hermUnitary H hH * gibbsDiag hH.eigenvalues β * (hermUnitary H hH)ᴴ from rfl]
  have hc := wplainForm_unitary_conj (hermUnitary H hH)
    (gibbsDiag hH.eigenvalues β) W
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
      (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)))
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) (hermUnitary_star_mul H hH)
    (gibbsDiag_nonneg hH.eigenvalues β)
    (fourthRoot_gibbsDiag_isUnit hH.eigenvalues β (0 : Fin D))
  dsimp only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates]
  rw [hc]
  exact wplainForm_bohrPhased_matrixUnits hH.eigenvalues β t W
    Prod.fst Prod.snd (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A a.1 a.2)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)

theorem dllGaussianPlainForm_phased_hermPhysicalBohrFamily
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A X : Operator D) :
    dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
          (hermPhysicalBohrFamily H hH A)) X =
      dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH A) (physicalRealTimeEvolution H hH (-t) X) :=
  wplainForm_phased_hermPhysicalBohrFamily H hH β t _ A X

end PhasedPhysicalSource

section CompletePauliTimeGradient

/-- The complete time-phased physical DLL plain source, with the original mass 1/2. -/
noncomputable def physicalDllTimePlainEnergy {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) : ℝ :=
  ∑ p, (dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
      (hermPhysicalBohrFamily H hH (A p))) X).re

theorem physicalDllTimePlainEnergy_eq_evolved [NeZero D]
    {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t A X =
      physicalDllPlainEnergy H hH β A (physicalRealTimeEvolution H hH (-t) X) := by
  unfold physicalDllTimePlainEnergy physicalDllPlainEnergy
  simp_rw [dllGaussianPlainForm_phased_hermPhysicalBohrFamily]

/-- The complete original local-Pauli time gradient, with the exact 1/(6n) factor. -/
theorem physicalDllTimePlainEnergy_eq_filteredGradient {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β t : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (thermalSandwich (hermGibbs H hH β) Y) =
      (1 / (6 * (n : ℝ))) * physicalPauliFilteredGradient n H hH β
        (physicalRealTimeEvolution H hH (-t) Y) := by
  rw [physicalDllTimePlainEnergy_eq_evolved,
    ← thermalSandwich_physicalRealTimeEvolution,
    physicalDllPlainEnergy_eq_filteredGradient hn]

/-- The pointwise time-gradient identity for every original physical matrix X. -/
theorem physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β t : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      (1 / (6 * (n : ℝ))) * physicalPauliFilteredGradient n H hH β
        (physicalRealTimeEvolution H hH (-t)
          (thermalUnSandwich (hermGibbs H hH β) X)) := by
  have h := physicalDllTimePlainEnergy_eq_filteredGradient hn H hH β t
    (thermalUnSandwich (hermGibbs H hH β) X)
  simpa only [thermalSandwich_thermalUnSandwich (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)] using h

end CompletePauliTimeGradient

end QuantumAlgorithmResearch.GibbsParentHamiltonian
