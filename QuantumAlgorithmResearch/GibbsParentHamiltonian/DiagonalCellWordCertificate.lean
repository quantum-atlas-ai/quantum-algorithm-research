import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteCellWordGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralMultiplier
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-!
# Explicit degree-two certificates for every computationally diagonal two-qubit cell

The four energies are arbitrary real numbers, including repeated values, and
the inverse temperature is any real number. The words use the original six
local Pauli labels. All recovery data are constructed from the two Gaussian
weights on each site's two transitions, with no kernel or gap hypothesis.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.DiagonalCell

open Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell (liftAlg equiv proposals)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section

abbrev D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2
abbrev Label := Fin 2 × Fin 3

def energies (E : Fin 4 → ℝ) (i : Fin D) : ℝ := E (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.symm i)

def hamiltonian (E : Fin 4 → ℝ) : Operator D :=
  Matrix.diagonal (fun i => (energies E i : ℂ))

theorem hermitian (E : Fin 4 → ℝ) : (hamiltonian E).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint]

def weight (E : Fin 4 → ℝ) (β : ℝ) (i j : Fin 4) : ℝ :=
  dllGaussianFilter β (E i - E j)

theorem weight_pos (E : Fin 4 → ℝ) (β : ℝ) (i j : Fin 4) :
    0 < weight E β i j := by
  unfold weight dllGaussianFilter
  positivity

theorem weight_symm (E : Fin 4 → ℝ) (β : ℝ) (i j : Fin 4) :
    weight E β i j = weight E β j i := by
  unfold weight dllGaussianFilter
  congr 1
  ring

@[simp] theorem weight_self (E : Fin 4 → ℝ) (β : ℝ) (i : Fin 4) :
    weight E β i i = 1 := by simp [weight, dllGaussianFilter]

def upperWeight (E : Fin 4 → ℝ) (β : ℝ) : Fin 2 → ℝ :=
  ![weight E β 0 2, weight E β 0 1]

def lowerWeight (E : Fin 4 → ℝ) (β : ℝ) : Fin 2 → ℝ :=
  ![weight E β 1 3, weight E β 2 3]

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The literal original filtered X/Y rows; Z is unchanged. -/
def filteredTable (u v : Fin 2 → ℂ) : Label → Operator 4 := fun q =>
  ![![!![0,0,u 0,0;0,0,0,v 0;u 0,0,0,0;0,v 0,0,0],
      !![0,0,-Complex.I*u 0,0;0,0,0,-Complex.I*v 0;
        Complex.I*u 0,0,0,0;0,Complex.I*v 0,0,0],
      !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]],
    ![!![0,u 1,0,0;u 1,0,0,0;0,0,0,v 1;0,0,v 1,0],
      !![0,-Complex.I*u 1,0,0;Complex.I*u 1,0,0,0;
        0,0,0,-Complex.I*v 1;0,0,Complex.I*v 1,0],
      !![1,0,0,0;0,-1,0,0;0,0,1,0;0,0,0,-1]]] q.1 q.2

def firstCoefficient (u v : Fin 2 → ℂ) (p : Label) : ℂ :=
  if p.2 = 2 then 1 else ((u p.1)⁻¹ + (v p.1)⁻¹) / 2

def secondCoefficient (u v : Fin 2 → ℂ) (p : Label) : ℂ :=
  if p.2 = 2 then 0 else ((u p.1)⁻¹ - (v p.1)⁻¹) / 2

theorem table_recovery (u v : Fin 2 → ℂ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (p : Label) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p =
      firstCoefficient u v p • filteredTable u v p +
      secondCoefficient u v p •
        (filteredTable u v p * filteredTable u v (other p.1, 2)) := by
  obtain ⟨i,a⟩ := p
  fin_cases i <;> fin_cases a <;> ext x y <;> fin_cases x <;> fin_cases y <;>
    simp [firstCoefficient, secondCoefficient, filteredTable, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals, other,
      smul_eq_mul]
  all_goals (field_simp [hu 0, hu 1, hv 0, hv 1]; ring)

theorem filtered_table (E : Fin 4 → ℝ) (β : ℝ) (p : Label) :
    physicalFilteredProposal (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (filteredTable (fun i => (upperWeight E β i : ℂ))
        (fun i => (lowerWeight E β i : ℂ)) p) := by
  have h := chosenSpectral_physicalFilteredProposal (hamiltonian E) (hermitian E)
    (1 : Operator D) (energies E) (by simp)
    (by simp [hamiltonian, Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian, Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj])
    β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal, Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] at h
  rw [h, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table]
  ext x y
  obtain ⟨x,rfl⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.surjective x
  obtain ⟨y,rfl⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.surjective y
  simp only [bohrMultiplier, energies, Equiv.symm_apply_apply,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_apply_eq]
  change (weight E β x y : ℂ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p x y = _
  obtain ⟨i,a⟩ := p
  fin_cases i <;> fin_cases a <;> fin_cases x <;> fin_cases y <;>
    simp [filteredTable, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals, upperWeight, lowerWeight]
  all_goals rw [weight_symm E β] <;> ring

def words (p : Label) (a : Fin 2) : List Label :=
  if a = 0 then [p] else [p, (other p.1, 2)]

def coefficients (E : Fin 4 → ℝ) (β : ℝ) (p : Label) (a : Fin 2) : ℂ :=
  if a = 0 then
    firstCoefficient (fun i => (upperWeight E β i : ℂ))
      (fun i => (lowerWeight E β i : ℂ)) p
  else
    secondCoefficient (fun i => (upperWeight E β i : ℂ))
      (fun i => (lowerWeight E β i : ℂ)) p

theorem upperWeight_pos (E : Fin 4 → ℝ) (β : ℝ) (i : Fin 2) :
    0 < upperWeight E β i := by
  fin_cases i <;> exact weight_pos E β _ _

theorem lowerWeight_pos (E : Fin 4 → ℝ) (β : ℝ) (i : Fin 2) :
    0 < lowerWeight E β i := by
  fin_cases i <;> exact weight_pos E β _ _

/-- A full literal certificate, constructed for arbitrary four real energies. -/
def certificate (E : Fin 4 → ℝ) (β : ℝ) :
    FiniteCellPauliWordCertificate 2 (hamiltonian E) (hermitian E) β (Fin 2) where
  words := words
  coefficients := coefficients E β
  original_rows := by
    intro p
    simp [recoveryWordRow, Fin.sum_univ_two, coefficients, words, recoveryWordValue]
    rw [← localPauliMatrix_z 2 (other p.1)]
    simp only [filtered_table]
    rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table]
    rw [← map_mul, ← map_smul, ← map_smul, ← map_add]
    apply congrArg Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg
    exact table_recovery _ _
      (fun i => Complex.ofReal_ne_zero.mpr (ne_of_gt (upperWeight_pos E β i)))
      (fun i => Complex.ofReal_ne_zero.mpr (ne_of_gt (lowerWeight_pos E β i))) p

theorem certificate_length (E : Fin 4 → ℝ) (β : ℝ) (p : Label) (a : Fin 2) :
    ((certificate E β).words p a).length ≤ 2 := by
  change (words p a).length ≤ 2
  simp only [words]
  split_ifs <;> simp

/-- Actual physical scalar commutant, with no additional spectral premise. -/
theorem filtered_commutant (E : Fin 4 → ℝ) (β : ℝ) (Y : Operator D)
    (hc : ∀ p, physicalFilteredProposal (hamiltonian E) (hermitian E) β
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p) * Y =
      Y * physicalFilteredProposal (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)) :
    ∃ c : ℂ, Y = c • 1 :=
  (certificate E β).filtered_commutant (by decide) Y hc

theorem actual_positive_gap (E : Fin 4 → ℝ) (β : ℝ) :
    0 < physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β :=
  (certificate E β).actual_positive_gap (by decide)


/-- Two real inverse weights give exactly a convex sum/difference budget.
This estimate is for the six original Pauli rows, not all norm-one targets. -/
theorem two_coefficients_le (s t B : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsB : s ≤ B) (htB : t ≤ B) :
    ‖(((s+t)/2 : ℝ) : ℂ)‖ + ‖(((s-t)/2 : ℝ) : ℂ)‖ ≤ B := by
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (s+t)/2)]
  by_cases hst : s ≤ t
  · rw [abs_of_nonpos (by linarith : (s-t)/2 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ (s-t)/2)]
    linarith

theorem coefficient_bound (E : Fin 4 → ℝ) (β B : ℝ) (hB : 1 ≤ B)
    (hu : ∀ i, (upperWeight E β i)⁻¹ ≤ B)
    (hv : ∀ i, (lowerWeight E β i)⁻¹ ≤ B) (p : Label) :
    ∑ a, ‖(certificate E β).coefficients p a‖ ≤ B := by
  change ∑ a : Fin 2, ‖coefficients E β p a‖ ≤ B
  simp only [Fin.sum_univ_two]
  simp [coefficients]
  by_cases hz : p.2 = 2
  · simpa [firstCoefficient, secondCoefficient, hz] using hB
  · simp only [firstCoefficient, secondCoefficient, hz, ↓reduceIte]
    have h := two_coefficients_le
      (upperWeight E β p.1)⁻¹ (lowerWeight E β p.1)⁻¹ B
      (inv_nonneg.mpr (upperWeight_pos E β p.1).le)
      (inv_nonneg.mpr (lowerWeight_pos E β p.1).le) (hu p.1) (hv p.1)
    simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_inv, Complex.ofReal_ofNat] using h

/-- Every actual spectral value is one of the four supplied diagonal energies.
This removes any dependence on a chosen ordering of the Hermitian spectral theorem. -/
theorem eigenvalue_mem (E : Fin 4 → ℝ) (i : Fin D) :
    ∃ j : Fin 4, (hermitian E).eigenvalues i = E j := by
  have hm : ((hermitian E).eigenvalues i : ℂ) ∈ spectrum ℂ (hamiltonian E) := by
    rw [(hermitian E).spectrum_eq_image_range]
    exact ⟨_, Set.mem_range_self i, rfl⟩
  simp only [hamiltonian, spectrum_diagonal] at hm
  obtain ⟨j, hj⟩ := hm
  refine ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.symm j, ?_⟩
  exact Complex.ofReal_injective hj.symm

theorem inv_weight_le_width (E : Fin 4 → ℝ) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ E i) (hhi : ∀ i, E i ≤ hi) (i j : Fin 4) :
    (weight E β i j)⁻¹ ≤ Real.exp ((|β| *(hi-lo))^2 / 8) := by
  have hw : 0 ≤ hi-lo := by linarith [hlo i, hhi i]
  have hd : |E i-E j| ≤ hi-lo := abs_le.mpr ⟨by linarith [hlo i,hhi j], by linarith [hhi i,hlo j]⟩
  have hs : (E i-E j)^2 ≤ (hi-lo)^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg (E i-E j)) hd
    nlinarith only [hh, sq_abs (E i-E j)]
  have hb := mul_le_mul_of_nonneg_left hs (sq_nonneg β)
  unfold weight dllGaussianFilter
  rw [← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [mul_pow, sq_abs]
  linarith only [hb]

theorem certificate_coefficient_width (E : Fin 4 → ℝ) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ E i) (hhi : ∀ i, E i ≤ hi) (p : Label) :
    ∑ a, ‖(certificate E β).coefficients p a‖ ≤ Real.exp ((|β| *(hi-lo))^2/8) := by
  apply coefficient_bound E β _
  · exact Real.one_le_exp (by positivity)
  · intro i
    fin_cases i <;> exact inv_weight_le_width E β lo hi hlo hhi _ _
  · intro i
    fin_cases i <;> exact inv_weight_le_width E β lo hi hlo hhi _ _

/-- An explicit lower floor for the true minimum positive eigenvalue of the
original normalized two-qubit DLL parent. Only the four input energies are
bounded; repeated energies and beta = 0 are allowed. -/
theorem actual_gap_lower (E : Fin 4 → ℝ) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ E i) (hhi : ∀ i, E i ≤ hi) :
    Real.exp (-2*(|β| *(hi-lo)) - (|β| *(hi-lo))^2/4) / 36 ≤
      physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β := by
  have hel (i : Fin D) : lo ≤ (hermitian E).eigenvalues i := by
    obtain ⟨j, hj⟩ := eigenvalue_mem E i
    rw [hj]
    exact hlo j
  have heu (i : Fin D) : (hermitian E).eigenvalues i ≤ hi := by
    obtain ⟨j, hj⟩ := eigenvalue_mem E i
    rw [hj]
    exact hhi j
  have h := (certificate E β).two_qubit_degree_two_gap
    (Real.exp_pos ((|β| *(hi-lo))^2/8))
    (certificate_coefficient_width E β lo hi hlo hhi)
    (certificate_length E β) lo hi hel heu
  have he : Real.exp ((|β| *(hi-lo))^2/8)^2 =
      Real.exp ((|β| *(hi-lo))^2/4) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  apply le_trans (le_of_eq ?_) h
  rw [Real.exp_sub]
  field_simp


def energyLower (E : Fin 4 → ℝ) : ℝ := min (min (E 0) (E 1)) (min (E 2) (E 3))

def energyUpper (E : Fin 4 → ℝ) : ℝ := max (max (E 0) (E 1)) (max (E 2) (E 3))

def energyWidth (E : Fin 4 → ℝ) : ℝ := energyUpper E - energyLower E

theorem energyLower_le (E : Fin 4 → ℝ) (i : Fin 4) : energyLower E ≤ E i := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem le_energyUpper (E : Fin 4 → ℝ) (i : Fin 4) : E i ≤ energyUpper E := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem energyWidth_nonneg (E : Fin 4 → ℝ) : 0 ≤ energyWidth E :=
  sub_nonneg.mpr ((energyLower_le E 0).trans (le_energyUpper E 0))

/-- A fully instantiated bound: the only inputs are four real energies and a
real inverse temperature. The width is computed from those same four energies. -/
theorem actual_gap_floor (E : Fin 4 → ℝ) (β : ℝ) :
    Real.exp (-2*(|β| * energyWidth E) - (|β| * energyWidth E)^2/4) / 36 ≤
      physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β :=
  actual_gap_lower E β (energyLower E) (energyUpper E) (energyLower_le E) (le_energyUpper E)

theorem zero_iff (E : Fin 4 → ℝ) (β : ℝ) (X : Operator D) :
    physicalDllPlainEnergy (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (hamiltonian E) (hermitian E) β) :=
  (certificate E β).zero_iff (by decide) X

theorem actual_form_gap (E : Fin 4 → ℝ) (β : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalDllPlainEnergy (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (CFC.sqrt (hermGibbs (hamiltonian E) (hermitian E) β))
      (physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β) :=
  (certificate E β).actual_form_gap (by decide)


/-- Read the four computational diagonal entries of the original register. -/
def inputEnergies (H : Operator D) (i : Fin 4) : ℝ :=
  (H (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv i) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv i)).re

theorem hamiltonian_inputEnergies (H : Operator D) (hH : H.IsHermitian) (hd : H.IsDiag) :
    hamiltonian (inputEnergies H) = H := by
  calc
    _ = Matrix.diagonal (Matrix.diag H) := by
      unfold hamiltonian
      congr 1
      funext i
      simpa [energies, inputEnergies] using hH.coe_re_apply_self i
    _ = H := hd.diagonal_diag

/-- The same explicit construction for a supplied original Hamiltonian:
Hermiticity and computational diagonality are its only structural inputs. -/
def certificateOfDiagonal (H : Operator D) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ) :
    FiniteCellPauliWordCertificate 2 H hH β (Fin 2) := by
  have hbase : ∀ hf : (hamiltonian (inputEnergies H)).IsHermitian,
      FiniteCellPauliWordCertificate 2 (hamiltonian (inputEnergies H)) hf β (Fin 2) :=
    fun _ => certificate (inputEnergies H) β
  have h := congrArg
    (fun K : Operator D => ∀ hK : K.IsHermitian,
      FiniteCellPauliWordCertificate 2 K hK β (Fin 2))
    (hamiltonian_inputEnergies H hH hd)
  exact (Eq.mp h hbase) hH

/-- A directly usable endpoint on the original H, with its width read from its
own diagonal entries, and no separate spectral or recovery assumptions. -/
theorem diagonal_actual_gap_floor (H : Operator D) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β := by
  simpa only [hamiltonian_inputEnergies H hH hd] using actual_gap_floor (inputEnergies H) β

theorem diagonal_zero_iff (H : Operator D) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ)
    (X : Operator D) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  (certificateOfDiagonal H hH hd β).zero_iff (by decide) X

#print axioms certificateOfDiagonal
#print axioms diagonal_actual_gap_floor

#print axioms certificate_coefficient_width
#print axioms actual_gap_lower
#print axioms actual_gap_floor
#print axioms zero_iff

#print axioms certificate
#print axioms filtered_commutant
#print axioms actual_positive_gap

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.DiagonalCell
