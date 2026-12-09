import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralFrame
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


set_option backward.isDefEq.respectTransparency false

/-! One exchange cell, exact finite physical Pauli coordinates and six
complex unitary label modes. The middle columns have phase (1+i)/√2;
this gives the same exchange projectors using only Gaussian rationals. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.CodingDecoding.CssTesters
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCell
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section

local macro "ecnorm" : tactic => `(tactic| norm_num [Complex.ext_iff,Complex.add_re,Complex.add_im,
  Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
  Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.conj_re,Complex.conj_im])

theorem mix_isometry : ComplexClosureFrame Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.phase,Fin.sum_univ_succ] <;> ecnorm

def directMode (p : Fin 6) := Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p)

/-- Verify the six support masks in the literal physical X,Y,Z tables, without
using the Hamiltonian eigenvalues, numerical tolerance, or spectral-gap input. -/
theorem directMode_sparse (p : Fin 6) : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (directMode p) := by
  have support : ∀ i j, j ≠ Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.rowWitness p i ∨ i ≠ Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.colWitness p j → directMode p i j = 0 := by
    intro i j h
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.rowWitness,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.colWitness] at h
    all_goals simp [directMode,Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.phase,complexClosureMix,
      Matrix.mul_apply,Matrix.conjTranspose_apply,smul_eq_mul,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix,Fintype.sum_prod_type,Fin.sum_univ_succ] <;> ecnorm
  exact ⟨fun i => ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.rowWitness p i, fun j h => support i j (.inl h)⟩,
    fun j => ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.colWitness p j,fun i h => support i j (.inr h)⟩⟩

/-- Every diagonal energy table on one exchange cell, including arbitrary
degenerate levels; the proposal table uses raw Pauli matrices. -/
theorem form_three_halves (lam : Fin 4→ℝ) (hH : (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis lam).IsHermitian)
    (β : ℝ) (X : Operator 4) :
    physicalCkgDampedEnergy _ hH β Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals X ≤ (3/2:ℝ)*physicalCkgPlainEnergy _ hH β Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals X :=
  physicalCkg_three_halves_of_chosenMonomialFrame _ hH Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis lam Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis_unitary rfl β Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix
    mix_isometry directMode_sparse X

private theorem eqIf (a b : Fin 4) (z w : ℂ) :
    (if Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv a=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv b then z else w) = if a=b then z else w := by
  by_cases h : a=b
  · subst b; simp
  · rw [if_neg (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.injective.ne h),if_neg h]

theorem originalMode (p : Fin 6) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) p) =
      Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (directMode p) := by
  have hx : complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) p =
      Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p) := by
    simp only [complexClosureMix,Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table,map_sum,map_smul,Finset.smul_sum,
      smul_smul,mul_comm (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2)]
  rw [hx]
  simp only [directMode,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis,Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,Matrix.mul_smul,
    Matrix.smul_mul,conjTranspose_conjTranspose,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star,map_mul]

/-- Complete *actual* two-qubit smallest-positive-gap comparison. No
form, gap, nondegeneracy, Hermiticity, sparsity, or kernel hypothesis. -/
theorem actual_gap_three_halves (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)→ℝ)
    {β : ℝ} (hβ : 0<β) :
    physicalLocalPauliCkgDampedPositiveGap 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β ≤
      (3/2:ℝ)*physicalLocalPauliCkgPlainPositiveGap 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β := by
  apply physicalLocalPauliCkg_gap_three_halves_of_chosenMonomialFrame (by decide) _ _ Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis lam
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis_unitary rfl hβ Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix mix_isometry
  intro p
  rw [originalMode]
  apply Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_smul
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_reindex_of_rows_cols Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv _ (directMode_sparse p).1 (directMode_sparse p).2

#print axioms actual_gap_three_halves

#print axioms directMode_sparse
end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCell
