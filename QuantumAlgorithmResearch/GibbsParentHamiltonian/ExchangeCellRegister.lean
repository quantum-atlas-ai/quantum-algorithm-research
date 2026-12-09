import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellFrame
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-! The literal six Pauli rows in exchange coordinates are embedded in a
product register. For every interacting real table on the entire register we
retain the complete source and prove 3/2 via sparse mixed rows. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCell
noncomputable section
abbrev Register (m : ℕ) := Fin m→Fin 4
abbrev regDim (m : ℕ) := Fintype.card (Register m)
instance regDim_neZero (m : ℕ) : NeZero (regDim m) := ⟨ne_of_gt Fintype.card_pos⟩

def siteEntry {m : ℕ} (j : Fin m) (A : Operator 4) : Matrix (Register m) (Register m) ℂ :=
  fun x y => if ∀ k, k ≠ j → x k=y k then A (x j) (y j) else 0

def siteMatrix {m : ℕ} (j : Fin m) (A : Operator 4) : Operator (regDim m) :=
  Matrix.reindex (Fintype.equivFin (Register m)) (Fintype.equivFin (Register m)) (siteEntry j A)

theorem siteMatrix_sparse {m : ℕ} (j : Fin m) (A : Operator 4) (ha : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse A) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (siteMatrix j A) := by
  classical
  apply Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_reindex_of_rows_cols
  · intro x
    obtain ⟨a,ha⟩ := ha.1 (x j)
    refine ⟨Function.update x j a,fun y hy => ?_⟩
    unfold siteEntry
    split_ifs with hg
    · apply ha
      intro he
      apply hy
      funext k
      by_cases h : k=j
      · subst k; simpa using he
      · simpa [Function.update_of_ne h] using (hg k h).symm
    · rfl
  · intro y
    obtain ⟨a,ha⟩ := ha.2 (y j)
    refine ⟨Function.update y j a,fun x hx => ?_⟩
    unfold siteEntry
    split_ifs with hg
    · apply ha
      intro he
      apply hx
      funext k
      by_cases h : k=j
      · subst k; simpa using he
      · simpa [Function.update_of_ne h] using hg k h
    · rfl

theorem siteMatrix_mix {m : ℕ} (j : Fin m) (p : Fin 6) (A : Fin 2×Fin 3→Operator 4) :
    complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix (fun q => siteMatrix j (A q)) p =
    siteMatrix j (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix A p) := by
  classical
  ext x y
  simp only [complexClosureMix,siteMatrix,siteEntry,Matrix.reindex_apply,Matrix.submatrix_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp

def globalMix (m : ℕ) (p : Fin m×Fin 6) (q : Fin m×(Fin 2×Fin 3)) : ℂ :=
  if p.1=q.1 then Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix p.2 q.2 else 0

theorem globalMix_isometry (m : ℕ) : ComplexClosureFrame (globalMix m) := by
  classical
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j
  · subst j
    simpa [globalMix,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite] using mix_isometry a b
  · simp [globalMix,Fintype.sum_prod_type,apply_ite,ite_mul,h,Ne.symm h]

def spectralProposals (m : ℕ) (q : Fin m×(Fin 2×Fin 3)) : Operator (regDim m) :=
  siteMatrix q.1 (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q.2))

theorem actual_global_mode {m : ℕ} (p : Fin m×Fin 6) :
    complexClosureMix (globalMix m) (spectralProposals m) p = siteMatrix p.1 (directMode p.2) := by
  classical
  obtain ⟨j,p⟩ := p
  have he : complexClosureMix (globalMix m) (spectralProposals m) (j,p) =
    complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix (fun q => siteMatrix j (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q))) p := by
    simp [complexClosureMix,globalMix,spectralProposals,Fintype.sum_prod_type,ite_smul]
  rw [he,siteMatrix_mix]
  congr 1
  simp only [directMode,complexClosureMix,Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,
    Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- Arbitrary total interactions in the chosen product energy basis;
the physical single-site proposals are here expressed in cell coordinates. -/
theorem register_source_three_halves (m : ℕ) (lam : Fin (regDim m)→ℝ)
    (H : Operator (regDim m)) (hH : H.IsHermitian) (he : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian 1 lam)
    (β : ℝ) (X : Operator (regDim m)) :
    physicalCkgDampedEnergy H hH β (spectralProposals m) X ≤
      (3/2:ℝ)*physicalCkgPlainEnergy H hH β (spectralProposals m) X := by
  apply physicalCkg_three_halves_of_chosenMonomialFrame H hH 1 lam (by simp) he β _ _ (globalMix_isometry m)
  intro p
  rw [actual_global_mode]
  simpa [Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj] using siteMatrix_sparse p.1 _ (directMode_sparse p.2)

#print axioms register_source_three_halves
end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCell
