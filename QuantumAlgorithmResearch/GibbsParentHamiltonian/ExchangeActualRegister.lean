import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellRegister
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeTensorConjugation
import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCell
noncomputable section
abbrev States (m : ℕ) := Fin m→Fin 4

def packed (m : ℕ) : States m ≃ (Fin (m*2)→ZMod 2) :=
  (Equiv.piCongrRight (fun _ : Fin m => Equiv.ofBijective Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits_bijective)).trans
    ((Equiv.curry (Fin m) (Fin 2) (ZMod 2)).symm.trans
       (finProdFinEquiv.arrowCongr (Equiv.refl (ZMod 2))))
def position (m : ℕ) : States m ≃ Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2)) :=
  (packed m).trans (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin (m*2)))

theorem packed_bit {m : ℕ} (x : States m) (j : Fin m) (i : Fin 2) :
    packed m x (finProdFinEquiv (j,i))=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits (x j) i := by
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits (x (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2=_
  simp

theorem physical_bit_at {m : ℕ} (x : States m) (j : Fin m) (i : Fin 2) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit (m*2) (finProdFinEquiv (j,i)) (position m x) = Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits (x j) i := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit position Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,packed_bit]

theorem bits_cflip (i : Fin 2) (a : Fin 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.cflip i a)=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bits a+Pi.single i 1 := by fin_cases i <;> fin_cases a <;> decide +kernel

theorem physical_flip_at {m : ℕ} (x : States m) (j : Fin m) (i : Fin 2) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip (m*2) (finProdFinEquiv (j,i)) (position m x) =
    position m (Function.update x j (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.cflip i (x j))) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
  apply (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin (m*2))).symm.injective
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip position Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  funext l
  obtain ⟨⟨k,a⟩,rfl⟩ := finProdFinEquiv.surjective l
  simp only [Pi.add_apply,packed_bit]
  by_cases hk : k=j
  · subst k
    simp only [Function.update_self,bits_cflip,Pi.add_apply]
    by_cases ha:a=i
    · subst a; simp
    · have hn : finProdFinEquiv (j,a) ≠ finProdFinEquiv (j,i) := by
        intro he;exact ha (congrArg Prod.snd (finProdFinEquiv.injective he))
      simp [Pi.single_eq_of_ne hn,Pi.single_eq_of_ne ha]
  · have hn : finProdFinEquiv (k,a) ≠ finProdFinEquiv (j,i) := by
      intro he;exact hk (congrArg Prod.fst (finProdFinEquiv.injective he))
    simp [Function.update_of_ne hk,Pi.single_eq_of_ne hn]

def rAlg (m : ℕ) := Matrix.reindexAlgEquiv ℂ ℂ (position m)
theorem rAlg_at {m : ℕ} (A : Matrix (States m) (States m) ℂ) (x y : States m) :
    rAlg m A (position m x) (position m y)=A x y := by
  simp [rAlg,Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply]

private theorem indexIf {m : ℕ} (x y : States m) (z w : ℂ) :
    (if position m x=position m y then z else w)=if x=y then z else w := by
  by_cases h:x=y
  · subst y;simp
  · rw [if_neg ((position m).injective.ne h),if_neg h]

private theorem cellIndexIf (a b : Fin 4) (z w : ℂ) :
    (if Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv a=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv b then z else w) = if a=b then z else w := by
  by_cases h:a=b
  · subst b; simp
  · rw [if_neg (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.injective.ne h),if_neg h]

theorem register_pauli_rows {m : ℕ} (j : Fin m) (i : Fin 2) (a : Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily (m*2) (finProdFinEquiv (j,i),a) =
      rAlg m (ExchangeTensor.site j (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (i,a))) := by
  ext x y
  obtain ⟨x,rfl⟩ := (position m).surjective x
  obtain ⟨y,rfl⟩ := (position m).surjective y
  rw [rAlg_at]
  have hlocal := congrFun (congrFun (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table (i,a)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv (x j))) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv (y j))
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_apply_eq] at hlocal
  unfold ExchangeTensor.site
  rw [←hlocal]
  have hpred (b : Fin 4) : x = Function.update y j b ↔
      (∀ k, k≠j → x k=y k) ∧ x j=b := by
    constructor
    · rintro rfl; exact ⟨fun k hk => Function.update_of_ne hk _ _,Function.update_self ..⟩
    · rintro ⟨ho,hj⟩;funext k
      by_cases h:k=j
      · subst k;simpa using hj
      · simpa [Function.update_of_ne h] using ho k h
  have hxy : x=y ↔ (∀ k, k≠j → x k=y k) ∧ x j=y j := by
    simpa using hpred (y j)
  have compare (c : States m) (b : Fin 4) (z : ℂ)
      (hh : x=c ↔ (∀ k,k≠j → x k=y k) ∧ x j=b) :
      (if position m x=position m c then z else 0) =
        if ∀ k,k≠j → x k=y k then (if Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv (x j)=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv b then z else 0) else 0 := by
    apply (indexIf x c z 0).trans
    by_cases ho:∀ k,k≠j → x k=y k
    · rw [if_pos ho,cellIndexIf]
      by_cases hb:x j=b
      · rw [if_pos hb,if_pos (hh.2 ⟨ho,hb⟩)]
      · rw [if_neg hb,if_neg (fun he => hb (hh.1 he).2)]
    · rw [if_neg ho,if_neg (fun he => ho (hh.1 he).1)]
  fin_cases a
  · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX _ _ _ _=if _ then Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX _ _ _ _ else 0
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_apply,Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_apply,physical_flip_at,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalFlip_table]
    exact compare _ _ 1 (hpred _)
  · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY _ _ _ _=if _ then Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY _ _ _ _ else 0
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_apply,Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_apply,physical_flip_at,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalFlip_table,physical_bit_at,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bit_eq]
    exact compare _ _ _ (hpred _)
  · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ _ _ _ _=if _ then Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ _ _ _ _ else 0
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply,Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply,physical_bit_at,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.bit_eq]
    exact compare _ _ _ hxy

def labelEquiv (m : ℕ) : (Fin m×(Fin 2×Fin 3)) ≃ (Fin (m*2)×Fin 3) :=
  (Equiv.prodAssoc (Fin m) (Fin 2) (Fin 3)).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

def originalMix (m : ℕ) (p : Fin m×Fin 6) (q : Fin (m*2)×Fin 3) : ℂ :=
  globalMix m p ((labelEquiv m).symm q)

theorem originalMix_isometry (m : ℕ) : ComplexClosureFrame (originalMix m) := by
  intro a b
  have h := globalMix_isometry m ((labelEquiv m).symm a) ((labelEquiv m).symm b)
  by_cases he:a=b
  · subst b;simpa [originalMix] using h
  · have hn := (labelEquiv m).symm.injective.ne he
    simpa [originalMix,he,hn] using h

def registerBasis (m : ℕ) : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2)) :=
  rAlg m (ExchangeTensor.tensor (fun _ => Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis))

theorem rAlg_star {m : ℕ} (A : Matrix (States m) (States m) ℂ) : (rAlg m A)ᴴ=rAlg m Aᴴ := by
  simp only [rAlg,Matrix.reindexAlgEquiv_apply,Matrix.conjTranspose_reindex]

theorem registerBasis_unitary (m : ℕ) : (registerBasis m)ᴴ*registerBasis m=1 := by
  unfold registerBasis
  rw [rAlg_star,← map_mul,ExchangeTensor.tensor_unitary Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis_unitary,map_one]

theorem raw_register_mix (m : ℕ) (p : Fin m×Fin 6) :
    complexClosureMix (originalMix m) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli (m*2)) p =
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale (m*2) • rAlg m (ExchangeTensor.site p.1 (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p.2)) := by
  classical
  obtain ⟨j,p⟩ := p
  have hre : ∀ q : Fin m×(Fin 2×Fin 3), Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily (m*2) (labelEquiv m q) =
      rAlg m (ExchangeTensor.site q.1 (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q.2)) :=
    fun q => register_pauli_rows q.1 q.2.1 q.2.2
  have hlin :
      (∑ q, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix p q • ExchangeTensor.site j (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q)) =
        ExchangeTensor.site j (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p) := by
    ext x y
    simp only [complexClosureMix,ExchangeTensor.site,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  unfold complexClosureMix
  rw [← (labelEquiv m).sum_comp
    (fun q => originalMix m (j,p) q • Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli (m*2) q)]
  simp only [originalMix,Equiv.symm_apply_apply,Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli,hre]
  simp only [globalMix,Fintype.sum_prod_type,ite_smul,zero_smul]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hlin2 : (∑ a:Fin 2, ∑ b:Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix p (a,b) • ExchangeTensor.site j (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (a,b))) =
      ExchangeTensor.site j (∑ a:Fin 2, ∑ b:Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix p (a,b) • Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (a,b)) := by
    simpa only [complexClosureMix,Fintype.sum_prod_type] using hlin
  rw [←hlin2]
  simp only [map_sum,Finset.smul_sum,map_smul,smul_smul,mul_comm (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale (m*2))]

theorem register_energy_mode {m : ℕ} (p : Fin m×Fin 6) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal (registerBasis m)
        (complexClosureMix (originalMix m) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli (m*2)) p) =
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale (m*2) • rAlg m (ExchangeTensor.site p.1 (directMode p.2)) := by
  rw [raw_register_mix]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj
  simp only [Matrix.mul_smul,Matrix.smul_mul,conjTranspose_conjTranspose]
  congr 1
  unfold registerBasis
  rw [rAlg_star,←map_mul,←map_mul,ExchangeTensor.tensor_unitary_site Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.basis_unitary]
  simp only [directMode,Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,conjTranspose_conjTranspose]

theorem register_mode_sparse {m : ℕ} (p : Fin m×Fin 6) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal (registerBasis m)
        (complexClosureMix (originalMix m) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli (m*2)) p)) := by
  rw [register_energy_mode]
  apply Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_smul
  have hs := siteMatrix_sparse p.1 _ (directMode_sparse p.2)
  -- Pull the already-proved coordinate row/column witnesses back through the
  -- first enumeration, then transport them to the original register enumeration.
  let e := Fintype.equivFin (Register m)
  apply Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_reindex_of_rows_cols
  · intro x
    obtain ⟨a,ha⟩ := hs.1 (e x)
    refine ⟨e.symm a,fun y hy => ?_⟩
    have ne : e y ≠ a := fun he => hy (e.apply_eq_iff_eq_symm_apply.mp he)
    have h := ha (e y) ne
    simpa [siteMatrix,siteEntry,ExchangeTensor.site,e,Matrix.reindex_apply] using! h
  · intro y
    obtain ⟨a,ha⟩ := hs.2 (e y)
    refine ⟨e.symm a,fun x hx => ?_⟩
    have ne : e x ≠ a := fun he => hx (e.apply_eq_iff_eq_symm_apply.mp he)
    have h := ha (e x) ne
    simpa [siteMatrix,siteEntry,ExchangeTensor.site,e,Matrix.reindex_apply] using! h

def arbitraryTableHamiltonian (m : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2))→ℝ) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian (registerBasis m) lam

theorem arbitraryTableHamiltonian_hermitian (m : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2))→ℝ) :
    (arbitraryTableHamiltonian m lam).IsHermitian := by
  have hd : (Matrix.diagonal (fun i => (lam i:ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint]
  change (registerBasis m * Matrix.diagonal (fun i => (lam i:ℂ)) * (registerBasis m)ᴴ)ᴴ=_
  simp only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose,hd.eq,Matrix.mul_assoc]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Complete physical quadratic form, on every complex input, for any
real energy table on the exchange-cell register and any real temperature parameter. -/
theorem arbitraryTable_actual_energy (m : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2))→ℝ)
    (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2))) :
    physicalCkgDampedEnergy (arbitraryTableHamiltonian m lam) (arbitraryTableHamiltonian_hermitian m lam)
      β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli (m*2)) X ≤
      (3/2:ℝ)*physicalCkgPlainEnergy (arbitraryTableHamiltonian m lam) (arbitraryTableHamiltonian_hermitian m lam)
        β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli (m*2)) X :=
  physicalCkg_three_halves_of_chosenMonomialFrame _ _ (registerBasis m) lam (registerBasis_unitary m) rfl
    β _ (originalMix m) (originalMix_isometry m) register_mode_sparse X

/-- All sizes and every strictly positive temperature. No support oracle,
spectral basis choice, row sparsity, or assumed positive gap remains. -/
theorem arbitraryTable_actual_gap (m : ℕ) (hm : 0<m)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim (m*2))→ℝ) {β : ℝ} (hβ : 0<β) :
    physicalLocalPauliCkgDampedPositiveGap (m*2) (arbitraryTableHamiltonian m lam)
      (arbitraryTableHamiltonian_hermitian m lam) β ≤
    (3/2:ℝ)*physicalLocalPauliCkgPlainPositiveGap (m*2) (arbitraryTableHamiltonian m lam)
      (arbitraryTableHamiltonian_hermitian m lam) β :=
  physicalLocalPauliCkg_gap_three_halves_of_chosenMonomialFrame (by omega) _ _
    (registerBasis m) lam (registerBasis_unitary m) rfl hβ (originalMix m) (originalMix_isometry m)
    register_mode_sparse

#print axioms arbitraryTable_actual_gap

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCell
