import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductAnchorCellKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellFrame
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralMultiplier
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalExceptionalTemperatureCount
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredFamily
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-! The four-level product-anchor certificate in the actual two-qubit
register, using the six original normalized proposals at every finite β. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.AnchorPhysical
open Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell (liftAlg equiv)
noncomputable section
abbrev R4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev C4 := Operator 4
abbrev D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2
def cx : R4 →+* C4 := Complex.ofRealHom.mapMatrix
def phys (P : R4) : Operator D := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (cx P)
def U : Operator D := phys anchorCellBasis
def lam (i : Fin D) : ℝ := (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.symm i).val
def H : Operator D := Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam

private theorem cx_star (P : R4) : (cx P)ᴴ=cx P.transpose := by
  ext i j; change star ((P j i:ℝ):ℂ)=_; simp [cx,Matrix.transpose_apply]

theorem unitary : Uᴴ*U=1 := by
  unfold U phys
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star,cx_star,← map_mul,← map_mul,anchorCellBasis_orthogonal,map_one,map_one]

theorem hermitian : H.IsHermitian := by
  have hd : (Matrix.diagonal (fun i => (lam i:ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint]
  change (U*Matrix.diagonal (fun i => (lam i:ℂ))*Uᴴ)ᴴ=_
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hd.eq,Matrix.mul_assoc]
  exact (Matrix.mul_assoc _ _ _).symm

private theorem filtered (β : ℝ) (P : R4) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (physicalFilteredProposal H hermitian β (phys P)) =
      phys (anchorCellFiltered (Real.exp (-(β^2)/8)) P) := by
  rw [chosenSpectral_physicalFilteredProposal H hermitian U lam unitary rfl]
  have hcoord : Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (phys P) =
      phys (anchorCellBasis.transpose*P*anchorCellBasis) := by
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U phys
    rw [Matrix.conjTranspose_conjTranspose,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star,cx_star,
      map_mul,map_mul,map_mul,map_mul]
  rw [hcoord]
  ext i j; obtain ⟨i,rfl⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.surjective i; obtain ⟨j,rfl⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv.surjective j
  simp only [bohrMultiplier,phys,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_apply_eq,lam,Equiv.symm_apply_apply]
  change (dllGaussianFilter β ((i.val:ℝ)-(j.val:ℝ)):ℂ) *
    ((anchorCellBasis.transpose*P*anchorCellBasis) i j:ℂ) = (anchorCellFiltered _ P i j:ℂ)
  rw [anchorCellMask_gaussian]
  simp [anchorCellFiltered]

def Zl : R4 := fun i j => if i=j then (if i.val<2 then 1 else -1) else 0
def Zr : R4 := fun i j => if i=j then (if i.val%2=0 then 1 else -1) else 0

private theorem raw_axes :
    phys anchorXLeft=Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0,0) ∧ phys anchorXRight=Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0) ∧
    phys Zl=Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0,2) ∧ phys Zr=Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,2) := by
  simp only [phys,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table,EquivLike.apply_eq_iff_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [cx,anchorXLeft,anchorXRight,Zl,Zr,Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals,Fin.isValue,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

private theorem num_eq :
    phys anchorCellNumber = 1 - ((1/2:ℂ) • (phys Zl+phys Zr)) := by
  have h : cx anchorCellNumber=1-(1/2:ℂ) • (cx Zl+cx Zr) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [cx,anchorCellNumber,Zl,Zr,Matrix.one_apply]
  unfold phys; rw [h,map_sub,map_one,map_smul,map_add]

private theorem filter_one (β : ℝ) : physicalFilteredProposal H hermitian β 1=1 := by
  have hunit : U*Uᴴ=1 := mul_eq_one_comm.mp unitary
  have hinj := Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_injective Uᴴ (by simpa using hunit)
  apply hinj
  change Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (physicalFilteredProposal H hermitian β 1)=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U 1
  rw [chosenSpectral_physicalFilteredProposal H hermitian U lam unitary rfl]
  have h1 : Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U 1 = 1 := by simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,unitary]
  rw [h1]
  ext i j; by_cases he : i=j <;> simp [bohrMultiplier,Matrix.one_apply,he,dllGaussianFilter]

theorem filtered_commutant (β : ℝ) (Y : Operator D)
    (hc : ∀ p, physicalFilteredProposal H hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)*Y =
      Y*physicalFilteredProposal H hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)) : ∃ c : ℂ, Y=c • 1 := by
  let T := Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U Y
  let Z := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.symm T
  let u := Real.exp (-(β^2)/8)
  have hN : Commute Y (physicalFilteredProposal H hermitian β (phys anchorCellNumber)) := by
    rw [num_eq,physicalFilteredProposal_sub_linear,filter_one,physicalFilteredProposal_smul,
      physicalFilteredProposal_add_linear,raw_axes.2.2.1,raw_axes.2.2.2]
    exact (Commute.one_right Y).sub_right (((show Commute Y _ from (hc (0,2)).symm).add_right
      (show Commute Y _ from (hc (1,2)).symm)).smul_right _)
  have transport (P : R4) (hh : Commute Y (physicalFilteredProposal H hermitian β (phys P))) :
      Commute Z (cx (anchorCellFiltered u P)) := by
    apply (show Function.Injective Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg from Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.injective)
    rw [map_mul,map_mul,show Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Z=T from Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.apply_symm_apply _]
    change T * phys (anchorCellFiltered u P) = phys (anchorCellFiltered u P)*T
    rw [← filtered β P]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ Y * Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ _ = Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ _ * Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ Y
    have hu : Uᴴᴴ*Uᴴ=1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp unitary
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_mul _ _ _ hu,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_mul _ _ _ hu,hh.eq]
  have hZ := anchorCell_filtered_commutant (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg β]))
    Z (transport _ hN) (transport _ (raw_axes.1 ▸ (hc (0,0)).symm))
    (transport _ (raw_axes.2.1 ▸ (hc (1,0)).symm))
  refine ⟨Z 0 0,?_⟩
  have hz := congrArg Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg hZ
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.symm T) = _ at hz
  rw [AlgEquiv.apply_symm_apply,map_smul,map_one] at hz
  have hh := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U) hz
  rw [show Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U T=Y from Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse U Y unitary] at hh
  simpa [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,Matrix.mul_smul,Matrix.smul_mul,mul_eq_one_comm.mp unitary] using hh

theorem zero_iff (β : ℝ) (X : Operator D) :
    physicalDllPlainEnergy H hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X=0 ↔
      ∃ c : ℂ, X=c • CFC.sqrt (hermGibbs H hermitian β) :=
  physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_filteredComm (by decide) H hermitian β (filtered_commutant β) X

/-- The actual smallest positive gap exists throughout this explicit cell
family, including every positive inverse temperature. This claim is pointwise
in temperature and has no gap lower bound as β tends to infinity. -/
theorem actual_positive_gap (β : ℝ) :
    0 < physicalLocalPauliDllPlainPositiveGap 2 H hermitian β := by
  have hk (X : Operator D) (hx : physicalDllPlainParentOp H hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X=0) :
      ∃ c : ℂ, X=c • CFC.sqrt (hermGibbs H hermitian β) := by
    apply (zero_iff β X).mp
    rw [physicalDllPlainEnergy_eq_parentOp,hx]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re]
  have hs := physicalDllPlainParentOp_selfAdjoint H hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
  have hn := physicalDllPlainParentOp_nonneg H hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
  have hne := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension (by decide : 0<2)) _ _ hk
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _ hs hn hne)

/-- The finite-exception set of the general cardinal theorem is actually
empty in this concrete cell, not merely bounded by a determinant count. -/
theorem exceptional_temperatures_empty : physicalExceptionalPauliTemperatures H hermitian = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro β hb
  obtain ⟨_,Y,hc,hn⟩ := hb
  exact hn (filtered_commutant β Y hc)

#print axioms exceptional_temperatures_empty
#print axioms actual_positive_gap
#print axioms zero_iff
end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.AnchorPhysical
