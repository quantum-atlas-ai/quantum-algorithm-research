import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurFourierRows
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurNormalizedRows
import Qatlib.Concepts.WalkFind.SearchAlgorithm.FiniteBasisPadding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! bounded candidate. Actual physical cell/row addresses embed
the original normalized Schur factor. Input k is not retained in a second
register: it occurs only as the column index of the original Fourier factor.
The matrix identities here do not execute a new preparation or mask oracle.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyEmbedding
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps
  ShiftedSchurSignedPrep.steps ShiftedSchurSignedPrep.prepSteps ShiftedSchurSignedPrep.phaseSteps
  ShiftedSchurCellFourier.steps ShiftedSchurCellFourier.cellSteps

abbrev width (n qw b qe s : ℕ) := ShiftedSchurCellFourier.width n qw b qe s

noncomputable def address (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (cr : Fin (2^n) × Fin 3) : Reg (width n qw b qe s) :=
  ShiftedSchurPhaseContext.extendedInput n qw b qe s cr.1 l e
    (decide (cr.2=1)) (decide (cr.2=2))

theorem address_injective (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2) :
    Function.Injective (address n qw b qe s l e) := by
  intro cr cr' h
  let A := ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s
  let f := ShiftedSchurPhaseContext.oldPrefix A n
  have hOld := (wire_context_extend (A+2) (A+2+n) f (fun _ => false)).2.2
  have he : ShiftedSchurCoherentMagnitude.rowAddress (2^n) (2^n).size qw b qe s
      (q1NodalGreenInput (2^n) cr.1 l (0,e),cr.2) =
      ShiftedSchurCoherentMagnitude.rowAddress (2^n) (2^n).size qw b qe s
      (q1NodalGreenInput (2^n) cr'.1 l (0,e),cr'.2) := by
    apply hOld
    exact h
  have hp := ShiftedSchurCoherentMagnitude.rowAddress_injective
    (2^n) (2^n).size qw b qe s he
  have hk : (cr.1,l,e)=(cr'.1,l,e) :=
    ShiftedSchurCoherentMagnitude.nodal_input_injective (2^n) (congrArg Prod.fst hp)
  exact Prod.ext (congrArg (fun z : Fin (2^n) × Fin (2^n) × Fin 2 => z.1) hk)
    (congrArg (fun z : Reg (q1NodalGreenInputWidth (2^n).size) × Fin 3 => z.2) hp)

noncomputable def padding (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2) :
    Matrix (Reg (width n qw b qe s)) (Fin (2^n) × Fin 3) ℂ :=
  finiteBasisPadding (address n qw b qe s l e)

theorem padding_isometry (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2) :
    (padding n qw b qe s l e)ᴴ * padding n qw b qe s l e=1 :=
  finiteBasisPadding_isometry _ (address_injective n qw b qe s l e)

noncomputable def transverseTau (n : ℕ) (l : Fin (2^n)) (e : Fin 2) : ℝ :=
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  6*(1-v)/(2+v)

noncomputable def endpointWeight (n : ℕ) (l : Fin (2^n)) (e : Fin 2) : ℝ :=
  let tau := transverseTau n l e
  tau*(1+tau/12)/(1+tau/3)

noncomputable def edgeWeight (n : ℕ) (l : Fin (2^n)) (e : Fin 2) : ℝ :=
  let tau := transverseTau n l e
  (1-tau/6)^2/(2*(1+tau/3))

noncomputable def normalizedFibre (n : ℕ) (l : Fin (2^n)) (e : Fin 2) :
    Matrix (Fin (2^n) × Fin 3) (Fin (2^n)) ℂ :=
  ShiftedSchurFourierFactor.normalized (2^n) (endpointWeight n l e) (edgeWeight n l e)

private theorem row_sum (n qw b qe s : ℕ) (k cell l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    (∑ r : Fin 3, normalizedFibre n l e (cell,r) k •
      Qatlib.Foundations.PureStateMath.Ket (address n qw b qe s l e (cell,r))) =
      QFTMatrix (2^n) cell k • ShiftedSchurCellColumn.atCell n qw b qe s k cell l e
        (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n k l e))
        (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability n k l e)) := by
  have ha := ShiftedSchurNormalizedRows.atCell_original_rows n qw b qe s k cell l e hne
  dsimp only at ha
  rw [ha]
  dsimp only [normalizedFibre]
  simp_rw [ShiftedSchurFourierRows.normalized_dyadic_rows]
  rw [Fin.sum_univ_three]
  simp [address,ShiftedSchurFourierFactor.symbol,endpointWeight,edgeWeight,transverseTau,
    smul_add,smul_smul,mul_comm]

private theorem rectangular_ket {I J : Type} [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) (i : I) (j : J) : (B *ᵥ Qatlib.Foundations.PureStateMath.Ket j) i=B i j := by
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- The complete original longitudinal fibre, including k0, at its actual
physical cell/row code. Only the transverse alias is required nonzero. -/
theorem fibre_column (n qw b qe s : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    finiteBasisPadState (address n qw b qe s l e) (normalizedFibre n l e *ᵥ Qatlib.Foundations.PureStateMath.Ket k) =
      ∑ cell : Fin (2^n), QFTMatrix (2^n) cell k •
        ShiftedSchurCellColumn.atCell n qw b qe s k cell l e
          (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n k l e))
          (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability n k l e)) := by
  calc
    _ = finiteBasisPadState (address n qw b qe s l e)
        (∑ cr : Fin (2^n) × Fin 3, (normalizedFibre n l e *ᵥ Qatlib.Foundations.PureStateMath.Ket k) cr • Qatlib.Foundations.PureStateMath.Ket cr) :=
      congrArg (finiteBasisPadState (address n qw b qe s l e)) (state_ket_expansion _)
    _ = ∑ cell : Fin (2^n), ∑ r : Fin 3,
        normalizedFibre n l e (cell,r) k • Qatlib.Foundations.PureStateMath.Ket (address n qw b qe s l e (cell,r)) := by
      rw [finiteBasisPadState_sum,Fintype.sum_prod_type]
      simp only [finiteBasisPadState_smul,finiteBasisPadState_ket,rectangular_ket]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro cell _
      exact row_sum n qw b qe s k cell l e hne

theorem fibre_state (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) (alpha : Qatlib.Foundations.PureStateMath.QState (Fin (2^n))) :
    finiteBasisPadState (address n qw b qe s l e) (normalizedFibre n l e *ᵥ alpha) =
      ∑ k : Fin (2^n), alpha k • ∑ cell : Fin (2^n), QFTMatrix (2^n) cell k •
        ShiftedSchurCellColumn.atCell n qw b qe s k cell l e
          (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n k l e))
          (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability n k l e)) := by
  calc
    _ = finiteBasisPadState (address n qw b qe s l e)
        (normalizedFibre n l e *ᵥ (∑ k, alpha k • Qatlib.Foundations.PureStateMath.Ket k)) :=
      congrArg (fun psi => finiteBasisPadState (address n qw b qe s l e)
        (normalizedFibre n l e *ᵥ psi)) (state_ket_expansion alpha)
    _ = ∑ k, alpha k • finiteBasisPadState (address n qw b qe s l e)
        (normalizedFibre n l e *ᵥ Qatlib.Foundations.PureStateMath.Ket k) := by
      rw [Matrix.mulVec_sum,finiteBasisPadState_sum]
      simp only [Matrix.mulVec_smul,finiteBasisPadState_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [fibre_column n qw b qe s k l e hne]

/-- Full coherent idealState is the sum of its ORIGINAL normalized fibres,
each padded at the real cell/l/e/row addresses, with no original-k copy. -/
theorem idealState_fibres (n t : ℕ)
    (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ShiftedSchurCellColumn.idealState n t alpha =
      ∑ a : ShiftedSchurCoherentMagnitude.ValidLabel n, alpha a •
        finiteBasisPadState
          (address n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) a.val.2.1 a.val.2.2)
          (normalizedFibre n a.val.2.1 a.val.2.2 *ᵥ Qatlib.Foundations.PureStateMath.Ket a.val.1) := by
  unfold ShiftedSchurCellColumn.idealState
  apply Finset.sum_congr rfl
  intro a _
  rw [fibre_column n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
    a.val.1 a.val.2.1 a.val.2.2 a.property]

noncomputable def cellIndex (n qw b qe s : ℕ) (z : Reg (width n qw b qe s)) : Fin (2^n) :=
  q1LSBQFTIndex n (fun i => z (ShiftedSchurCellFourier.cellWires n qw b qe s i))

theorem cellIndex_address (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (cr : Fin (2^n) × Fin 3) : cellIndex n qw b qe s (address n qw b qe s l e cr)=cr.1 := by
  have hr : (fun i => address n qw b qe s l e cr
      (ShiftedSchurCellFourier.cellWires n qw b qe s i))=ShiftedSchurPhaseContext.lowK n cr.1 := by
    funext i
    exact ShiftedSchurCellFourier.extendedInput_read n qw b qe s cr.1 l e _ _ i
  unfold cellIndex
  rw [hr]
  apply Fin.ext
  exact ((q1_lsb_qft_positive_matrix n).2.1 _).trans
    (ShiftedSchurPhaseContext.lowK_value n cr.1)

/-- Exact cellwise multiplication on the physical register. Its unused-tag
extension is immaterial to this Gram; this is not the rounded mean word. -/
noncomputable def physicalMaterial (n qw b qe s : ℕ) (a : Fin (2^n) → ℂ) :
    Matrix (Reg (width n qw b qe s)) (Reg (width n qw b qe s)) ℂ :=
  Matrix.diagonal (fun z => a (cellIndex n qw b qe s z))

theorem padding_material (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (a : Fin (2^n) → ℂ) :
    (padding n qw b qe s l e)ᴴ * physicalMaterial n qw b qe s a * padding n qw b qe s l e =
      ShiftedSchurFourierFactor.material (2^n) a := by
  have hm (z : Reg (width n qw b qe s)) (cr : Fin (2^n) × Fin 3) :
      (physicalMaterial n qw b qe s a*padding n qw b qe s l e) z cr =
        a (cellIndex n qw b qe s z)*padding n qw b qe s l e z cr := Matrix.diagonal_mul _ _ _ _
  ext cr cr'
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,hm]
  simp only [padding,finiteBasisPadding]
  rw [Finset.sum_eq_single (address n qw b qe s l e cr)]
  · simp [ShiftedSchurFourierFactor.material,Matrix.diagonal_apply,
      (address_injective n qw b qe s l e).eq_iff,cellIndex_address]
  · intro z _ hz
    simp [hz]
  · simp

theorem transverseTau_pos (n : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) : 0<transverseTau n l e := by
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  have hv : -1≤v := Real.neg_one_le_cos _
  have hg := q1_frequency_periodic_one_sub_cos_lower
    (2*(2^n)) (q1AliasIndex (2^n) e l) hne
  have hp : (0:ℝ)<8/(((2*(2^n):ℕ):ℝ)^2) := by positivity
  have hvlt : v<1 := by change _≤1-v at hg; linarith only [hg,hp]
  change 0<6*(1-v)/(2+v)
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hvlt)) (by linarith only [hv])

/-- Exact original Schur Gram of the physical embedded normalized fibre.
This algebraic material diagonal is not a claim about rounded mask execution. -/
theorem original_schur_gram (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) (a : Fin (2^n) → ℂ) (ha : ∀ c, a c≠0) :
    (padding n qw b qe s l e*normalizedFibre n l e)ᴴ * physicalMaterial n qw b qe s a *
      (padding n qw b qe s l e*normalizedFibre n l e) =
      (ShiftedSchurFourierFactor.normalizer (2^n) (endpointWeight n l e) (edgeWeight n l e))ᴴ *
        (QFTMatrix (2^n))ᴴ * q1PairedCellSchur (2^n) a (transverseTau n l e:ℂ) *
        QFTMatrix (2^n) *
        ShiftedSchurFourierFactor.normalizer (2^n) (endpointWeight n l e) (edgeWeight n l e) := by
  calc
    _ = (normalizedFibre n l e)ᴴ *
        ((padding n qw b qe s l e)ᴴ * physicalMaterial n qw b qe s a * padding n qw b qe s l e) *
        normalizedFibre n l e := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (normalizedFibre n l e)ᴴ * ShiftedSchurFourierFactor.material (2^n) a *
        normalizedFibre n l e := by rw [padding_material]
    _ = _ := ShiftedSchurFourierFactor.original_schur_normalized_gram
      (2^n) a ha (transverseTau n l e) (transverseTau_pos n l e hne)

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyEmbedding
