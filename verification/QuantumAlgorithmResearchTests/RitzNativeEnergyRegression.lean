import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyContraction
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyEmbedding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyError
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyNorm
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurFourierFactor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurFourierRows
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurInverseTarget
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialFrame
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialMean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialSandwich
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurNormalizedRows
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurOriginalEnergy
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransverseNonzeroGuard
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate

/- EnergyContractionAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.EnergyContractionAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurEnergyContraction ShiftedSchurMaterialSandwich
open scoped ComplexOrder
set_option autoImplicit false

example (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    (energy n t J q a b sigma H).PosSemidef ∧
      (((1-(ell:ℝ)/(sigma:ℝ):ℝ):ℂ) • 1-energy n t J q a b sigma H).PosSemidef :=
  energy_bounds n t J q ell a b sigma H hell ha hb hH

-- The displayed rbar scalar multiplies the SAME actual paid word corner.
example (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellColumn.width n t
    let p := ShiftedSchurMaterialThreshold.program n J q a b sigma (H:ℚ)
    let F := ShiftedSchurMaterialFrame.frame S p*inputFrame n t
    (rbar H:ℂ) • (Fᴴ * reflectionProgramMatrix
      (actualSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) J q a b sigma H) * F) =
      energy n t J q a b sigma H := scaled_code_corner n t J q ell a b sigma H hell ha hb hH

example (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    (unroundedEnergy n t J a b sigma-energy n t J q a b sigma H).PosSemidef ∧
      (((1/(2:ℝ)^q:ℝ):ℂ) • 1-
        (unroundedEnergy n t J a b sigma-energy n t J q a b sigma H)).PosSemidef :=
  rounding_energy_bounds n t J q ell a b sigma H hell ha hb hH

-- Endpoint material a=b=sigma has an exactly zero mask at every q.
example (n t J q : ℕ) (sigma : ℚ) (hsigma : 0 < sigma) (H : ℕ) :
    energy n t J q sigma sigma sigma H=0 := by
  have hc : ShiftedSchurMaterialThreshold.count q sigma sigma (H:ℚ)=0 := by
    simp [ShiftedSchurMaterialThreshold.count,div_self hsigma.ne']
  have hm : diagonalMask n t J q sigma sigma sigma H=0 := by
    ext i j
    simp [diagonalMask,maskValue,ShiftedSchurMaterialMean.value,hc]
  rw [energy,hm,Matrix.mul_zero,Matrix.zero_mul]

#print axioms inputAddress_injective
#print axioms inputFrame_isometry
#print axioms Vhat_isometry
#print axioms energy_bounds
#print axioms scaled_code_corner
#print axioms scalar_rounding_bounds
#print axioms rounding_energy_bounds
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.EnergyContractionAudit

/- EnergyEmbeddingAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.EnergyEmbeddingAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurEnergyEmbedding
set_option autoImplicit false
open scoped BigOperators

example (n qw b qe s : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    finiteBasisPadState (address n qw b qe s l e) (normalizedFibre n l e *ᵥ Qatlib.Foundations.PureStateMath.Ket k) =
      ∑ cell : Fin (2^n), QFTMatrix (2^n) cell k •
        ShiftedSchurCellColumn.atCell n qw b qe s k cell l e
          (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n k l e))
          (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability n k l e)) :=
  fibre_column n qw b qe s k l e hne

example (n qw b qe s : ℕ) (l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) (a : Fin (2^n) → ℂ) (ha : ∀ c, a c ≠ 0) :
    (padding n qw b qe s l e*normalizedFibre n l e)ᴴ * physicalMaterial n qw b qe s a *
      (padding n qw b qe s l e*normalizedFibre n l e) =
      (ShiftedSchurFourierFactor.normalizer (2^n) (endpointWeight n l e) (edgeWeight n l e))ᴴ *
        (QFTMatrix (2^n))ᴴ * q1PairedCellSchur (2^n) a (transverseTau n l e:ℂ) *
        QFTMatrix (2^n) *
        ShiftedSchurFourierFactor.normalizer (2^n) (endpointWeight n l e) (edgeWeight n l e) :=
  original_schur_gram n qw b qe s l e hne a ha

example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ShiftedSchurCellColumn.idealState n t alpha =
      ∑ a : ShiftedSchurCoherentMagnitude.ValidLabel n, alpha a •
        finiteBasisPadState
          (address n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) a.val.2.1 a.val.2.2)
          (normalizedFibre n a.val.2.1 a.val.2.2 *ᵥ Qatlib.Foundations.PureStateMath.Ket a.val.1) := idealState_fibres n t alpha

#print axioms address_injective
#print axioms padding_isometry
#print axioms fibre_column
#print axioms fibre_state
#print axioms idealState_fibres
#print axioms cellIndex_address
#print axioms padding_material
#print axioms original_schur_gram
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.EnergyEmbeddingAudit

/- EnergyErrorAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.EnergyErrorAudit
open Matrix
open ShiftedSchurEnergyError ShiftedSchurEnergyContraction
set_option autoImplicit false

example (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ))
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (energy n t J q a b sigma H*ᵥbeta)-
      Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurCellColumn.idealState n t alpha)
        (Matrix.diagonal (fun z => (exactMaskValue n t J a b sigma z:ℂ))*ᵥ
          ShiftedSchurCellColumn.idealState n t beta)‖ ≤
      (2*(Real.sqrt 1487/128/(2:ℝ)^t)+1/(2:ℝ)^q)*
        ‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ :=
  energy_error n t J q ell a b sigma H hell ha hb hH alpha beta

example (n p J : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ))
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (energy n p J (p+2) a b sigma H*ᵥbeta)-
      idealPair n p J a b sigma alpha beta‖ ≤
      ((7/8:ℝ)/(2:ℝ)^p)*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ :=
  energy_precision n p J ell a b sigma H hell ha hb hH alpha beta

#print axioms ShiftedSchurEnergyError.column_energy_error
#print axioms ShiftedSchurEnergyError.energy_error
#print axioms ShiftedSchurEnergyError.energy_precision
end QuantumAlgorithmResearch.RitzQuantumAccess.EnergyErrorAudit

/- EnergyNormAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.EnergyNormAudit
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false

example (n t J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma)
    (hb : ell ≤ b ∧ b ≤ sigma) (alpha beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    let e := (Equiv.prodComm (Fin (2^n)) (ShiftedSchurOriginalEnergy.Transverse n)).trans
      (ShiftedSchurOriginalEnergy.labels n)
    ShiftedSchurEnergyError.idealPair n t J a b sigma alpha beta =
      Qatlib.Foundations.PureStateMath.Inner alpha ((Matrix.reindex e e (Matrix.blockDiagonal (fun v =>
        (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)-
          (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v))) *ᵥ beta) :=
  ShiftedSchurEnergyNorm.ideal_pair n t J hJ hJn ell a b sigma hell ha hb alpha beta

example (n t J q : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let e := (Equiv.prodComm (Fin (2^n)) (ShiftedSchurOriginalEnergy.Transverse n)).trans
      (ShiftedSchurOriginalEnergy.labels n)
    ‖ShiftedSchurEnergyContraction.energy n t J q a b sigma H-
        Matrix.reindex e e (Matrix.blockDiagonal (fun v =>
          (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)-
            (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v))‖ ≤
      2*ShiftedSchurEnergyError.epsilon t+1/(2:ℝ)^q :=
  ShiftedSchurEnergyNorm.energy_norm n t J q hJ hJn ell a b sigma H hell ha hb hH

example (n p J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    ‖ShiftedSchurEnergyContraction.energy n p J (p+2) a b sigma H-
        ShiftedSchurEnergyNorm.jointB n J a b sigma‖ ≤ (7/8:ℝ)/(2:ℝ)^p :=
  ShiftedSchurEnergyNorm.energy_precision n p J hJ hJn ell a b sigma H hell ha hb hH

example (n t J q : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    ‖ShiftedSchurEnergyContraction.energy n t J q a b sigma H‖ ≤
      1-(ell:ℝ)/(sigma:ℝ) :=
  ShiftedSchurEnergyNorm.native_energy_norm n t J q hJ hJn ell a b sigma H hell ha hb hH

example (n J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let e := (Equiv.prodComm (Fin (2^n)) (ShiftedSchurOriginalEnergy.Transverse n)).trans
      (ShiftedSchurOriginalEnergy.labels n)
    ‖Matrix.reindex e e (Matrix.blockDiagonal (fun v =>
      (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)-
        (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v))‖ ≤
      1-(ell:ℝ)/(sigma:ℝ) :=
  ShiftedSchurEnergyNorm.jointB_norm n J hJ hJn ell a b sigma H hell ha hb hH

#print axioms ShiftedSchurEnergyNorm.native_energy_norm
#print axioms ShiftedSchurEnergyNorm.jointB_norm
#print axioms ShiftedSchurEnergyNorm.joint_entry
#print axioms ShiftedSchurEnergyNorm.ideal_pair
#print axioms ShiftedSchurEnergyNorm.energy_norm
#print axioms ShiftedSchurEnergyNorm.energy_precision
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.EnergyNormAudit

/- MaterialFrameAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.MaterialFrameAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurMaterialFrame
set_option autoImplicit false

-- Every old bit is a free input; only the newly appended comparison bank is zero.
example {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S) :
    (frame S p)ᴴ * reflectionProgramMatrix
      ((q1ComputedMeanSteps p).map (knownWireGateMap (lift p f))) * frame S p =
      Matrix.diagonal (fun x : Reg S =>
        (q1ComparisonValue m (q1ComputedMeanWord p (fun i => x (f i))):ℂ)) :=
  whole_register_corner p f

example (n qw b qe s J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellFourier.width n qw b qe s
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let f := actualInputs n qw b qe s
    (frame S p)ᴴ * reflectionProgramMatrix (mappedSteps p f) * frame S p =
      Matrix.diagonal (fun x : Reg S =>
        (ShiftedSchurMaterialMean.value n J q a c sigma H (selected f x):ℂ)) :=
  actual_corner n qw b qe s J q ell a c sigma H hell ha hc hH

-- Independently consume the exact physical selector at a legal material level.
example (n qw b qe s J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (x : Reg (ShiftedSchurCellFourier.width n qw b qe s)) :
    let z := selected (actualInputs n qw b qe s) x
    z (ShiftedSchurMaterialThreshold.materialWire n J) =
      x (ShiftedSchurCellFourier.cellWires n qw b qe s ⟨n-J,by omega⟩) := by
  dsimp only
  rw [actual_selected_input]
  exact (ShiftedSchurMaterialThreshold.input_read n J hJ hJn
      (fun i => x (ShiftedSchurCellFourier.cellWires n qw b qe s i))
      (x ⟨ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s,by
        change ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s <
          ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+2+n
        omega⟩)
      (x ⟨ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+1,by
        change ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+1 <
          ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+2+n
        omega⟩)).1

#print axioms whole_register_corner
#print axioms whole_register_resources
#print axioms actual_selected_input
#print axioms actual_corner
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.MaterialFrameAudit

/- MaterialMeanAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.MaterialMeanAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurMaterialThreshold
set_option autoImplicit false

-- The literal same finite word's corner, from original rational certificates.
example (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let p := program n J q a b sigma (H:ℚ)
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) *
      q1ComputedMeanFrame p = Matrix.diagonal
        (fun x => (ShiftedSchurMaterialMean.value n J q a b sigma H x:ℂ)) :=
  ShiftedSchurMaterialMean.corner n J q ell a b sigma H hell ha hb hH

-- N4, J*=1: the physical selector is cell bit1, not alternating bit0.
-- The expected counts are 10/0 and the actual q+1-bit thresholds 26/16.
example (cell : Reg 2) (lo hi : Bool) :
    q1ComparisonValue 5
      (q1ComputedMeanWord (program 2 1 4 1 2 2 4) (input 2 cell lo hi)) =
      if lo && hi then 0 else if cell 1 then 0 else (5/8:ℝ) := by
  have h := ShiftedSchurMaterialMean.literal_mean 2 1 4 (by norm_num) (by norm_num)
    1 1 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) cell lo hi
  have hcount : count 4 1 2 4 = 10 := by
    unfold count
    apply (Nat.floor_eq_iff (by norm_num)).2
    norm_num
  have hzero : count 4 2 2 4 = 0 := by norm_num [count]
  norm_num [hcount,hzero] at h
  simpa only [Bool.and_eq_true_iff] using h

-- q=0 and a=sigma are included; tag11 still means zero, never -1.
example (cell : Reg 2) (lo hi : Bool) :
    q1ComparisonValue 1
      (q1ComputedMeanWord (program 2 1 0 1 2 2 4) (input 2 cell lo hi))=0 := by
  have h := ShiftedSchurMaterialMean.literal_mean 2 1 0 (by norm_num) (by norm_num)
    1 1 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) cell lo hi
  have hcount : count 0 1 2 4 = 0 := by
    unfold count
    apply Nat.floor_eq_zero.mpr
    norm_num
  have hzero : count 0 2 2 4 = 0 := by norm_num [count]
  norm_num [hcount,hzero] at h
  exact h

example (n J q : ℕ) (a b sigma H : ℚ) : (program n J q a b sigma H).nodes=8 := rfl

-- The actual inward scalar retains the exact contrast bound needed by the
-- later geometric inverse, including invalid-tag and endpoint cases.
example (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (x : Reg (inputWidth n)) :
    0 ≤ (1-1/(H:ℝ))*ShiftedSchurMaterialMean.value n J q a b sigma H x ∧
      (1-1/(H:ℝ))*ShiftedSchurMaterialMean.value n J q a b sigma H x ≤
        1-(ell:ℝ)/(sigma:ℝ) :=
  ShiftedSchurMaterialMean.scaled_value_bounds n J q ell a b sigma H hell ha hb hH x

#print axioms ShiftedSchurMaterialRounding.rational_parameters
#print axioms ShiftedSchurMaterialRounding.rational_floor_bounds
#print axioms ShiftedSchurMaterialRounding.nat_floor_ratCast
#print axioms counts_produced_word
#print axioms resources
#print axioms ShiftedSchurMaterialMean.count_bounds
#print axioms ShiftedSchurMaterialMean.literal_mean
#print axioms ShiftedSchurMaterialMean.corner
#print axioms ShiftedSchurMaterialMean.value_range
#print axioms ShiftedSchurMaterialMean.scaled_value_bounds
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.MaterialMeanAudit

/- MaterialSandwichAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.MaterialSandwichAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurMaterialSandwich
set_option autoImplicit false

example (n t J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellColumn.width n t
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let F := ShiftedSchurMaterialFrame.frame S p * inputFrame n t
    let f := ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)
    Fᴴ * reflectionProgramMatrix
      (actualSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) J q a c sigma H) * F =
      (Vhat n t)ᴴ * Matrix.diagonal (fun x : Reg S =>
        (ShiftedSchurMaterialMean.value n J q a c sigma H
          (ShiftedSchurMaterialFrame.selected f x):ℂ)) * Vhat n t :=
  code_corner n t J q ell a c sigma H hell ha hc hH

-- Both uses of the old word and the whole fresh comparison bank are charged.
example {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (gs : List (ReflectionGate S)) (hgs : reflectionLegal gs) :
    GateCount (reflectionCompile
      (oldSteps p gs ++ ShiftedSchurMaterialFrame.mappedSteps p f ++ reflectionAdjoint (oldSteps p gs))) =
      2*gs.length+(q1ComputedMeanSteps p).length := (resources p f gs hgs).2.2.2.1

#print axioms old_word_frame
#print axioms corner_transport
#print axioms resources
#print axioms actual_corner
#print axioms code_corner

example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    inputFrame n t *ᵥ alpha = ShiftedSchurCoherentSignedPrep.inputState n t alpha :=
  inputFrame_mulVec n t alpha

example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖toEuclidean_fromVec (Vhat n t *ᵥ alpha-ShiftedSchurCellColumn.idealState n t alpha)‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ := Vhat_error n t alpha

#print axioms inputFrame_mulVec
#print axioms Vhat_mulVec
#print axioms Vhat_error
#print axioms Vhat_norm
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.MaterialSandwichAudit

/- OriginalEnergyAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.OriginalEnergyAudit
open Matrix
open ShiftedSchurOriginalEnergy (Transverse G slice)
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurMaterialSandwich.actualSteps
  ShiftedSchurMaterialSandwich.inputFrame

-- A literal paid successful corner, with its external rbar displayed,
-- compared with the ORIGINAL normalized positive-material Schur blocks.
theorem native_original_energy_error (n t J q : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (alpha beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    let S := ShiftedSchurCellColumn.width n t
    let p := ShiftedSchurMaterialThreshold.program n J q a b sigma (H:ℚ)
    let F := ShiftedSchurMaterialFrame.frame S p * ShiftedSchurMaterialSandwich.inputFrame n t
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (((ShiftedSchurEnergyContraction.rbar H:ℂ) •
        (Fᴴ * reflectionProgramMatrix (ShiftedSchurMaterialSandwich.actualSteps n
          (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) J q a b sigma H) * F))*ᵥbeta)-
      ∑ v : Transverse n, Qatlib.Foundations.PureStateMath.Inner (slice n alpha v)
        ((1-(sigma:ℂ)⁻¹ • G n J a b v)*ᵥslice n beta v)‖ ≤
      (2*(Real.sqrt 1487/128/(2:ℝ)^t)+1/(2:ℝ)^q)*
        ‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
  dsimp only
  rw [ShiftedSchurEnergyContraction.scaled_code_corner n t J q ell a b sigma H hell ha hb hH]
  have he := ShiftedSchurEnergyError.energy_error n t J q ell a b sigma H hell ha hb hH alpha beta
  change ‖Qatlib.Foundations.PureStateMath.Inner alpha (ShiftedSchurEnergyContraction.energy n t J q a b sigma H*ᵥbeta)-
      Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurCellColumn.idealState n t alpha)
        (ShiftedSchurOriginalEnergy.mask n t J a b sigma*ᵥ
          ShiftedSchurCellColumn.idealState n t beta)‖ ≤ _ at he
  rw [ShiftedSchurOriginalEnergy.original_energy_inner n t J hJ hJn ell a b sigma hell ha hb] at he
  exact he

-- The concrete absolute-precision recipe also reaches the original object.
example (n p J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (alpha beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (ShiftedSchurEnergyContraction.energy n p J (p+2) a b sigma H*ᵥbeta)-
      ∑ v : Transverse n, Qatlib.Foundations.PureStateMath.Inner (slice n alpha v)
        ((1-(sigma:ℂ)⁻¹ • G n J a b v)*ᵥslice n beta v)‖ ≤
      ((7/8:ℝ)/(2:ℝ)^p)*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
  have he := ShiftedSchurEnergyError.energy_precision n p J ell a b sigma H hell ha hb hH alpha beta
  change ‖Qatlib.Foundations.PureStateMath.Inner alpha (ShiftedSchurEnergyContraction.energy n p J (p+2) a b sigma H*ᵥbeta)-
      Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurCellColumn.idealState n p alpha)
        (ShiftedSchurOriginalEnergy.mask n p J a b sigma*ᵥ
          ShiftedSchurCellColumn.idealState n p beta)‖ ≤ _ at he
  rw [ShiftedSchurOriginalEnergy.original_energy_inner n p J hJ hJn ell a b sigma hell ha hb] at he
  exact he

#print axioms ShiftedSchurOriginalEnergy.joint_address_injective
#print axioms ShiftedSchurOriginalEnergy.mask_address
#print axioms ShiftedSchurOriginalEnergy.idealState_slices
#print axioms ShiftedSchurOriginalEnergy.original_energy_inner
#print axioms native_original_energy_error
#print axioms ShiftedSchurReferenceRootAccess.error
#print axioms ShiftedSchurTransverseNonzeroGuard.literal_value
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.OriginalEnergyAudit

/- SchurInverseTargetAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.SchurInverseTargetAudit
open Matrix
open scoped Classical
set_option autoImplicit false

/-- Literal original-fibre target: no replacement Schur, supplied inverse,
or unnormalized energy can satisfy this consumer by changing an alias. -/
example (n J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (v : ShiftedSchurOriginalEnergy.Transverse n) :
    let tau := ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2
    let S := q1PairedCellSchur (2^n)
      (fun c => (ShiftedSchurOriginalEnergy.cellMaterial n J a b c : ℂ)) (tau : ℂ)
    let X := Matrix.diagonal (fun k : Fin (2^n) =>
      (ShiftedSchurReferenceRootPhysicalError.physicalMean n k v.val.1 v.val.2 : ℂ))
    let B := (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) -
      (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v
    (4/(sigma : ℂ)) • (X*(1-B)⁻¹*X) =
      (tau : ℂ) • ((QFTMatrix (2^n))ᴴ*S⁻¹*QFTMatrix (2^n)) :=
  ShiftedSchurInverseTarget.inverse_target n J hJ hJn ell a b sigma hell ha hb v

example (n J : ℕ) (ell a b : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a) (hb : ell ≤ b) (v : ShiftedSchurOriginalEnergy.Transverse n) :
    (ShiftedSchurOriginalEnergy.G n J a b v)⁻¹ =
      ShiftedSchurReferenceRootNormalizer.A n v * (QFTMatrix (2^n))ᴴ *
        (q1PairedCellSchur (2^n)
          (fun c => (ShiftedSchurOriginalEnergy.cellMaterial n J a b c : ℂ))
          (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2 : ℂ))⁻¹ *
        QFTMatrix (2^n) * ShiftedSchurReferenceRootNormalizer.A n v :=
  ShiftedSchurInverseTarget.G_inverse n J ell a b hell ha hb v

#print axioms ShiftedSchurInverseTarget.schur_inverse
#print axioms ShiftedSchurInverseTarget.G_eq
#print axioms ShiftedSchurInverseTarget.Ginv_left
#print axioms ShiftedSchurInverseTarget.G_inverse
#print axioms ShiftedSchurInverseTarget.normalizer_inverse_sandwich
#print axioms ShiftedSchurInverseTarget.resolvent_inverse
#print axioms ShiftedSchurInverseTarget.inverse_target
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.SchurInverseTargetAudit

/- SchurNormalizationAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.SchurNormalizationAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurFourierFactor
set_option autoImplicit false

-- Original paired-cell Schur, physical cell mask, and the original positive F.
example (N : ℕ) [NeZero N] (a : Fin N → ℂ) (ha : ∀ c, a c ≠ 0)
    (tau : ℝ) (htau : 0 < tau) :
    let s0 := tau*(1+tau/12)/(1+tau/3)
    let s1 := (1-tau/6)^2/(2*(1+tau/3))
    (normalized N s0 s1)ᴴ*material N a*normalized N s0 s1 =
      (normalizer N s0 s1)ᴴ*(QFTMatrix N)ᴴ*q1PairedCellSchur N a (tau:ℂ)*
        QFTMatrix N*normalizer N s0 s1 :=
  original_schur_normalized_gram N a ha tau htau

-- k0 is retained, including a vanishing difference channel.
example (N : ℕ) [NeZero N] (tau : ℝ) (htau : 0 < tau) :
    let s0 := tau*(1+tau/12)/(1+tau/3)
    let s1 := (1-tau/6)^2/(2*(1+tau/3))
    (normalized N s0 s1)ᴴ*normalized N s0 s1=1 :=
  normalized_isometry N _ _ (by positivity) (by positivity)

example (N : ℕ) [NeZero N] : (normalized N 3 0)ᴴ*normalized N 3 0=1 :=
  normalized_isometry N 3 0 (by norm_num) (by norm_num)

-- Literal half-angle physical target at ORIGINAL k and independent cell.
example (n qw b qe s : ℕ) (k cell l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let u := q1PeriodicCos (2^n) k
    let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let tau := 6*(1-v)/(2+v)
    let s0 := tau*(1+tau/12)/(1+tau/3)
    let s1 := (1-tau/6)^2/(2*(1+tau/3))
    let S := 2*s0+s1*2*(1-u)
    let p := ShiftedSchurPhysicalColumnError.physicalProbability n k l e
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(k.val:ℝ):ℝ):ℂ)*Complex.I)
    ShiftedSchurCellColumn.atCell n qw b qe s k cell l e (Real.sqrt p) (Real.sqrt (1-p)) =
      ((Real.sqrt s0:ℂ)/(Real.sqrt S:ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s cell l e false false)+
      (((Real.sqrt s0:ℂ)/(Real.sqrt S:ℂ))*w^2) •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s cell l e true false)+
      ((Real.sqrt s1:ℂ)*(w^2-1)/(Real.sqrt S:ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s cell l e false true) :=
  ShiftedSchurNormalizedRows.atCell_original_rows n qw b qe s k cell l e hne

#print axioms stacked_gram
#print axioms raw_gram
#print axioms normalized_isometry
#print axioms original_schur_normalized_gram
#print axioms ShiftedSchurFourierRows.qft_next
#print axioms ShiftedSchurFourierRows.normalized_rows
#print axioms ShiftedSchurFourierRows.dyadic_phase
#print axioms ShiftedSchurFourierRows.normalized_dyadic_rows
#print axioms ShiftedSchurNormalizedRows.actual_normalized_rows
#print axioms ShiftedSchurNormalizedRows.atCell_original_rows
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.SchurNormalizationAudit
