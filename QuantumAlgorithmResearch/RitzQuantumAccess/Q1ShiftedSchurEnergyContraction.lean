import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialSandwich
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! actual-word consumer. Exact contrast contraction is derived from
the actual clean-code isometry and inward material mask. The external scalar
rbar is displayed; its implementation is not silently charged as a free gate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyContraction
open Matrix
open ShiftedSchurMaterialSandwich
open scoped Classical ComplexOrder
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurCellFourier.steps
  ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program

noncomputable def inputAddress (n t : ℕ) (a : ShiftedSchurCoherentMagnitude.ValidLabel n) :
    Reg (ShiftedSchurCellColumn.width n t) :=
  ShiftedSchurPhaseContext.extendedInput n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2 false false

theorem inputAddress_injective (n t : ℕ) : Function.Injective (inputAddress n t) := by
  let f := ShiftedSchurPhaseContext.oldPrefix
    (ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)) n
  have ha (a : ShiftedSchurCoherentMagnitude.ValidLabel n) :
      inputAddress n t a=wireContextExtend f (fun _ => false)
        (ShiftedSchurCoherentMagnitude.inputAddress n t a) := by
    dsimp only [inputAddress,ShiftedSchurPhaseContext.extendedInput,
      ShiftedSchurPhaseContext.extendOld,ShiftedSchurCoherentMagnitude.inputAddress,
      ShiftedSchurCoherentMagnitude.labelAddress,ShiftedSchurCoherentMagnitude.rowAddress,
      ShiftedSchurCoherentMagnitude.labelInput,f]
    rfl
  intro a b h
  apply ShiftedSchurCoherentMagnitude.inputAddress_injective n t
  apply (wire_context_extend _ _ f (fun _ => false)).2.2
  rw [← ha a,← ha b]
  exact h

theorem inputFrame_isometry (n t : ℕ) :
    (inputFrame n t)ᴴ*inputFrame n t=1 := by
  have he : inputFrame n t=finiteBasisPadding (inputAddress n t) := by
    ext z a
    by_cases h : z=inputAddress n t a <;> simp [inputFrame,finiteBasisPadding,inputAddress] at h ⊢
  rw [he]
  exact finiteBasisPadding_isometry _ (inputAddress_injective n t)

theorem Vhat_isometry (n t : ℕ) : (Vhat n t)ᴴ*Vhat n t=1 := by
  let gs := ShiftedSchurCellFourier.steps n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1)
  have hu : (reflectionProgramMatrix gs)ᴴ*reflectionProgramMatrix gs=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
      (reflectionProgramMatrix_unitary gs
        (ShiftedSchurCellFourier.resources n (2*t+2*n+12) (2*t+8)
          (2*t+8) ((2*t+8)-1)).1)
  change (reflectionProgramMatrix gs*inputFrame n t)ᴴ*
    (reflectionProgramMatrix gs*inputFrame n t)=1
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (reflectionProgramMatrix gs)ᴴ,hu,Matrix.one_mul,inputFrame_isometry]

noncomputable def rbar (H : ℕ) : ℝ := 1-1/(H:ℝ)

noncomputable def maskValue (n t J q : ℕ) (a b sigma : ℚ) (H : ℕ)
    (x : Reg (ShiftedSchurCellColumn.width n t)) : ℝ :=
  ShiftedSchurMaterialMean.value n J q a b sigma H
    (ShiftedSchurMaterialFrame.selected
      (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1)) x)

noncomputable def diagonalMask (n t J q : ℕ) (a b sigma : ℚ) (H : ℕ) :
    Matrix (Reg (ShiftedSchurCellColumn.width n t)) (Reg (ShiftedSchurCellColumn.width n t)) ℂ :=
  Matrix.diagonal (fun x => ((rbar H*maskValue n t J q a b sigma H x:ℝ):ℂ))

noncomputable def energy (n t J q : ℕ) (a b sigma : ℚ) (H : ℕ) :
    Matrix (ShiftedSchurCoherentMagnitude.ValidLabel n) (ShiftedSchurCoherentMagnitude.ValidLabel n) ℂ :=
  (Vhat n t)ᴴ*diagonalMask n t J q a b sigma H*Vhat n t

/-- Positivity and the exact contrast upper bound for the actual native
column sandwich. Arbitrary q, including zero, is permitted. -/
theorem energy_bounds (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    (energy n t J q a b sigma H).PosSemidef ∧
      (((1-(ell:ℝ)/(sigma:ℝ):ℝ):ℂ) • 1-energy n t J q a b sigma H).PosSemidef := by
  let c : ℝ := 1-(ell:ℝ)/(sigma:ℝ)
  have hbound (x : Reg (ShiftedSchurCellColumn.width n t)) :
      0 ≤ rbar H*maskValue n t J q a b sigma H x ∧
        rbar H*maskValue n t J q a b sigma H x ≤ c :=
    ShiftedSchurMaterialMean.scaled_value_bounds n J q ell a b sigma H hell ha hb hH _
  have hd : (diagonalMask n t J q a b sigma H).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro x
    change (0:ℂ) ≤ ((rbar H*maskValue n t J q a b sigma H x:ℝ):ℂ)
    exact_mod_cast (hbound x).1
  have hgap : (Matrix.diagonal (fun x : Reg (ShiftedSchurCellColumn.width n t) =>
      ((c-rbar H*maskValue n t J q a b sigma H x:ℝ):ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro x
    change (0:ℂ) ≤ ((c-rbar H*maskValue n t J q a b sigma H x:ℝ):ℂ)
    exact_mod_cast sub_nonneg.mpr (hbound x).2
  have he : Matrix.diagonal (fun x : Reg (ShiftedSchurCellColumn.width n t) =>
      ((c-rbar H*maskValue n t J q a b sigma H x:ℝ):ℂ)) =
      (c:ℂ) • 1-diagonalMask n t J q a b sigma H := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [diagonalMask]
    · simp [diagonalMask,hij]
  refine ⟨hd.conjTranspose_mul_mul_same (Vhat n t),?_⟩
  have hg := hgap.conjTranspose_mul_mul_same (Vhat n t)
  rw [he] at hg
  have hform : (Vhat n t)ᴴ*((c:ℂ) • 1-diagonalMask n t J q a b sigma H)*Vhat n t =
      (c:ℂ) • 1-energy n t J q a b sigma H := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,energy]
    rw [Vhat_isometry]
  exact hform ▸ hg

/-- The preceding bounded matrix is the displayed rbar multiple of the
literal paid source/PREP/phase/QFT/mean/inverse word's successful corner. -/
theorem scaled_code_corner (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellColumn.width n t
    let p := ShiftedSchurMaterialThreshold.program n J q a b sigma (H:ℚ)
    let F := ShiftedSchurMaterialFrame.frame S p*inputFrame n t
    (rbar H:ℂ) • (Fᴴ * reflectionProgramMatrix
      (actualSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) J q a b sigma H) * F) =
      energy n t J q a b sigma H := by
  dsimp only
  rw [code_corner n t J q ell a b sigma H hell ha hb hH]
  have hd : diagonalMask n t J q a b sigma H =
      (rbar H:ℂ) • Matrix.diagonal (fun x => (maskValue n t J q a b sigma H x:ℂ)) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [diagonalMask]
    · simp [diagonalMask,hij]
  unfold energy
  rw [hd]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  rfl

noncomputable def exactValue (n J : ℕ) (a b sigma : ℚ)
    (x : Reg (ShiftedSchurMaterialThreshold.inputWidth n)) : ℝ :=
  if x (ShiftedSchurMaterialThreshold.lowWire n) && x (ShiftedSchurMaterialThreshold.highWire n)
    then 0 else 1-((if x (ShiftedSchurMaterialThreshold.materialWire n J) then b else a:ℚ):ℝ)/(sigma:ℝ)

theorem scalar_rounding_bounds (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (x : Reg (ShiftedSchurMaterialThreshold.inputWidth n)) :
    0 ≤ exactValue n J a b sigma x-rbar H*ShiftedSchurMaterialMean.value n J q a b sigma H x ∧
      exactValue n J a b sigma x-rbar H*ShiftedSchurMaterialMean.value n J q a b sigma H x ≤
        1/(2:ℝ)^q := by
  have hr : rbar H ≤ 1 := by
    unfold rbar
    have hp : (0:ℝ) ≤ 1/(H:ℝ) := by positivity
    linarith
  have hc (c : ℚ) (hcl : ell ≤ c) (hcs : c ≤ sigma) :
      0 ≤ (1-(c:ℝ)/(sigma:ℝ))-rbar H*
        ((ShiftedSchurMaterialThreshold.count q c sigma (H:ℚ):ℝ)/(2:ℝ)^q) ∧
        (1-(c:ℝ)/(sigma:ℝ))-rbar H*
          ((ShiftedSchurMaterialThreshold.count q c sigma (H:ℚ):ℝ)/(2:ℝ)^q) ≤ 1/(2:ℝ)^q := by
    have hg := ShiftedSchurMaterialMean.count_bounds ell c sigma H q hell hcl hcs hH
    have hdiv : rbar H/(2:ℝ)^q ≤ 1/(2:ℝ)^q :=
      div_le_div_of_nonneg_right hr (by positivity)
    rw [← mul_div_assoc]
    exact ⟨hg.2.1,hg.2.2.le.trans hdiv⟩
  unfold exactValue ShiftedSchurMaterialMean.value
  split_ifs
  · simp
  · exact hc b hb.1 hb.2
  · exact hc a ha.1 ha.2

noncomputable def exactMaskValue (n t J : ℕ) (a b sigma : ℚ)
    (x : Reg (ShiftedSchurCellColumn.width n t)) : ℝ :=
  exactValue n J a b sigma (ShiftedSchurMaterialFrame.selected
    (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)) x)

noncomputable def unroundedEnergy (n t J : ℕ) (a b sigma : ℚ) :
    Matrix (ShiftedSchurCoherentMagnitude.ValidLabel n) (ShiftedSchurCoherentMagnitude.ValidLabel n) ℂ :=
  (Vhat n t)ᴴ*Matrix.diagonal (fun x => (exactMaskValue n t J a b sigma x:ℂ))*Vhat n t

/-- Rounding alone changes the SAME actual-column energy by a nonnegative
matrix bounded by 2^-q I, with no label-count or mesh-size factor. This does
not yet compare the actual column with the ideal original energy column. -/
theorem rounding_energy_bounds (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    (unroundedEnergy n t J a b sigma-energy n t J q a b sigma H).PosSemidef ∧
      (((1/(2:ℝ)^q:ℝ):ℂ) • 1-
        (unroundedEnergy n t J a b sigma-energy n t J q a b sigma H)).PosSemidef := by
  let d := fun x : Reg (ShiftedSchurCellColumn.width n t) =>
    exactMaskValue n t J a b sigma x-rbar H*maskValue n t J q a b sigma H x
  have hbnd (x : Reg (ShiftedSchurCellColumn.width n t)) : 0 ≤ d x ∧ d x ≤ 1/(2:ℝ)^q :=
    scalar_rounding_bounds n J q ell a b sigma H hell ha hb hH _
  have hd : (Matrix.diagonal (fun x => (d x:ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro x
    change (0:ℂ) ≤ (d x:ℂ)
    exact_mod_cast (hbnd x).1
  have hg : (Matrix.diagonal (fun x => ((1/(2:ℝ)^q-d x:ℝ):ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro x
    change (0:ℂ) ≤ ((1/(2:ℝ)^q-d x:ℝ):ℂ)
    exact_mod_cast sub_nonneg.mpr (hbnd x).2
  have he : Matrix.diagonal (fun x => (d x:ℂ)) =
      Matrix.diagonal (fun x => (exactMaskValue n t J a b sigma x:ℂ))-
        diagonalMask n t J q a b sigma H := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [d,diagonalMask]
    · simp [d,diagonalMask,hij]
  have he' : Matrix.diagonal (fun x => ((1/(2:ℝ)^q-d x:ℝ):ℂ)) =
      ((1/(2:ℝ)^q:ℝ):ℂ) • 1-Matrix.diagonal (fun x => (d x:ℂ)) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [hij]
  have hdiff : (Vhat n t)ᴴ*Matrix.diagonal (fun x => (d x:ℂ))*Vhat n t =
      unroundedEnergy n t J a b sigma-energy n t J q a b sigma H := by
    rw [he,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  refine ⟨hdiff ▸ hd.conjTranspose_mul_mul_same (Vhat n t),?_⟩
  have hgp := hg.conjTranspose_mul_mul_same (Vhat n t)
  rw [he',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Vhat_isometry,hdiff] at hgp
  exact hgp

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyContraction
