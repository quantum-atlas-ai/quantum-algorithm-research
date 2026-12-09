module

public import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
public import Qatlib.Concepts.LocalMachine.LocalTransport.MatrixRepresentationBridges
public import Mathlib.Tactic

@[expose] public section

/-! Concrete addressed two-level frames and an entrywise residual certificate.
The supplied list is executed by actual left multiplication in its given order. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open scoped Classical BigOperators Matrix.Norms.L2Operator

structure MatrixFrame (D : ℕ) where
  pivot : Fin D
  other : Fin D
  block : Matrix (Fin 2) (Fin 2) ℂ

def MatrixFrameLegal {D : ℕ} (f : MatrixFrame D) : Prop :=
  f.pivot ≠ f.other ∧ f.block ∈ Matrix.unitaryGroup (Fin 2) ℂ

def matrixFrameInstruction {D : ℕ} (f : MatrixFrame D) : TwoLevelInstruction (Fin D) :=
  .pair f.pivot f.other (relabelGate boolEquivFin2.symm f.block)

def matrixFrameMatrix {D : ℕ} (f : MatrixFrame D) : Matrix (Fin D) (Fin D) ℂ :=
  twoLevelMatrix (matrixFrameInstruction f)

def matrixFrameProduct {D : ℕ} (frames : List (MatrixFrame D)) : Matrix (Fin D) (Fin D) ℂ :=
  twoLevelProgram (frames.map matrixFrameInstruction)

/-- Block coordinate zero is the pivot, and coordinate one is the row to
eliminate. All remaining coordinates carry the identity. -/
theorem matrixFrameMatrix_entry {D : ℕ} (f : MatrixFrame D) (u v : Fin D) :
    matrixFrameMatrix f u v =
      if u=f.pivot then
        if v=f.pivot then f.block 0 0 else if v=f.other then f.block 0 1 else 0
      else if u=f.other then
        if v=f.pivot then f.block 1 0 else if v=f.other then f.block 1 1 else 0
      else if u=v then 1 else 0 := by
  simp [matrixFrameMatrix,matrixFrameInstruction,twoLevelMatrix,relabelGate,boolEquivFin2]

theorem matrixFrameMatrix_unitary {D : ℕ} (f : MatrixFrame D) (hf : MatrixFrameLegal f) :
    matrixFrameMatrix f ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  apply twoLevelMatrix_unitary
  exact ⟨hf.1,(relabelGate_mem_unitaryGroup boolEquivFin2.symm f.block).mpr hf.2⟩

theorem matrixFrameProduct_foldl {D : ℕ} (frames : List (MatrixFrame D)) :
    matrixFrameProduct frames=frames.foldl (fun P f => matrixFrameMatrix f*P) 1 := by
  simp only [matrixFrameProduct,twoLevelProgram,List.foldl_map,matrixFrameMatrix]

theorem matrixFrameProduct_cons {D : ℕ} (f : MatrixFrame D) (frames : List (MatrixFrame D)) :
    matrixFrameProduct (f::frames)=matrixFrameProduct frames*matrixFrameMatrix f := by
  exact twoLevelProgram_cons (matrixFrameInstruction f) (frames.map matrixFrameInstruction)

theorem matrixFrameProduct_unitary {D : ℕ} (frames : List (MatrixFrame D))
    (hframes : ∀ f ∈ frames, MatrixFrameLegal f) :
    matrixFrameProduct frames ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  apply twoLevelProgram_unitary
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact ⟨(hframes f hf).1,
    (relabelGate_mem_unitaryGroup boolEquivFin2.symm f.block).mpr (hframes f hf).2⟩

private theorem norm_le_of_entry_square_sum {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (r : ℝ) (hr : 0 ≤ r)
    (hs : (∑ i : Fin D, ∑ j : Fin D, Complex.normSq (A i j)) ≤ r^2) : ‖A‖ ≤ r := by
  have hF : spectralFrobenius A ≤ r := by
    apply (sq_le_sq₀ (spectralFrobenius_nonneg _) hr).mp
    simpa only [spectralFrobenius_sq] using! hs
  exact (spectral_operator_norm_le_frobenius A).trans hF

private theorem input_operator_error {D : ℕ} (M0 U : Matrix (Fin D) (Fin D) ℂ)
    (eta : ℝ) (heta : 0 ≤ eta) (hentry : ∀ i j, ‖M0 i j-U i j‖ ≤ eta) :
    ‖M0-U‖ ≤ (D : ℝ)*eta := by
  have h := Qatlib.Concepts.LocalMachine.LocalTransport.spectralFrobenius_le_entry_bound (M0-U) eta heta hentry
  have hroot : Real.sqrt (((D*D : ℕ) : ℝ))=(D : ℝ) := by
    rw [Nat.cast_mul,← pow_two,Real.sqrt_sq (Nat.cast_nonneg D)]
  simp only [Fintype.card_fin] at h
  rw [hroot] at h
  exact (spectral_operator_norm_le_frobenius (M0-U)).trans h

/-- A finite squared-entry residual and the original entry-access contract
certify the complete output phase. U need not itself be assumed unitary. -/
theorem matrixFrame_residual_certificate {D : ℕ} (frames : List (MatrixFrame D))
    (hframes : ∀ f ∈ frames, MatrixFrameLegal f)
    (M0 U : Matrix (Fin D) (Fin D) ℂ) (eta rho : ℝ)
    (heta : 0 ≤ eta) (hrho : 0 ≤ rho)
    (hentry : ∀ i j, ‖M0 i j-U i j‖ ≤ eta)
    (hresidual : (∑ i : Fin D, ∑ j : Fin D,
      Complex.normSq ((matrixFrameProduct frames*M0-1) i j)) ≤ rho^2) :
    ‖(matrixFrameProduct frames)ᴴ-U‖ ≤ rho+(D : ℝ)*eta := by
  let P := matrixFrameProduct frames
  have hP : P ∈ Matrix.unitaryGroup (Fin D) ℂ := matrixFrameProduct_unitary frames hframes
  have hPP : Pᴴ*P=1 := by simpa only [Matrix.star_eq_conjTranspose] using! hP.1
  have hPn : ‖Pᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one hP
  have hR : ‖P*M0-1‖ ≤ rho := norm_le_of_entry_square_sum _ rho hrho hresidual
  have hdiff : Pᴴ-M0= -(Pᴴ*(P*M0-1)) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hPP,Matrix.one_mul,Matrix.mul_one]
    abel
  have hPM : ‖Pᴴ-M0‖ ≤ rho := by
    rw [hdiff,norm_neg]
    exact ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hPn)).trans hR
  exact (norm_sub_le_norm_sub_add_norm_sub Pᴴ M0 U).trans
    (add_le_add hPM (input_operator_error M0 U eta heta hentry))

#print axioms MatrixFrame
#print axioms MatrixFrameLegal
#print axioms matrixFrameInstruction
#print axioms matrixFrameMatrix
#print axioms matrixFrameProduct
#print axioms matrixFrameMatrix_entry
#print axioms matrixFrameMatrix_unitary
#print axioms matrixFrameProduct_foldl
#print axioms matrixFrameProduct_cons
#print axioms matrixFrameProduct_unitary
#print axioms matrixFrame_residual_certificate
end TrotterLongRangeResearch
