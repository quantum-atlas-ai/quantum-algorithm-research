import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupPhysical
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Same-source decoding and full physical-coordinate raw/reference transport
through the constructed cleanup. Actual Boolean/rotation word identification
and observed-discard execution are not assertions of this module. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

noncomputable def grandDecodedOriginalFrame (b J R : ℕ) : Matrix (Fin n × Fin κ) (Fin n) ℂ :=
  (grandAfterEmbedding (n:=n) (κ:=κ) b J R).conjTranspose*
    (grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
      originalGrandFrame G π P)

theorem grandDecodedOriginalFrame_eq (b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    grandDecodedOriginalFrame G π P b J R = grandKrausStack G π := by
  rw [grandDecodedOriginalFrame, grand_cleanup_original_matrix G π P b J R hN hκ hs,
    ← Matrix.mul_assoc, grandAfterEmbedding_isometry b J R hN hκ, Matrix.one_mul]

/-- The decoded output of the constructed cleanup, not an independently supplied
Kraus frame, is a dilation of the original weightedMap on every raw reference. -/
theorem grand_decoded_original_stinespring (b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation (weightedMap S π) κ
      (grandDecodedOriginalFrame G π P b J R) := by
  rw [grandDecodedOriginalFrame_eq G π P b J R hN hκ hs]
  exact grandOriginalClean_stinespring G π P

noncomputable def grandCleanupInputImage (b J R O L : ℕ) (background : Reg L) :
    Matrix (Reg L) (Fin n × (Fin κ × Fin s)) ℂ :=
  grandPhysicalEmbedding b J R O L background*grandCleanupMatrix G P b J R*
    grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R

noncomputable def grandCleanupOutputImage (b J R O L : ℕ) (background : Reg L) :
    Matrix (Reg L) (Fin n × Fin κ) ℂ :=
  grandPhysicalEmbedding b J R O L background*grandAfterEmbedding (n:=n) (κ:=κ) b J R

theorem grandCleanupInputImage_isometry (b J R O L : ℕ) (background : Reg L)
    (hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    (grandCleanupInputImage G P b J R O L background).conjTranspose*
      grandCleanupInputImage G P b J R O L background = 1 := by
  have hU : (grandCleanupMatrix G P b J R).conjTranspose*grandCleanupMatrix G P b J R = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (grandCleanupMatrix_unitary G P b J R)
  have hE := grandPhysicalEmbedding_isometry b J R O L hO hL background
  have hB := grandBeforeEmbedding_isometry b J R hN hκ hs
  dsimp [grandCleanupInputImage]
  calc
    _ = (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R).conjTranspose*
        (grandCleanupMatrix G P b J R).conjTranspose*
        ((grandPhysicalEmbedding b J R O L background).conjTranspose*
          grandPhysicalEmbedding b J R O L background)*
        grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [hE, Matrix.mul_one]
      simpa only [Matrix.mul_assoc] using congrArg
        (fun T => (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R).conjTranspose*T*
          grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R) hU |>.trans (by simpa using hB)

theorem grandCleanupInputImage_original (b J R O L : ℕ) (background : Reg L)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    grandCleanupInputImage G P b J R O L background*originalGrandFrame G π P =
      grandCleanupOutputImage (n:=n) (κ:=κ) b J R O L background*grandKrausStack G π := by
  dsimp only [grandCleanupInputImage, grandCleanupOutputImage]
  calc
    _ = grandPhysicalEmbedding b J R O L background*
        (grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
          originalGrandFrame G π P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [grand_cleanup_original_matrix G π P b J R hN hκ hs, Matrix.mul_assoc]

/-- Primitive-access coefficient error transported through derived bit embeddings
and the constructed cleanup. The target is now the same-source Kraus stack,
with old/rank zero, arbitrary outside background and arbitrary raw reference X. -/
theorem grand_cleanup_physical_raw_reference
    (b J R O L : ℕ) (background : Reg L) (hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hscale : 0 < scale)
    (hsmall : ((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1)
    (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let M := grandCleanupInputImage G P b J R O L background
    let A := grandCleanupOutputImage (n:=n) (κ:=κ) b J R O L background
    let W := (M*finiteGrandFrame G P D scale) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
    let V := (A*grandKrausStack G π) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)))*Matrix.traceNorm X := by
  classical
  dsimp only
  let M := grandCleanupInputImage G P b J R O L background
  let W0 := finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  let V0 := originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  let T := M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  have hM := grandCleanupInputImage_isometry G P b J R O L background hO hL hN hκ hs
  have hT : T.conjTranspose*T = 1 := by
    dsimp [T]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hM, Matrix.one_mul, Matrix.one_kronecker_one]
  have hleft : (M*finiteGrandFrame G P D scale) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) = T*W0 := by
    dsimp [T,W0]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hright : (grandCleanupOutputImage (n:=n) (κ:=κ) b J R O L background*grandKrausStack G π)
      ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) = T*V0 := by
    rw [← grandCleanupInputImage_original G π P b J R O L background hN hκ hs]
    dsimp [T,V0,M]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hleft, hright]
  have heq : T*W0*X*(T*W0).conjTranspose-T*V0*X*(T*V0).conjTranspose =
      T*(W0*X*W0.conjTranspose-V0*X*V0.conjTranspose)*T.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [heq]
  have htrace : Matrix.traceNorm (T*(W0*X*W0.conjTranspose-V0*X*V0.conjTranspose)*T.conjTranspose) =
      Matrix.traceNorm (W0*X*W0.conjTranspose-V0*X*V0.conjTranspose) := by
    rw [Matrix.traceNorm_isometry_right (u:=T) (by
      unfold Matrix.Isometry
      convert hT using 1
      ext i j
      simp [Matrix.one_apply])]
    exact Matrix.traceNorm_isometry_left (u:=T) (by
      unfold Matrix.Isometry
      convert hT using 1
      ext i j
      simp [Matrix.one_apply])
  rw [htrace]
  exact grand_primitive_raw_reference G π P D hp hd C ep er hC0 hep her hC hpe hre
    scale hscale hsmall q X
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
