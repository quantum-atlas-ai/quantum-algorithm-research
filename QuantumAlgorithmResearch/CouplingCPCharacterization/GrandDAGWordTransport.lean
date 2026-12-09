import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Primitive count error through the same actual copy/scanner word and its
derived physical embeddings, with arbitrary raw finite references. This still
starts at the coefficient frame, not the actual weight-tree output. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
namespace GrandDAGWord
variable {n κ b J R L : ℕ} {S : CouplingSource (Fin n)}
variable (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)

noncomputable def inputImage (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) : Matrix (Reg L) (Fin n × (Fin κ × Fin (2^J))) ℂ :=
  finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg

theorem inputImage_gram (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    (inputImage (n:=n) (κ:=κ) image pre e bg).conjTranspose*inputImage (n:=n) (κ:=κ) image pre e bg=1 := by
  have hU : (finiteCodeWordMatrix L (code image pre e)).conjTranspose*
      finiteCodeWordMatrix L (code image pre e)=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (unitary image pre e)
  rw [inputImage, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (finiteCodeWordMatrix L (code image pre e)).conjTranspose,
    hU, Matrix.one_mul]
  exact before_gram image pre e bg hN hκ

variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G (2^J))
variable (h : Matches G P image pre)
include h

/-- Error to the original source stack after the SAME actual physical word.
No finite-output TP/normalization certificate or quantum action is an input.
The coefficient accuracy is derived from primitive probability/ratio accuracy. -/
theorem raw_reference (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hscale : 0 < scale)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1)
    (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let M := inputImage (n:=n) (κ:=κ) image pre e bg
    let W := (M*finiteGrandFrame G P D scale) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
    let V := (after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)))*Matrix.traceNorm X := by
  classical
  dsimp only
  let M := inputImage (n:=n) (κ:=κ) image pre e bg
  let W0 := finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  let V0 := originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  let T := M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  have hM := inputImage_gram image pre e bg h.state_capacity h.seed_capacity
  have hT : T.conjTranspose*T=1 := by
    dsimp [T]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hM, Matrix.one_mul, Matrix.one_kronecker_one]
  have hleft : (M*finiteGrandFrame G P D scale) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)=T*W0 := by
    dsimp [T,W0]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hright : (after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ)=T*V0 := by
    rw [← original_frame image pre G P h π e bg]
    dsimp [T,V0,M,inputImage]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [hleft,hright]
  have heq : T*W0*X*(T*W0).conjTranspose-T*V0*X*(T*V0).conjTranspose =
      T*(W0*X*W0.conjTranspose-V0*X*V0.conjTranspose)*T.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [heq]
  have htrace : Matrix.traceNorm
      (T*(W0*X*W0.conjTranspose-V0*X*V0.conjTranspose)*T.conjTranspose) =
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
end GrandDAGWord
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
