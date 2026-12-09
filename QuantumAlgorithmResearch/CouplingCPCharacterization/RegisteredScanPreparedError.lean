import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPreparation
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanZero
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The same paid scan word approximates its normalized square-root leaf
target, with the explicit unit-ket fallback at zero total. No actual failure
row is discarded and no original-source access cost is inferred here. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPreparedError
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanFrontierBank
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

def initialBank (c p : ℕ) (x : Reg (bankWidth c p)) : Reg (bankWidth c p) :=
  frameBank c p 0 (Nat.zero_le p) x (fun _ => false)

noncomputable def logicalTarget (c p : ℕ) (x : Reg (bankWidth c p)) :
    Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p)) :=
  if leafTotal c p x=0 then Qatlib.Foundations.PureStateMath.Ket (false,initialBank c p x)
  else ∑ r : Fin (slots p),
    (Real.sqrt ((leafMass c p x r : ℝ)/leafTotal c p x) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (slotBit p r p,frameBank c p p (Nat.le_refl p) x (fun k => slotBit p r k.val))

theorem tree_column (c p : ℕ) (x : Reg (bankWidth c p)) :
    RegisteredScanDepth.treeIdeal c p *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,initialBank c p x)=logicalTarget c p x := by
  by_cases hT : leafTotal c p x=0
  · have htotal : leafTotal c p (initialBank c p x)=0 := by
      simpa only [initialBank,frameBank_leafTotal] using hT
    have hx (k : Fin p) : initialBank c p x (prefixSlot c p k)=false :=
      frameBank_future_false c p 0 (Nat.zero_le p) x (fun _ => false) k (Nat.zero_le _)
    simpa only [logicalTarget,if_pos hT] using
      RegisteredScanZero.treeIdeal_zero c p (initialBank c p x) htotal hx
  · simpa only [logicalTarget,if_neg hT,initialBank] using
      RegisteredScanPreparation.prepared_column c p x (by omega)

private theorem gram_mul {I : Type} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hX : X.conjTranspose*X=1) (hY : Y.conjTranspose*Y=1) :
    (X*Y).conjTranspose*(X*Y)=1 := by
  calc
    _ = Y.conjTranspose*(X.conjTranspose*X)*Y := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [hX,Matrix.mul_one,hY]

theorem idealFrom_gram (c p : ℕ) (js : List (Fin p))
    (V : Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ)
    (hV : V.conjTranspose*V=1) :
    (RegisteredScanDepth.idealFrom c p V js).conjTranspose*
      RegisteredScanDepth.idealFrom c p V js=1 := by
  induction js generalizing V with
  | nil => exact hV
  | cons i js ih =>
    apply ih
    apply gram_mul _ _ _ hV
    exact gram_mul _ _
      (Matrix.mem_unitaryGroup_iff'.mp (RegisteredScanIdeal.rotation_unitary c p i.succ))
      (RegisteredScanTransfer.actionMatrix_gram c p i)

theorem treeIdeal_gram (c p : ℕ) :
    (RegisteredScanDepth.treeIdeal c p).conjTranspose*RegisteredScanDepth.treeIdeal c p=1 :=
  idealFrom_gram c p (List.finRange p) (RegisteredScanIdeal.rotation c p 0)
    (Matrix.mem_unitaryGroup_iff'.mp (RegisteredScanIdeal.rotation_unitary c p 0))

theorem target_normalized (c p : ℕ) (x : Reg (bankWidth c p)) :
    Qatlib.Foundations.PureStateMath.Normalized (logicalTarget c p x) := by
  apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
  rw [← tree_column c p x,isometry_mulVec_norm (treeIdeal_gram c p)]
  exact (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)

theorem physical_target_normalized (c p b : ℕ) (hb : 0<b) (x : Reg (bankWidth c p)) :
    Qatlib.Foundations.PureStateMath.Normalized (RegisteredScanLayer.allInputs c p b hb *ᵥ logicalTarget c p x) := by
  apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
  rw [isometry_mulVec_norm (RegisteredScanLayer.allInputs_gram c p b hb)]
  exact (normalized_iff_norm_toEuclidean_fromVec _).mp (target_normalized c p x)

theorem vector_error (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p))) :
    ‖toEuclidean_fromVec
      (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (RegisteredScanDepth.treeWord c p b hb) *ᵥ
        (RegisteredScanLayer.allInputs c p b hb *ᵥ ψ)-
        RegisteredScanLayer.allInputs c p b hb *ᵥ (RegisteredScanDepth.treeIdeal c p *ᵥ ψ))‖≤
      (12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  have h := (l2_norm_mulVec_fromVec_le
    (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (RegisteredScanDepth.treeWord c p b hb)*
      RegisteredScanLayer.allInputs c p b hb-
      RegisteredScanLayer.allInputs c p b hb*RegisteredScanDepth.treeIdeal c p) ψ).trans
    (mul_le_mul_of_nonneg_right (RegisteredScanDepth.tree_error c p b hb hb2) (norm_nonneg _))
  simpa only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] using h

/-- A normalized mathematical target, every physical failure row, and the
same actual emitted word. The initial leaf bank is supplied explicitly. -/
theorem prepared_error (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b) (x : Reg (bankWidth c p)) :
    ‖toEuclidean_fromVec
      (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb) (RegisteredScanDepth.treeWord c p b hb) *ᵥ
        (RegisteredScanLayer.allInputs c p b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,initialBank c p x))-
        RegisteredScanLayer.allInputs c p b hb *ᵥ logicalTarget c p x)‖≤
      12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  have h := vector_error c p b hb hb2 (Qatlib.Foundations.PureStateMath.Ket (false,initialBank c p x))
  rw [tree_column c p x,
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _),mul_one] at h
  exact h

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPreparedError
