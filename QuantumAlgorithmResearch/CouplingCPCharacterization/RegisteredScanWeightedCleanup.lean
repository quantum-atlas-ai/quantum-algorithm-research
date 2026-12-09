import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPartialCleanup
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanWeightedSource
import QuantumAlgorithmResearch.CouplingCPCharacterization.WeightedGrandFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab

/-! Original weighted-complete source semantics for the same count/scan,
paid count adjoint and actual copy/scanner word. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanWeightedCleanup
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanSourceBank RegisteredScanCleanupLayout GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
  RegisteredScanSourceBank.leafArray

private theorem stateColumns_ket (m n : ℕ) (a : Fin n) :
    CountTree.stateColumns m n *ᵥ Qatlib.Foundations.PureStateMath.Ket a=Qatlib.Foundations.PureStateMath.Ket (bits m a.val) := by
  funext v
  simp [CountTree.stateColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

variable {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (hMatch : MatchesLookup G P.lookup image pre)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
local notation "g" => leafArray κ pre prob ratio k hB hcap
local notation "D" => (GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio : GrandNumericalFields n κ)

include hMatch in
private theorem normalized_slot_ratio (a : Fin n) (i : Fin κ × Fin (2^J)) :
    LookupGrandWeights.normalizedSlot P.lookup D (2^k) a i=
      (LookupGrandWeights.slotCount P.lookup D (2^k) a i : ℝ)/
        leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (bits m a.val)) := by
  unfold LookupGrandWeights.normalizedSlot
  dsimp only
  rw [← Finset.sum_div,← Nat.cast_sum]
  rw [← RegisteredScanWeightedSource.total_bank_count G P pre prob ratio
    hMatch.pre_flag hMatch.pre_raw k hB hcap hMatch.seed_capacity a]
  exact div_div_div_cancel_right₀ (by positivity : ((2^k : ℕ) : ℝ)≠0) _ _

private theorem before_coefficients (b : ℕ) (hb : 0 < b)
    (coeff : Fin n → (Fin κ × Fin (2^J)) → ℂ) (a : Fin n) :
    (GrandDAGWord.before (n:=n) (κ:=κ) image pre
      (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*
        FiniteWeights.columnFrame coeff) *ᵥ Qatlib.Foundations.PureStateMath.Ket a=
      ∑ i : Fin κ × Fin (2^J), coeff a i •
        Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre
          (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a i) := by
  funext v
  simp only [Matrix.mulVec,Matrix.mul_apply,dotProduct,Qatlib.Foundations.PureStateMath.Ket,FiniteWeights.columnFrame,
    GrandDAGWord.before,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp [mul_ite,eq_comm]

section Primitive
variable (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2)
variable (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
variable (hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
variable (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
include hMatch hp hd hC0 hep her hC hpe hre hsmall

/-- The finite ideal anchor of the actual count/scan program is exactly the
same cleanup input frame with its computed finite coefficients. No actual
output is assumed clean, and padded slots disappear only by proved zero. -/
theorem finite_frame (b : ℕ) (hb : 0 < b) :
    CountTree.Cleanup.appendZero (RegisteredScanCountFrame.width g b hb)
        (Fresh m pre.nodes (block image pre).nodes)*
      RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns m n=
      GrandDAGWord.before (n:=n) (κ:=κ) image pre
        (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*
        FiniteWeights.columnFrame (fun a i =>
          (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D (2^k) a i) : ℂ)) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro a
  rw [before_coefficients]
  have hs := RegisteredScanWeightedSource.normalized_source_column G π P pre prob ratio
    hMatch.pre_flag hMatch.pre_raw hMatch.seed_capacity k hB hcap hp hd C ep er
    hC0 hep her hC hpe hre hsmall b hb a
  dsimp only at hs
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,stateColumns_ket,hs.2]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,CountTree.Cleanup.append_zero_ket]
  change (∑ q : GrandDAGCounts.Position R J,
      (Real.sqrt ((RegisteredScanWeightedSource.encodedCount P.lookup prob ratio k a q : ℝ)/
        leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (bits m a.val))) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (extendedPack g b hb pre.nodes (block image pre).nodes (bits m a.val)
        (fun i => slotBit p (leafIndex hcap q) i.val) (slotBit p (leafIndex hcap q) p)))=_
  simp_rw [extendedPack_state]
  have he (q : GrandDAGCounts.Position R J) :
      (Real.sqrt ((RegisteredScanWeightedSource.encodedCount P.lookup prob ratio k a q : ℝ)/
        leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (bits m a.val))) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state (wires g b hb hcap pre.nodes (block image pre).nodes)
          (fun _ => false) (bits m a.val) (bits J q.2.val) (bits R q.1.val) (fun _ => false))=
      if hr : q.1.val < κ then
        (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D (2^k) a (⟨q.1.val,hr⟩,q.2)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre
            (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a (⟨q.1.val,hr⟩,q.2))
      else 0 := by
    by_cases hr : q.1.val < κ
    · rw [dif_pos hr,normalized_slot_ratio G P image pre hMatch prob ratio k hB hcap]
      simp only [RegisteredScanWeightedSource.encodedCount,dif_pos hr]
      rfl
    · simp [RegisteredScanWeightedSource.encodedCount,hr]
  simp_rw [he]
  exact CountTree.Cleanup.padded_sum_generic
    (V:=Qatlib.Foundations.PureStateMath.QState (Reg (Width g b hb pre.nodes (block image pre).nodes)))
    (2^R) κ (2^J) hMatch.seed_capacity
    (fun i => (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D (2^k) a i) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.beforeBasis image pre
        (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) a i))

/-- The full actual source word approximates the original source Kraus
isometry on every finite source/reference input and every physical output
row. Count/RR failure garbage remains inside the same norm estimate. -/
theorem original_reference {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) :
    let L := Width g b hb pre.nodes (block image pre).nodes
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    ‖((finiteCodeWordMatrix L (RegisteredScanPartialCleanup.word g image pre b hb hcap)*
        (RegisteredScanPartialCleanup.inputColumns g image pre b hb*CountTree.stateColumns m n)-
      GrandDAGWord.after (n:=n) (κ:=κ) image pre e (fun _ => false)*grandKrausStack G π) ⊗ₖ
        (1 : Matrix Ref Ref ℂ))‖ ≤
      12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))) := by
  dsimp only
  let Cmat := finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes)
    (GrandDAGWord.code image pre (wires g b hb hcap pre.nodes (block image pre).nodes))
  let A := CountTree.Cleanup.appendZero (RegisteredScanCountFrame.width g b hb)
    (Fresh m pre.nodes (block image pre).nodes)
  let W := FiniteWeights.columnFrame (fun (a : Fin n) (i : Fin κ × Fin (2^J)) =>
    (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D (2^k) a i) : ℂ))
  let F := RegisteredScanPartialCleanup.finiteOutput g image pre b hb hcap*CountTree.stateColumns m n
  let V := GrandDAGWord.after (n:=n) (κ:=κ) image pre
    (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*grandKrausStack G π
  have heq : F=Cmat*(GrandDAGWord.before (n:=n) (κ:=κ) image pre
      (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*W) := by
    calc
      F=Cmat*(A*RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns m n) := by
        simp only [F,Cmat,A,RegisteredScanPartialCleanup.finiteOutput,Matrix.mul_assoc]
      _=Cmat*(GrandDAGWord.before (n:=n) (κ:=κ) image pre
          (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false)*W) := by
        rw [finite_frame G π P image pre hMatch prob ratio k hB hcap hp hd C ep er
          hC0 hep her hC hpe hre hsmall b hb]
  have hc : ‖(F-V) ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ ≤
      Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))) := by
    rw [heq]
    simpa only [Cmat,V,W,Matrix.mul_assoc] using
      (WeightedGrandFrame.cleanup_reference_error image pre G π P hMatch
        (wires g b hb hcap pre.nodes (block image pre).nodes) (fun _ => false) D hp hd
        C ep er hC0 hep her hC hpe hre (2^k) (by positivity) hsmall (Ref:=Ref))
  have ht := RegisteredScanPartialCleanup.encoded_reference_error (Ref:=Ref) g image pre n b
    hMatch.state_capacity hb hb2 hcap
  have hsplit :
      ((finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes)
          (RegisteredScanPartialCleanup.word g image pre b hb hcap)*
          (RegisteredScanPartialCleanup.inputColumns g image pre b hb*CountTree.stateColumns m n)-V) ⊗ₖ
            (1 : Matrix Ref Ref ℂ))=
      ((finiteCodeWordMatrix (Width g b hb pre.nodes (block image pre).nodes)
          (RegisteredScanPartialCleanup.word g image pre b hb hcap)*
          (RegisteredScanPartialCleanup.inputColumns g image pre b hb*CountTree.stateColumns m n)-F) ⊗ₖ
            (1 : Matrix Ref Ref ℂ))+(F-V) ⊗ₖ (1 : Matrix Ref Ref ℂ) := by
    ext ⟨z,r⟩ ⟨a,s⟩
    simp only [Matrix.kronecker_apply,Matrix.sub_apply,Matrix.add_apply]
    ring
  change ‖(_-V) ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add ht hc)

end Primitive
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanWeightedCleanup
