import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicHybridStep
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Executable live row requests and their proved ideal invariants

The record contains finite program data only, with no output/error certificate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

structure RowRotationRequest (N : ℕ) where
  probability : ℚ
  target : Fin N
  controls : List (Fin N)
  pattern : ℕ

def rowRequestCode {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (r : RowRotationRequest N) : List FiniteGateCode :=
  patternControlledCode r.probability false false label c extra flag r.target r.controls r.pattern ws

def rowRequestCost {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (r : RowRotationRequest N) : ℕ :=
  patternControlledCost r.probability false false label flag r.target r.controls r.pattern ws

noncomputable def rowRequestIdeal {N : ℕ} (c : Fin N) (ws : List (Fin N))
    (r : RowRotationRequest N) : Matrix (Reg N) (Reg N) ℂ :=
  patternIdealMatrix c r.controls r.pattern ws r.target
    (realRotation (signedRoot false (1-r.probability)) (signedRoot false r.probability))

/-- Only wire separation and clean-work capacity, not a semantic certificate. -/
def RowRequestLayout {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (r : RowRotationRequest N) : Prop :=
  (c :: extra :: r.target :: flag :: ((List.finRange q).map label ++ ws)).Nodup ∧
  (c :: (r.controls ++ ws)).Nodup ∧ r.controls.length-1 ≤ ws.length

/-- The exact ideal comparison preserves the local work frame and its
selector/extra-zero input projections, uniformly on all data and c. -/
theorem rowRequestIdeal_invariants {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (r : RowRotationRequest N) (hr : RowRequestLayout label c extra flag ws r)
    (hp : 0 ≤ r.probability) (hp1 : r.probability ≤ 1) :
    rowRequestIdeal c ws r ∈ Matrix.unitaryGroup (Reg N) ℂ ∧
    PreservesWork flag ws (rowRequestIdeal c ws r) ∧
    workMatrix flag ws (rowRequestIdeal c ws r) * workZeroProjector label flag ws =
      workZeroProjector label flag ws * workMatrix flag ws (rowRequestIdeal c ws r) ∧
    workMatrix flag ws (rowRequestIdeal c ws r) * workExtraProjector flag ws extra =
      workExtraProjector flag ws extra * workMatrix flag ws (rowRequestIdeal c ws r) := by
  obtain ⟨hd,ht,hw⟩ := hr
  have hd1 : (extra :: r.target :: flag :: ((List.finRange q).map label ++ ws)).Nodup :=
    (List.nodup_cons.mp hd).2
  have hd2 : (r.target :: flag :: ((List.finRange q).map label ++ ws)).Nodup :=
    (List.nodup_cons.mp hd1).2
  have hct : c ≠ r.target := fun he => hd.notMem (by simp [he])
  have hfc : flag ≠ c := fun he => hd.notMem (by simp [he])
  have hft : flag ≠ r.target := fun he => hd2.notMem (by simp [he])
  have htw : r.target ∉ ws := fun he => hd2.notMem (by simp [he])
  have hlc (i : Fin q) : label i ≠ c := fun he => hd.notMem (by simp [← he])
  have hlt (i : Fin q) : label i ≠ r.target := fun he => hd2.notMem (by simp [← he])
  have hec : extra ≠ c := fun he => hd.notMem (by simp [he])
  have het : extra ≠ r.target := fun he => hd1.notMem (by simp [he])
  exact ⟨patternIdealMatrix_unitary c r.target r.controls r.pattern ws ht (by omega) hct _
      (realRotation_unitary _ _ (rational_target_unit_circle r.probability hp hp1 false false)),
    patternIdealMatrix_preserves_work flag c r.target r.controls r.pattern ws ht hw hfc hft htw _,
    patternIdealFrame_commutes_selector label flag c r.target r.controls r.pattern ws
      ht hw hfc hft htw hlc hlt _,
    patternIdealFrame_commutes_extra flag c r.target extra r.controls r.pattern ws
      ht hw hfc hft htw hec het _⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
