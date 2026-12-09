import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicScheduleHybrid
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual reverse-row request list becomes a paid physical word

Wire layout premises are explicit. Probabilities, word, ideal comparison,
precision and fees are computed from the same original rational P and pi.
The ideal product is not yet identified with a row-preparation isometry.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

def reverseRowRequests {n N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (old : List (Fin N)) (output : ℕ → Fin N) : List (RowRotationRequest N) :=
  (reversePrefixSchedule P π).map (fun (a,bit,pref,p) =>
    ⟨p, output bit, old ++ ((List.range (rowAddressBits n)).drop (bit+1)).map output,
      rowPrefixPattern a.val pref (rowAddressBits n)⟩)

def reverseRowCode {n q N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (old : List (Fin N)) (output : ℕ → Fin N) (label : Fin q → Fin N)
    (c extra flag : Fin N) (ws : List (Fin N)) : List FiniteGateCode :=
  rowScheduleCode label c extra flag ws (reverseRowRequests P π old output)

theorem reverseRowRequests_length_le {n N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (old : List (Fin N)) (output : ℕ → Fin N) :
    (reverseRowRequests P π old output).length ≤ rowRotationSlots n := by
  simpa only [reverseRowRequests, List.length_map] using reversePrefixSchedule_length_le P π

theorem reverseRowRequests_controls_le {n N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (old : List (Fin N)) (output : ℕ → Fin N) (ho : old.length ≤ rowAddressBits n)
    (r : RowRotationRequest N) (hr : r ∈ reverseRowRequests P π old output) :
    r.controls.length ≤ 2*rowAddressBits n := by
  obtain ⟨⟨a,bit,pref,p⟩,_,rfl⟩ := List.mem_map.mp hr
  simp only [List.length_append, List.length_map, List.length_drop, List.length_range]
  omega

/-- Actual source probabilities are derived; only physical wire separation
and the shared-work allocation remain layout premises. -/
theorem reverseRowRequests_valid {n q N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (old : List (Fin N)) (output : ℕ → Fin N) (label : Fin q → Fin N)
    (c extra flag : Fin N) (ws : List (Fin N))
    (hl : ∀ r ∈ reverseRowRequests P π old output, RowRequestLayout label c extra flag ws r) :
    RowScheduleValid label c extra flag ws (reverseRowRequests P π old output) := by
  intro r hr
  have h := hl r hr
  obtain ⟨⟨a,bit,pref,p⟩,hm,rfl⟩ := List.mem_map.mp hr
  have hp := reversePrefixSchedule_request P π hP hπ a bit pref p hm
  exact ⟨hp.2.2.1,hp.2.2.2,h⟩

/-- The full actual word approximates the explicitly ordered ideal product,
including all physical failure outputs and any finite reference. This does
not claim that the ideal product already has the intended row amplitudes. -/
theorem reverseRow_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {n N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x) (precision : ℕ)
    (label : Fin (rowSelectorBits n precision) → Fin N) (hinj : Function.Injective label)
    (old : List (Fin N)) (output : ℕ → Fin N) (c extra flag : Fin N) (ws : List (Fin N))
    (hw : rowSelectorBits n precision-1 ≤ ws.length)
    (hl : ∀ r ∈ reverseRowRequests P π old output, RowRequestLayout label c extra flag ws r) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N (reverseRowCode P π old output label c extra flag ws) -
      rowScheduleIdeal c ws (reverseRowRequests P π old output)) * workZeroProjector label flag ws *
      workExtraProjector flag ws extra) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) := by
  have hv := reverseRowRequests_valid P π hP hπ old output label c extra flag ws hl
  have hs := rowSchedule_physical_reference_error (R := R)
    (show 2 ≤ rowSelectorBits n precision by unfold rowSelectorBits; omega)
    label hinj c extra flag ws (reverseRowRequests P π old output) hw hv
  refine hs.trans (le_trans ?_ (row_slot_error_budget n precision))
  have hc : ((reverseRowRequests P π old output).length : ℝ) ≤ (rowRotationSlots n : ℝ) := by
    exact_mod_cast reverseRowRequests_length_le P π old output
  have hd : 0 ≤ (12 / ((2^(rowSelectorBits n precision) : ℕ) : ℝ)) := by positivity
  have h := mul_le_mul_of_nonneg_right hc hd
  convert h using 1
  ring

theorem reverseRowCode_gate_bound {n q N : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (old : List (Fin N)) (output : ℕ → Fin N) (label : Fin q → Fin N)
    (c extra flag : Fin N) (ws : List (Fin N)) (ho : old.length ≤ rowAddressBits n)
    (hw : q-1 ≤ ws.length)
    (ht : ∀ r ∈ reverseRowRequests P π old output, r.controls.length-2 ≤ ws.length) :
    GateCount (finiteCodeCircuit N (reverseRowCode P π old output label c extra flag ws)) =
      rowScheduleCost label flag ws (reverseRowRequests P π old output) ∧
    rowScheduleCost label flag ws (reverseRowRequests P π old output) ≤ rowRotationSlots n *
      (2*(32*(2*rowAddressBits n)+1)+17*(36*q*(32*q+1)+134*q+186)) := by
  constructor
  · rw [(finiteCodeCircuit_counts N _).2, reverseRowCode,
      rowScheduleCode_length label c extra flag ws _ ht]
  · exact (rowScheduleCost_le label c extra flag ws _ (2*rowAddressBits n) hw
      (reverseRowRequests_controls_le P π old output ho)).trans
        (Nat.mul_le_mul_right _ (reverseRowRequests_length_le P π old output))

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
