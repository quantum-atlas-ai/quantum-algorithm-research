import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControllerStorage
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Encoded byte bounds for every phase of the actual reachable controller.
The complete static configuration is charged as data. Source/swap gates need
no address-legality premise: all their encoded fields already occur in that
configuration. Reset-X fields are charged to the actual measured-wire list.
These are value-size bounds, not configuration generation or machine clocks. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopStorage
set_option autoImplicit false

open RegisteredScanController RegisteredScanControllerStorage
namespace CB
export RegisteredScanControlBits (word natList state task tasks)
end CB
namespace CG
export RegisteredScanConfiguredGate (configBits envelope)
end CG

variable {N : ℕ}

/-- This base includes both the full static input and the original counter. -/
def budgetBits (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (n : ℕ) : ℕ :=
  1+(CG.configBits W ws V).length+(natBits n).length

theorem base_pos (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (n : ℕ) : 0 < budgetBits W ws V n := by
  dsimp [budgetBits]
  omega

/-- Encoded gate-word suffixes retain all operand bytes and the end tag. -/
theorem word_suffix_length {w W : List FiniteGateCode} (h : Suffix w W) :
    (CB.word w).length ≤ (CB.word W).length := by
  obtain ⟨pref,rfl⟩ := h
  simp only [CB.word,List.flatMap_append,List.length_append]
  omega

/-- Each natural-list encoding contains one final nil cell. -/
theorem natList_append_length (xs ys : List ℕ) :
    (CB.natList (xs++ys)).length+1=(CB.natList xs).length+(CB.natList ys).length := by
  induction xs with
  | nil =>
    simp only [List.nil_append,CB.natList,List.length_cons,List.length_nil]
    omega
  | cons x xs ih =>
    simp only [List.cons_append,CB.natList,List.length_append,List.length_cons,List.length_nil]
    omega

theorem natList_pos (xs : List ℕ) : 1 ≤ (CB.natList xs).length := by
  cases xs <;> simp [CB.natList]

theorem natList_suffix_length {xs ys : List ℕ} (h : Suffix xs ys) :
    (CB.natList xs).length ≤ (CB.natList ys).length := by
  obtain ⟨pref,rfl⟩ := h
  have hp := natList_pos pref
  have ha := natList_append_length pref xs
  omega

theorem natList_map_suffix_length {A : Type} (f : A → ℕ)
    {xs ys : List A} (h : Suffix xs ys) :
    (CB.natList (xs.map f)).length ≤ (CB.natList (ys.map f)).length := by
  obtain ⟨pref,rfl⟩ := h
  rw [List.map_append]
  exact natList_suffix_length ⟨pref.map f,rfl⟩

/-- Canonical counter fields grow monotonically in their natural value. -/
theorem field_mono {k n : ℕ} (h : k ≤ n) : (natBits k).length ≤ (natBits n).length := by
  have hb : k.bits.length ≤ n.bits.length := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
  omega

/-- The generated reset word has one tag-1 field, its wire, and end tag 5. -/
theorem word_x_length (a : ℕ) :
    (CB.word [.x a]).length=10+(natBits a).length := by
  simp [CB.word,RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
    RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
    show (natBits 1).length=3 by rfl,show (natBits 5).length=7 by rfl]
  omega

/-- A conservative uniform bound covers running, pending and finished states.
The reset-phase wire is present in the original list by `Shape.reset`'s suffix
premise; it is not obtained from an uncharged address oracle. -/
theorem shape_bound (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (n : ℕ) {s : State N}
    (hs : Shape W ws V n s) :
    1+(CG.envelope W ws V s).length ≤ 100*budgetBits W ws V n := by
  have hc := RegisteredScanConfiguredGate.configBits_length W ws V
  have hstate : (CB.state s).length ≤
      22+2*(CG.configBits W ws V).length+(natBits n).length := by
    cases hs with
    | empty =>
      simp only [CB.state,CB.tasks,List.length_append,List.length_cons,List.length_nil]
      omega
    | loop k hk =>
      have hf := field_mono hk
      simp only [CB.state,CB.tasks,CB.task,List.length_append,List.length_cons,List.length_nil]
      omega
    | source k hk w hw =>
      have hf := field_mono (Nat.le_of_lt hk)
      have hwc := word_suffix_length hw
      simp only [CB.state,CB.tasks,CB.task,List.length_append,List.length_cons,List.length_nil]
      omega
    | erase k hk u hu =>
      have hf := field_mono (Nat.le_of_lt hk)
      have huc := natList_map_suffix_length Fin.val hu
      simp only [CB.state,CB.tasks,CB.task,List.length_append,List.length_cons,List.length_nil]
      omega
    | reset k hk a u hu z hz =>
      have hf := field_mono (Nat.le_of_lt hk)
      have huc := natList_map_suffix_length Fin.val hu
      have hzc := word_suffix_length hz
      rw [word_x_length] at hzc
      simp only [List.map_cons,CB.natList,List.length_append,List.length_cons,List.length_nil] at huc
      simp only [CB.state,CB.tasks,CB.task,List.length_append,List.length_cons,List.length_nil]
      omega
    | returned k hk v hv =>
      have hf := field_mono (Nat.le_of_lt hk)
      have hvc := word_suffix_length hv
      simp only [CB.state,CB.tasks,CB.task,List.length_append,List.length_cons,List.length_nil]
      omega
    | pending k hk a u hu =>
      have hf := field_mono (Nat.le_of_lt hk)
      have huc := natList_map_suffix_length Fin.val hu
      simp only [List.map_cons,CB.natList,List.length_append,List.length_cons,List.length_nil] at huc
      simp only [CB.state,CB.tasks,CB.task,List.length_append,List.length_cons,List.length_nil]
      omega
    | finished =>
      simp only [CB.state,List.length_cons,List.length_nil]
      omega
  simp only [CG.envelope,List.length_append,budgetBits]
  omega

/-- The premise is the actual accepted advance trace, with arbitrary measured
outcomes. No density, byte-bound or quantum-output certificate is assumed. -/
theorem reachable_bound (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (n : ℕ) {steps : ℕ} {s : State N}
    (hex : Execution W ws V steps (initial n) s) :
    1+(CG.envelope W ws V s).length ≤ 100*budgetBits W ws V n :=
  shape_bound W ws V n (initial_execution_shape W ws V n hex)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopStorage
