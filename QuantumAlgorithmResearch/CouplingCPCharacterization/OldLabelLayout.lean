import QuantumAlgorithmResearch.CouplingCPCharacterization.OldLabelReset
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalPhysical
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Actual little-endian old-label records and clean graph reset frames -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

def oldLabelPattern (q : ℕ) (label : Fin q → Bool) : List (Fin 2) :=
  (List.finRange q).map (fun i => if label i then 1 else 0)

/-- Ordinary classical decoding of the saved bits, in emitter order. -/
def oldLabelDecode (history : List (Fin 2)) : ℕ :=
  (BitVec.ofBoolListLE (history.map (fun o => decide (o = 1)))).toNat

def compilerOldLabelWires (n q degree : ℕ) : List (Fin (compilerQubits n q degree)) :=
  (List.finRange q).map (compilerLabelWire n q degree)

theorem compilerOldLabelWires_nodup (n q degree : ℕ) :
    (compilerOldLabelWires n q degree).Nodup := by
  have h := (compiler_label_layout n q degree).1.of_cons
  exact (List.nodup_append.mp h).1

theorem graphEncode_oldLabelRecord (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) :
    oldLabelRecord (compilerOldLabelWires n q degree) (graphEncode n q degree x label) =
      oldLabelPattern q label := by
  simp only [oldLabelRecord, compilerOldLabelWires, List.map_map, Function.comp_def,
    labelReadWire, graphEncode_label, oldLabelPattern]

theorem oldLabelDecode_record {q N : ℕ} (label : Fin q → Fin N) (x : Reg N) :
    oldLabelDecode (oldLabelRecord ((List.finRange q).map label) x) = labelValue label x := by
  have hb (i : Fin q) : decide (labelReadWire (label i) x = 1) = x (label i) := by
    cases hx : x (label i) <;> simp [labelReadWire, hx]
  have he : (oldLabelRecord ((List.finRange q).map label) x).map (fun o => decide (o = 1)) =
      List.ofFn (fun i : Fin q => x (label i)) := by
    simp only [oldLabelRecord, List.map_map, Function.comp_def]
    simp_rw [hb]
    simp only [List.finRange, List.map_ofFn, Function.comp_def]
  exact congrArg (fun bs : List Bool => (BitVec.ofBoolListLE bs).toNat) he

def graphSiteLabel (q : ℕ) {n : ℕ} (site : Fin n) : Fin q → Bool := fun i => site.val.testBit i.val

theorem graphEncode_siteLabel_value (n q degree : ℕ) (x : SpinConfig n)
    (site : Fin n) (hq : n ≤ 2 ^ q) :
    labelValue (compilerLabelWire n q degree) (graphEncode n q degree x (graphSiteLabel q site)) = site.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < q
  · rw [← (labelValue_coordinates _ _).2 ⟨i, hi⟩, graphEncode_label]
    rfl
  · have hqi : q ≤ i := Nat.le_of_not_gt hi
    rw [Nat.testBit_lt_two_pow ((labelValue_coordinates _ _).1.trans_le
      (Nat.pow_le_pow_right (by decide) hqi)),
      Nat.testBit_lt_two_pow (site.isLt.trans_le (hq.trans (Nat.pow_le_pow_right (by decide) hqi)))]

theorem oldLabelDecode_site (n q degree : ℕ) (site : Fin n) (hq : n ≤ 2 ^ q) :
    oldLabelDecode (oldLabelPattern q (graphSiteLabel q site)) = site.val := by
  rw [← graphEncode_oldLabelRecord n q degree (fun _ => 2)]
  change oldLabelDecode (oldLabelRecord ((List.finRange q).map (compilerLabelWire n q degree)) _) = _
  rw [oldLabelDecode_record]
  exact graphEncode_siteLabel_value n q degree _ site hq

theorem oldLabelPattern_site_injective (n q degree : ℕ) (hq : n ≤ 2 ^ q) :
    Function.Injective (fun site : Fin n => oldLabelPattern q (graphSiteLabel q site)) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg oldLabelDecode h
  simpa only [oldLabelDecode_site n q degree _ hq] using hv

/-- The actual old-label addresses are all and only the cleared label region. -/
theorem graphEncode_oldLabelCleared (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) :
    labelCleared (compilerOldLabelWires n q degree) (graphEncode n q degree x label) =
      graphEncode n q degree x (fun _ => false) := by
  funext w
  by_cases hw : w ∈ compilerOldLabelWires n q degree
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [labelCleared, if_pos hw, graphEncode_label]
  · rw [labelCleared, if_neg hw]
    by_cases hs : w.val < 2 * n
    · simp only [graphEncode, dif_pos hs]
    · have hl : ¬ graphLabelStart n q degree ≤ w.val := by
        intro hl
        have hh := w.isLt
        have hi : w.val - graphLabelStart n q degree < q := by
          unfold compilerQubits at hh
          unfold graphLabelStart at *
          omega
        let i : Fin q := ⟨w.val - graphLabelStart n q degree, hi⟩
        apply hw
        apply List.mem_map.mpr
        refine ⟨i, List.mem_finRange i, ?_⟩
        apply Fin.ext
        dsimp [compilerLabelWire, i, graphLabelStart] at *
        omega
      simp [graphEncode, hs, hl]

/-- A saved old-label record resets every raw graph operator into the genuine
clean-label graph frame, after the site has acted, using only paid X gates. -/
theorem oldLabelReset_graph_operator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label : Fin q → Bool) (next : ObservedCircuit (Reg (compilerQubits n q degree)))
    (A : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    labelQuantumMap (oldLabelReset (compilerOldLabelWires n q degree) (oldLabelPattern q label) next)
      (graphEncodedOperator G q degree label label A) =
    labelQuantumMap next (graphEncodedOperator G q degree (fun _ => false) (fun _ => false) A) := by
  unfold graphEncodedOperator
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  have hu := oldLabelReset_matrixUnit (compilerOldLabelWires n q degree)
    (compilerOldLabelWires_nodup n q degree) next
    (graphEncode n q degree x.val label) (graphEncode n q degree y.val label)
    (by rw [graphEncode_oldLabelRecord, graphEncode_oldLabelRecord])
  simpa only [graphEncode_oldLabelRecord, graphEncode_oldLabelCleared] using hu

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
