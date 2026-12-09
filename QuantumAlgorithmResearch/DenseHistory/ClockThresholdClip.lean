import QuantumAlgorithmResearch.DenseHistory.ClockThresholdData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact endpoint clipping and LSB-to-MSB transport in the emitted graph.
The overflow bit is strictly below the magnitude width; it is never the sign bit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

private theorem lsb_injective (W : ℕ) : Function.Injective (booleanWordLSBValue W) := by
  intro a b h
  have hf := (bitVecEquiv W).injective (Fin.ext h)
  funext j
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev j)

private theorem true_word_value (bits : ℕ) :
    ((bitVecEquiv bits) (fun _ => true)).val = 2^bits-1 := by
  have hs (b : ℕ) : (∑ j : Fin b, (2:ℕ)^j.val)+1 = 2^b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ]
      rw [← Finset.sum_mul]
      omega
  have he : booleanWordLSBValue bits (fun _ => true)+1 = 2^bits := by
    simpa only [boolean_word_lsb_value,ite_true,one_mul] using hs bits
  change booleanWordLSBValue bits (fun _ => true) = _
  omega

/-- XOR with the overflow bit clips 2^bits to 2^bits-1 and retains every smaller value. -/
theorem clock_clip_word_value (U bits : ℕ) (hb : bits < U) (a : Reg U)
    (ha : booleanWordLSBValue U a ≤ 2^bits) :
    (bitVecEquiv bits (fun j => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩ ^^
      a ⟨bits,hb⟩)).val = min (2^bits-1) (booleanWordLSBValue U a) := by
  let A := booleanWordLSBValue U a
  by_cases hlt : A < 2^bits
  · have hbit : a ⟨bits,hb⟩ = false := by
      by_contra h
      have ht : a ⟨bits,hb⟩ = true := Bool.eq_true_of_not_eq_false h
      have hs := Finset.single_le_sum (f := fun j : Fin U => (if a j then 1 else 0)*(2:ℕ)^j.val)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ (⟨bits,hb⟩ : Fin U))
      have hle : 2^bits ≤ A := by simpa only [ht,ite_true,one_mul,← boolean_word_lsb_value] using hs
      omega
    simp only [hbit,Bool.xor_false]
    rw [min_eq_right (show A ≤ 2^bits-1 by omega)]
    have he := boolean_word_low_value U bits hb.le a
    rw [Nat.mod_eq_of_lt hlt] at he
    exact he
  · have heq : A = 2^bits := by omega
    let hot : Reg U := fun j => decide (j = (⟨bits,hb⟩ : Fin U))
    have hhot : booleanWordLSBValue U hot = 2^bits := by
      simp [hot,boolean_word_lsb_value]
    have hw : a = hot := lsb_injective U (heq.trans hhot.symm)
    have hout : (fun j : Fin bits => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩ ^^
        a ⟨bits,hb⟩) = fun _ => true := by
      funext j
      have hj : (⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩ : Fin U) ≠ ⟨bits,hb⟩ := by
        intro h
        have hc := congrArg Fin.val h
        change (Fin.rev j).val = bits at hc
        have := (Fin.rev j).isLt
        omega
      simp only [hw,hot,hj,decide_false,Bool.false_xor,decide_true]
    rw [hout,true_word_value,show booleanWordLSBValue U a = 2^bits from heq,min_eq_left (by omega)]

private theorem clip_prefix_old {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ)
    (hb : bits < U) (i : ℕ) (hi : i ≤ bits) (x : Reg n) (j : Fin (n+p.nodes)) :
    booleanDAGValue (clockThresholdClipPrefix p bits hb i hi) x
      (Fin.castLE (by omega) j) = booleanDAGValue p.graph x j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change booleanDAGValue ((clockThresholdClipPrefix p bits hb i (by omega)).snoc _) x
      (Fin.castSucc (Fin.castLE (by change n+p.nodes ≤ n+(p.nodes+i); omega) j)) = _
    simp only [booleanDAGValue,Fin.lastCases_castSucc]
    exact ih (by omega)

private theorem clip_prefix_new {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ)
    (hb : bits < U) (i : ℕ) (hi : i ≤ bits) (x : Reg n) (j : ℕ) (hj : j < i) :
    booleanDAGValue (clockThresholdClipPrefix p bits hb i hi) x ⟨n+p.nodes+j,by omega⟩ =
      (booleanDAGValue p.graph x (p.output ⟨bits-1-j,by omega⟩) ^^
        booleanDAGValue p.graph x (p.output ⟨bits,by omega⟩)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : j = i
    · subst j
      have hlast : (⟨n+p.nodes+i,by omega⟩ : Fin (n+(p.nodes+(i+1)))) =
          Fin.last (n+(p.nodes+i)) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hlast]
      change booleanDAGValue ((clockThresholdClipPrefix p bits hb i (by omega)).snoc _) x
        (Fin.last (n+(p.nodes+i))) = _
      simp only [booleanDAGValue]
      refine (Fin.lastCases_last (n := n+(p.nodes+i)) (motive := fun _ => Bool)
        (last := _) (cast := _)).trans ?_
      simp only [booleanNodeValue,clip_prefix_old]
    · change booleanDAGValue ((clockThresholdClipPrefix p bits hb i (by omega)).snoc _) x
        (Fin.castSucc ⟨n+p.nodes+j,by change n+p.nodes+j < n+(p.nodes+i); omega⟩) = _
      simp only [booleanDAGValue,Fin.lastCases_castSucc]
      exact ih (by omega) (by omega)

theorem clock_threshold_clip_word {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ)
    (hb : bits < U) (x : Reg n) (j : Fin bits) :
    booleanDAGValue (clockThresholdClip p bits hb).graph x ((clockThresholdClip p bits hb).output j) =
      (booleanDAGValue p.graph x (p.output ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩) ^^
        booleanDAGValue p.graph x (p.output ⟨bits,by omega⟩)) := by
  have he : bits-1-j.val = bits-(j.val+1) := by omega
  simpa only [clockThresholdClip,Fin.val_rev,he] using clip_prefix_new p bits hb bits (le_refl bits) x j.val j.isLt

theorem clock_threshold_clip_zero {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ)
    (hb : bits < U) (x : Reg n) :
    booleanDAGValue (clockThresholdClip p bits hb).graph x (clockThresholdClip p bits hb).zero =
      booleanDAGValue p.graph x p.zero := clip_prefix_old p bits hb bits (le_refl bits) x p.zero

/-- The magnitude carrier, including its real overflow bit, supplies the MSB comparison word. -/
theorem clock_threshold_clip_value {n U : ℕ} (p : BooleanDAGWord n (U+1)) (bits : ℕ)
    (hb : bits < U) (x : Reg n)
    (ha : booleanWordLSBValue U (fun j => booleanDAGValue p.graph x (p.output j.castSucc)) ≤ 2^bits) :
    (bitVecEquiv bits (fun j => booleanDAGValue (clockThresholdClip p bits hb).graph x
      ((clockThresholdClip p bits hb).output j))).val =
        min (2^bits-1) (booleanWordLSBValue U (fun j => booleanDAGValue p.graph x (p.output j.castSucc))) := by
  simp only [clock_threshold_clip_word]
  exact clock_clip_word_value U bits hb (fun j => booleanDAGValue p.graph x (p.output j.castSucc)) ha

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
