import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeLayout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Positive literal resources and exact clean-extra restoration -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

theorem nativeControlledGate_legal {N : ℕ} (c extra : Fin N) (g : NativeGate N)
    (hd : (c :: extra :: nativeWires g).Nodup) :
    finiteWordLegal N (nativeControlledGate c extra g) = true := by
  cases g with
  | h t =>
    simp [nativeWires] at hd
    exact controlledHCode_legal N c t hd.1.2
  | x t | z t | cx a t | cz a t | ccx a b t =>
    all_goals simp_all [nativeWires, nativeControlledGate, controlledCCXCode, czCode,
      toffoliCode, finiteWordLegal, finiteCodeLegal, Fin.val_inj]
    all_goals tauto

theorem nativeControl_legal {N : ℕ} (c extra : Fin N) (word : List (NativeGate N))
    (hd : NativeAdmissible c extra word) : finiteWordLegal N (nativeControl c extra word) = true := by
  simp only [nativeControl, finiteWordLegal, List.all_flatMap, List.all_eq_true]
  intro g hg
  simpa [finiteWordLegal, List.all_eq_true] using nativeControlledGate_legal c extra g (hd g hg)

theorem nativeControlCost_le {N : ℕ} (g : NativeGate N) :
    nativeControlCost g ≤ 17 * (nativeGateCode g).length := by
  cases g <;> norm_num [nativeControlCost, nativeGateCode, zCode, czCode, toffoliCode]

/-- The factor is per literal body gate, not per native instruction. -/
theorem nativeControl_length_le {N : ℕ} (c extra : Fin N) (word : List (NativeGate N)) :
    (nativeControl c extra word).length ≤ 17 * (nativeLower word).length := by
  induction word with
  | nil => simp [nativeControl]
  | cons g word ih =>
    simp only [nativeControl, List.flatMap_cons, List.length_append] at ih ⊢
    rw [nativeLower_cons, List.length_append, nativeControlledGate_length]
    have h := nativeControlCost_le g
    change _ ≤ 17 * (nativeLower word).length at ih
    omega

theorem nativeLower_preservesBit {N : ℕ} (word : List (NativeGate N)) (w : Fin N)
    (h : ∀ g ∈ word, (nativeWires g).Nodup ∧ w ∉ nativeWires g) :
    PreservesBit w (finiteCodeWordMatrix N (nativeLower word)) := by
  induction word with
  | nil =>
    intro x y hxy
    have hy : y ≠ x := fun he => hxy (congrFun he w)
    change (1 : Matrix (Reg N) (Reg N) ℂ) y x = 0
    simp [hy]
  | cons g word ih =>
    rw [nativeLower_cons, finiteWordMatrix_append]
    exact preservesBit_mul w _ _ (ih (fun a ha => h a (by simp [ha])))
      (nativeGate_preservesBit g (h g (by simp)).1 w (h g (by simp)).2)

/-- Every physical amplitude leaving extra=0 vanishes, even for dirty body
work and selector inputs. This is exact, independently of approximation. -/
theorem nativeControl_extra_clean {N : ℕ} (c extra : Fin N) (word : List (NativeGate N))
    (hd : NativeAdmissible c extra word) (x y : Reg N) (hx : x extra = false)
    (hy : y extra ≠ false) : finiteCodeWordMatrix N (nativeControl c extra word) y x = 0 := by
  have hb : PreservesBit extra (finiteCodeWordMatrix N (nativeLower word)) :=
    nativeLower_preservesBit word extra (fun g hg =>
      ⟨(hd g hg).of_cons.of_cons, (List.nodup_cons.mp (hd g hg).of_cons).1⟩)
  rw [nativeControl_columns c extra word hd x y hx]
  cases hc : x c
  · have hyx : y ≠ x := fun he => hy (by simpa [he] using hx)
    simp [hyx]
  · exact hb x y (by simpa [hx] using hy)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
