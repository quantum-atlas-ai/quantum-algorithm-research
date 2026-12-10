import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedFreshFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Spectator amplitudes of the actual shared native word

Outside-wire bit preservation alone allows a conditional phase. Here the
actual seven gate recipes also commute with flipping an unused bit. The
result concerns all physical inputs and outputs, including dirty work.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical BigOperators

def sharedToggle {N : ℕ} (w : Fin N) (x : Reg N) : Reg N :=
  Function.update x w (!x w)

@[simp] theorem sharedToggle_self {N : ℕ} (w : Fin N) (x : Reg N) :
    sharedToggle w (sharedToggle w x) = x := by
  simp [sharedToggle, Function.update_eq_self]

theorem sharedToggle_injective {N : ℕ} (w : Fin N) : Function.Injective (sharedToggle w) :=
  Function.LeftInverse.injective (sharedToggle_self w)

@[simp] theorem sharedToggle_at_ne {N : ℕ} (w t : Fin N) (h : t ≠ w) (x : Reg N) :
    sharedToggle w x t = x t := Function.update_of_ne h _ _

theorem sharedToggle_update {N : ℕ} (w t : Fin N) (h : w ≠ t) (x : Reg N) (b : Bool) :
    sharedToggle w (Function.update x t b) = Function.update (sharedToggle w x) t b := by
  simp only [sharedToggle, Function.update_of_ne h]
  exact Function.update_comm (Ne.symm h) _ _ _

@[simp] theorem sharedToggle_ket {N : ℕ} (w : Fin N) (x y : Reg N) :
    Qatlib.Foundations.PureStateMath.Ket (sharedToggle w x) (sharedToggle w y) = Qatlib.Foundations.PureStateMath.Ket x y := by
  simp [Qatlib.Foundations.PureStateMath.Ket, (sharedToggle_injective w).eq_iff]

def SharedCovariant {N : ℕ} (w : Fin N) (U : Matrix (Reg N) (Reg N) ℂ) : Prop :=
  ∀ x y, U (sharedToggle w y) (sharedToggle w x) = U y x

theorem sharedCovariant_one {N : ℕ} (w : Fin N) : SharedCovariant w (1 : Matrix (Reg N) (Reg N) ℂ) := by
  intro x y
  simp [Matrix.one_apply, (sharedToggle_injective w).eq_iff]

theorem sharedCovariant_mul {N : ℕ} (w : Fin N) (U V : Matrix (Reg N) (Reg N) ℂ)
    (hU : SharedCovariant w U) (hV : SharedCovariant w V) : SharedCovariant w (U * V) := by
  intro x y
  let e : Reg N ≃ Reg N := ⟨sharedToggle w, sharedToggle w, sharedToggle_self w, sharedToggle_self w⟩
  simp only [Matrix.mul_apply]
  rw [← e.sum_comp (fun z => U (sharedToggle w y) z * V z (sharedToggle w x))]
  apply Finset.sum_congr rfl
  intro z _
  change U (sharedToggle w y) (sharedToggle w z) *
    V (sharedToggle w z) (sharedToggle w x) = _
  rw [hU z y, hV x z]

theorem nativeGate_covariant {N : ℕ} (g : NativeGate N) (hd : (nativeWires g).Nodup)
    (w : Fin N) (hw : w ∉ nativeWires g) :
    SharedCovariant w (finiteCodeWordMatrix N (nativeGateCode g)) := by
  intro x y
  rw [← native_matrix_ket_entry (finiteCodeWordMatrix N (nativeGateCode g)) (sharedToggle w x) (sharedToggle w y),
    ← native_matrix_ket_entry (finiteCodeWordMatrix N (nativeGateCode g)) x y]
  cases g with
  | h t =>
    have ht : w ≠ t := by simpa [nativeWires] using hw
    simp only [nativeGateCode, nativeH_action, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sharedToggle_at_ne w t (Ne.symm ht), ← sharedToggle_update w t ht, sharedToggle_ket]
  | x t =>
    have ht : w ≠ t := by simpa [nativeWires] using hw
    simp only [nativeGateCode, nativeX_action, sharedToggle_at_ne w t (Ne.symm ht),
      ← sharedToggle_update w t ht, sharedToggle_ket]
  | z t =>
    have ht : w ≠ t := by simpa [nativeWires] using hw
    simp only [nativeGateCode, zCode_action, Pi.smul_apply, sharedToggle_at_ne w t (Ne.symm ht), sharedToggle_ket]
  | cx a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    have ha : w ≠ a := fun h => hw (by simp [nativeWires, h])
    have ht : w ≠ t := fun h => hw (by simp [nativeWires, h])
    simp only [nativeGateCode, nativeCX_action a t hat, sharedToggle_at_ne w a (Ne.symm ha),
      sharedToggle_at_ne w t (Ne.symm ht), ← sharedToggle_update w t ht, sharedToggle_ket]
  | cz a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    have ha : w ≠ a := fun h => hw (by simp [nativeWires, h])
    have ht : w ≠ t := fun h => hw (by simp [nativeWires, h])
    simp only [nativeGateCode, czCode_action a t hat, Pi.smul_apply,
      sharedToggle_at_ne w a (Ne.symm ha), sharedToggle_at_ne w t (Ne.symm ht), sharedToggle_ket]
  | ccx a b t =>
    simp [nativeWires] at hd
    have ha : w ≠ a := fun h => hw (by simp [nativeWires, h])
    have hb : w ≠ b := fun h => hw (by simp [nativeWires, h])
    have ht : w ≠ t := fun h => hw (by simp [nativeWires, h])
    simp only [nativeGateCode, nativeToffoli_action a b t hd.1.1 hd.1.2 hd.2,
      sharedToggle_at_ne w a (Ne.symm ha), sharedToggle_at_ne w b (Ne.symm hb),
      sharedToggle_at_ne w t (Ne.symm ht), ← sharedToggle_update w t ht, sharedToggle_ket]

theorem sharedGate_covariant {N : ℕ} (g : SharedGate N) (hd : (sharedWires g).Nodup)
    (w : Fin N) (hw : w ∉ sharedWires g) :
    SharedCovariant w (finiteCodeWordMatrix N (sharedGateCode g)) := by
  cases g with
  | base g => exact nativeGate_covariant g hd w hw
  | ch a t =>
    have hat : a ≠ t := by simpa [sharedWires] using hd
    have ha : w ≠ a := fun h => hw (by simp [sharedWires, h])
    have ht : w ≠ t := fun h => hw (by simp [sharedWires, h])
    intro x y
    rw [← native_matrix_ket_entry (finiteCodeWordMatrix N (sharedGateCode (.ch a t))) (sharedToggle w x) (sharedToggle w y),
      ← native_matrix_ket_entry (finiteCodeWordMatrix N (sharedGateCode (.ch a t))) x y]
    simp only [sharedGateCode, sharedCH_action a t hat, sharedToggle_at_ne w a (Ne.symm ha),
      sharedToggle_at_ne w t (Ne.symm ht)]
    split <;> simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← sharedToggle_update w t ht, sharedToggle_ket]

theorem sharedLower_covariant {N : ℕ} (word : List (SharedGate N)) (w : Fin N)
    (hd : ∀ g ∈ word, (sharedWires g).Nodup ∧ w ∉ sharedWires g) :
    SharedCovariant w (finiteCodeWordMatrix N (sharedLower word)) := by
  induction word with
  | nil => exact sharedCovariant_one w
  | cons g word ih =>
    simp only [sharedLower, List.flatMap_cons, finiteWordMatrix_append]
    exact sharedCovariant_mul w _ _ (ih (fun a ha => hd a (by simp [ha])))
      (sharedGate_covariant g (hd g (by simp)).1 w (hd g (by simp)).2)

theorem sharedPreparation_covariant (s r q : ℕ) (v : List ℚ) (w : Fin (sharedWidth s r q))
    (hw : w ∉ sharedPrepared s r q) :
    SharedCovariant w (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v)) := by
  apply sharedLower_covariant
  intro g hg
  exact ⟨(sharedLower_legal_iff _).mp (sharedPreparationWord_legal s r q v) g hg,
    fun hm => hw (sharedPreparation_within s r q v g hg hm)⟩

def sharedReflectionNativeAt (s r q : ℕ) (v : List ℚ) : List (SharedGate (sharedWidth s r q)) :=
  sharedReflectionNative
    (sharedPreparationNative v (sharedSystem s r q) (sharedLabel s r q)
      (sharedLocal s r q) (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q))
    (sharedReflectFlag s r q) (sharedPrepared s r q) (sharedReflectWork s r q)

def sharedReflectionWires (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedReflectFlag s r q :: (sharedPrepared s r q ++ sharedReflectWork s r q)

theorem sharedReflectionNativeAt_lower (s r q : ℕ) (v : List ℚ) :
    sharedLower (sharedReflectionNativeAt s r q v) = sharedReflectionWord s r q v := rfl

theorem sharedReflectionNativeAt_within (s r q : ℕ) (v : List ℚ) :
    SharedWithin (sharedReflectionWires s r q) (sharedReflectionNativeAt s r q v) := by
  have hp : SharedWithin (sharedReflectionWires s r q)
      (sharedPreparationNative v (sharedSystem s r q) (sharedLabel s r q)
        (sharedLocal s r q) (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)) := by
    intro g hg w hw
    have h := sharedPreparation_within s r q v g hg hw
    simp [sharedReflectionWires, h]
  unfold sharedReflectionNativeAt sharedReflectionNative
  simp only [sharedWithin_append, sharedWithin_reverse]
  refine ⟨⟨hp, ?_⟩,hp⟩
  apply sharedPatternPhase_within
  · simp [sharedReflectionWires]
  · intro w hw; simp [sharedReflectionWires,hw]
  · intro w hw; simp [sharedReflectionWires,hw]

theorem sharedReflectionNativeAt_outside (s r q : ℕ) (w : Fin (sharedWidth s r q))
    (hw : (sharedOuterFlag s r q).val ≤ w.val) : w ∉ sharedReflectionWires s r q := by
  intro hm
  simp only [sharedReflectionWires, List.mem_cons, List.mem_append] at hm
  rcases hm with he|hp|hr
  · subst w; dsimp [sharedOuterFlag,sharedReflectFlag] at hw; omega
  · have h := (sharedPrepared_mem s r q w).mp hp
    dsimp [sharedOuterFlag] at hw
    omega
  · have h := ((sharedSegment_mem _ w).mp hr).2
    dsimp [sharedOuterFlag] at hw
    omega

theorem sharedReflection_outside_spectator (s r q : ℕ) (v : List ℚ) (w : Fin (sharedWidth s r q))
    (hw : (sharedOuterFlag s r q).val ≤ w.val) :
    PreservesBit w (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v)) ∧
    SharedCovariant w (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v)) := by
  have hd : ∀ g ∈ sharedReflectionNativeAt s r q v,
      (sharedWires g).Nodup ∧ w ∉ sharedWires g := by
    intro g hg
    refine ⟨(sharedLower_legal_iff _).mp (sharedReflectionWord_legal s r q v) g hg,?_⟩
    intro hm
    exact sharedReflectionNativeAt_outside s r q w hw (sharedReflectionNativeAt_within s r q v g hg hm)
  exact ⟨sharedLower_preservesBit _ w hd, sharedLower_covariant _ w hd⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
