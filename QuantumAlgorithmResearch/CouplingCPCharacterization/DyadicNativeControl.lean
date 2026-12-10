import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeAction
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Composition of actual controls on the clean extra input

The support proof keeps every physical output row. The control and extra
are excluded syntactically from every body instruction; no desired output
matrix or body correctness certificate is an input.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators

@[simp] theorem native_matrix_ket_entry {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ)
    (x y : Reg N) : ApplyGate U (Qatlib.Foundations.PureStateMath.Ket x) y = U y x := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

def PreservesBit {N : ℕ} (w : Fin N) (U : Matrix (Reg N) (Reg N) ℂ) : Prop :=
  ∀ x y, y w ≠ x w → U y x = 0

private theorem ket_off_bit {N : ℕ} (w : Fin N) (x y : Reg N) (h : y w ≠ x w) :
    Qatlib.Foundations.PureStateMath.Ket x y = 0 := by
  have hxy : y ≠ x := fun he => h (congrFun he w)
  simp [Qatlib.Foundations.PureStateMath.Ket, hxy]

private theorem update_off_bit {N : ℕ} (w t : Fin N) (hwt : w ≠ t)
    (x y : Reg N) (b : Bool) (h : y w ≠ x w) : Qatlib.Foundations.PureStateMath.Ket (Function.update x t b) y = 0 := by
  apply ket_off_bit w
  simpa [Function.update_of_ne hwt] using h

theorem nativeGate_preservesBit {N : ℕ} (g : NativeGate N) (hd : (nativeWires g).Nodup)
    (w : Fin N) (hw : w ∉ nativeWires g) :
    PreservesBit w (finiteCodeWordMatrix N (nativeGateCode g)) := by
  intro x y hxy
  rw [← native_matrix_ket_entry (finiteCodeWordMatrix N (nativeGateCode g)) x y]
  cases g with
  | h t =>
    have hwt : w ≠ t := by simpa [nativeWires] using hw
    rw [nativeGateCode, nativeH_action]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero (fun b _ => by rw [update_off_bit w t hwt x y b hxy, mul_zero])
  | x t =>
    have hwt : w ≠ t := by simpa [nativeWires] using hw
    rw [nativeGateCode, nativeX_action]
    exact update_off_bit w t hwt x y _ hxy
  | z t =>
    rw [nativeGateCode, zCode_action]
    simp [Pi.smul_apply, ket_off_bit w x y hxy]
  | cx a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    have hwt : w ≠ t := fun h => hw (by simp [nativeWires, h])
    rw [nativeGateCode, nativeCX_action a t hat]
    exact update_off_bit w t hwt x y _ hxy
  | cz a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    rw [nativeGateCode, czCode_action a t hat]
    simp [Pi.smul_apply, ket_off_bit w x y hxy]
  | ccx a b t =>
    simp [nativeWires] at hd
    rcases hd with ⟨⟨hab,hat⟩,hbt⟩
    have hwt : w ≠ t := fun h => hw (by simp [nativeWires, h])
    rw [nativeGateCode, nativeToffoli_action a b t hab hat hbt]
    exact update_off_bit w t hwt x y _ hxy

theorem preservesBit_mul {N : ℕ} (w : Fin N) (U V : Matrix (Reg N) (Reg N) ℂ)
    (hU : PreservesBit w U) (hV : PreservesBit w V) : PreservesBit w (U * V) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z w = x w
  · rw [hU z y (by simpa [hz] using hxy), zero_mul]
  · rw [hV x z hz, mul_zero]

/-- A decidable syntactic separation condition, checked before lowering. -/
def NativeAdmissible {N : ℕ} (c extra : Fin N) (word : List (NativeGate N)) : Prop :=
  ∀ g ∈ word, (c :: extra :: nativeWires g).Nodup

def ControlledOnClean {N : ℕ} (c extra : Fin N)
    (U V : Matrix (Reg N) (Reg N) ℂ) : Prop :=
  ∀ x y, x extra = false → V y x = if x c then U y x else (1 : Matrix (Reg N) (Reg N) ℂ) y x

theorem nativeControlledGate_columns {N : ℕ} (c extra : Fin N) (g : NativeGate N)
    (hd : (c :: extra :: nativeWires g).Nodup) :
    ControlledOnClean c extra (finiteCodeWordMatrix N (nativeGateCode g))
      (finiteCodeWordMatrix N (nativeControlledGate c extra g)) := by
  intro x y he
  have h := congrFun (nativeControlledGate_action c extra g hd x he) y
  cases hc : x c <;> simpa [hc, Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply] using h

theorem controlledOnClean_mul {N : ℕ} (c extra : Fin N)
    (U₁ U₂ V₁ V₂ : Matrix (Reg N) (Reg N) ℂ)
    (hc : PreservesBit c U₁) (he : PreservesBit extra U₁)
    (h₁ : ControlledOnClean c extra U₁ V₁) (h₂ : ControlledOnClean c extra U₂ V₂) :
    ControlledOnClean c extra (U₂ * U₁) (V₂ * V₁) := by
  intro x y hx
  by_cases hxc : x c = true
  · simp only [hxc, ↓reduceIte, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [h₁ x z hx, if_pos hxc]
    by_cases hze : z extra = false
    · by_cases hzc : z c = true
      · rw [h₂ z y hze, if_pos hzc]
      · rw [hc x z (by simpa [hxc] using hzc), mul_zero, mul_zero]
    · rw [he x z (by simpa [hx] using hze), mul_zero, mul_zero]
  · have hfalse : x c = false := Bool.eq_false_iff.mpr hxc
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply]
    simp_rw [h₁ x _ hx, hfalse]
    simpa [Matrix.one_apply, hfalse] using h₂ x y hx

/-- Exact complete-column control of any admissible actual native word.
The body input may have dirty selectors, flag and work; only extra is zero. -/
theorem nativeControl_columns {N : ℕ} (c extra : Fin N) (word : List (NativeGate N))
    (hd : NativeAdmissible c extra word) :
    ControlledOnClean c extra (finiteCodeWordMatrix N (nativeLower word))
      (finiteCodeWordMatrix N (nativeControl c extra word)) := by
  induction word with
  | nil =>
    intro x y _
    cases hc : x c <;> rfl
  | cons g word ih =>
    have hg := hd g (by simp)
    have hr : NativeAdmissible c extra word := fun a ha => hd a (by simp [ha])
    have hc : c ∉ nativeWires g := fun h => (List.nodup_cons.mp hg).1 (List.mem_cons_of_mem extra h)
    have he : extra ∉ nativeWires g := (List.nodup_cons.mp hg.of_cons).1
    have hbase : (nativeWires g).Nodup := hg.of_cons.of_cons
    simpa only [nativeControl, List.flatMap_cons, nativeLower_cons, finiteWordMatrix_append] using
      controlledOnClean_mul c extra _ _ _ _ (nativeGate_preservesBit g hbase c hc)
        (nativeGate_preservesBit g hbase extra he) (nativeControlledGate_columns c extra g hg) (ih hr)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
