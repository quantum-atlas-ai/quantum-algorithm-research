import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedReflectionEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The explicit ideal reflection is the signed logical Householder

On system inputs with zero preparation auxiliaries, the target keeps those
auxiliaries zero and preserves the outer register, with the full signed
Householder amplitudes. The actual word only approximates this target.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

theorem sharedRegister_system_injective (s r q a b j k : ℕ) (hj : j < 2^r) (hk : k < 2^r)
    (he : sharedRegister s r q a j = sharedRegister s r q b k) : j = k := by
  apply (bounded_bits_iff j k r hj hk).mp
  intro i hi
  have h := congrFun he (sharedTarget s r q i)
  simpa only [sharedRegister_target s r q a j i hi, sharedRegister_target s r q b k i hi] using h

theorem sharedRegister_pair_eq (s r q : ℕ) (a b : Fin (2^s)) (j k : Fin (2^r)) :
    sharedRegister s r q a.val j.val = sharedRegister s r q b.val k.val ↔ b = a ∧ k = j := by
  constructor
  · intro he
    exact ⟨Fin.ext (sharedRegister_outer_injective s r q a.val b.val j.val k.val a.isLt b.isLt he).symm,
      Fin.ext (sharedRegister_system_injective s r q a.val b.val j.val k.val j.isLt k.isLt he).symm⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem sharedDirectionMatrix_basis_entry (s r q : ℕ) (v : List ℚ)
    (a b : Fin (2^s)) (j : Fin (2^r)) :
    sharedDirectionMatrix s r q v (sharedRegister s r q a.val j.val) b =
      if b = a then (((v[j.val]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) else 0 := by
  have he : sharedDirectionMatrix s r q v (sharedRegister s r q a.val j.val) b =
      ∑ k ∈ Finset.range (2^r),
        if b = a ∧ k = j.val then
          (((v[k]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) else 0 := by
    unfold sharedDirectionMatrix
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hjk := sharedRegister_pair_eq s r q a b j ⟨k,Finset.mem_range.mp hk⟩
    simp [Qatlib.Foundations.PureStateMath.Ket,hjk, Fin.ext_iff]
  rw [he]
  by_cases hb : b = a
  · simp [hb,j.isLt]
  · simp [hb]

theorem sharedDirection_projector_basis_action (s r q : ℕ) (v : List ℚ)
    (a : Fin (2^s)) (j : Fin (2^r)) :
    ApplyGate (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) =
      (((v[j.val]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
        (∑ k ∈ Finset.range (2^r),
          (((v[k]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val k)) := by
  funext y
  rw [native_matrix_ket_entry, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, sharedDirectionMatrix_basis_entry]
  simp [sharedDirectionMatrix, mul_comm, apply_ite]

theorem sharedDirectionReflection_basis_action (s r q : ℕ) (v : List ℚ)
    (a : Fin (2^s)) (j : Fin (2^r)) :
    ApplyGate (sharedDirectionReflectionMatrix s r q v) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val) - (2 : ℂ) •
        ((((v[j.val]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
          (∑ k ∈ Finset.range (2^r),
            (((v[k]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val k))) := by
  change ApplyGate (1-(2 : ℂ) • (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ)) _ = _
  rw [show ApplyGate (1-(2 : ℂ) • (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val) - (2 : ℂ) •
        ApplyGate (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) by
      simp only [ApplyGate, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec],
    sharedDirection_projector_basis_action]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
