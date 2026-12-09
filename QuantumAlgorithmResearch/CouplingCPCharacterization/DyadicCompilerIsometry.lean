import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerIdeal
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The positive reverse-row family is the actual ideal input isometry

The input embedding is the physical old-row/fresh-output/zero-aux register.
This establishes coherent row preparation, not only separate probabilities.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

theorem compilerRegister_old_injective (s q a b v w : ℕ) (ha : a < 2^s) (hb : b < 2^s)
    (he : compilerRegister s q a v = compilerRegister s q b w) : a = b := by
  apply (bounded_bits_iff a b s ha hb).mp
  intro i hi
  have hi' : i < (compilerOld s q).length := by simpa using hi
  have h := congrFun he (compilerOld s q)[i]
  simpa only [compilerRegister_old s q a v i hi', compilerRegister_old s q b w i hi'] using h

def denseCompilerInput (n precision : ℕ) : Matrix (Reg (denseCompilerWidth n precision)) (Fin n) ℂ :=
  fun y a => Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val 0) y

noncomputable def denseReverseRowMatrix {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (precision : ℕ) : Matrix (Reg (denseCompilerWidth n precision)) (Fin n) ℂ :=
  fun y a => (∑ x : Fin n, (Real.sqrt (π x * P a x / π a : ℚ) : ℂ) •
    Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val x.val)) y

theorem denseCompilerInput_isometry (n precision : ℕ) :
    (denseCompilerInput n precision)ᴴ * denseCompilerInput n precision = 1 := by
  have hi : Function.Injective (fun a : Fin n =>
      compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val 0) := by
    intro a b he
    apply Fin.ext
    exact compilerRegister_old_injective _ _ _ _ _ _ (rational_source_old_bound a)
      (rational_source_old_bound b) he
  ext a b
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val 0))
    (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) b.val 0)) = _
  rw [inner_ket_ket]
  simp only [hi.eq_iff, Matrix.one_apply]

theorem denseCompilerIdeal_unitary {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x) (precision : ℕ) :
    denseCompilerIdeal P π precision ∈ Matrix.unitaryGroup (Reg (denseCompilerWidth n precision)) ℂ := by
  let s := rowAddressBits n
  let q := rowSelectorBits n precision
  exact (rowScheduleIdeal_invariants (compilerLabel s q) (compilerControl s q)
    (compilerExtra s q) (compilerFlag s q) (compilerWork s q) (compilerRequests P π q)
    (reverseRowRequests_valid P π hP hπ (compilerOld s q) (compilerOutput s q)
      (compilerLabel s q) (compilerControl s q) (compilerExtra s q) (compilerFlag s q)
      (compilerWork s q) (compilerRequests_layout P π q))).1

/-- Matrix equality makes the same positive phases simultaneous for every
complex input superposition and, by tensoring, every finite reference. -/
theorem denseCompilerIdeal_mul_input {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    denseCompilerIdeal P π precision * denseCompilerInput n precision =
      denseReverseRowMatrix P π precision := by
  ext y a
  exact congrFun (denseCompilerIdeal_reverseRow P π hP hπ hstationary precision a) y

theorem denseReverseRowMatrix_isometry {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    (denseReverseRowMatrix P π precision)ᴴ * denseReverseRowMatrix P π precision = 1 := by
  have hu : (denseCompilerIdeal P π precision)ᴴ * denseCompilerIdeal P π precision = 1 :=
    Unitary.star_mul_self_of_mem (denseCompilerIdeal_unitary P π hP hπ precision)
  rw [← denseCompilerIdeal_mul_input P π hP hπ hstationary precision, Matrix.conjTranspose_mul]
  calc
    _ = (denseCompilerInput n precision)ᴴ *
        ((denseCompilerIdeal P π precision)ᴴ * denseCompilerIdeal P π precision) *
        denseCompilerInput n precision := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu]; simpa using denseCompilerInput_isometry n precision

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
