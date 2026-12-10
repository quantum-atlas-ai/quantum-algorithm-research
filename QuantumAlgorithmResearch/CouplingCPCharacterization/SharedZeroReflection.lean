import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedFreshFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual all-prepared zero reflection on its fresh physical frame

The projector identity is restricted on the right to the fresh suffix.
It is not asserted on dirty reflection work or a dirty reflection flag.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical

def sharedOuterLabel (s r q : ℕ) (i : Fin s) : Fin (sharedWidth s r q) :=
  ⟨i.val, by unfold sharedWidth; omega⟩

theorem sharedRegister_fresh (s r q outer value : ℕ) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) (sharedRegister s r q outer value) := by
  apply (sharedFresh_clean_iff s r q _).mpr
  intro w hw
  exact sharedRegister_aux s r q outer value w (by unfold sharedPreparedCount at hw; omega)

theorem sharedRegister_prepared_zero (s r q outer : ℕ) :
    ∀ w ∈ sharedPrepared s r q, sharedRegister s r q outer 0 w = false := by
  intro w hw
  have h := ((sharedPrepared_mem s r q w).mp hw).1
  simp [sharedRegister, show ¬w.val < s by omega]

theorem sharedPrepared_zero_matches (s r q : ℕ) (x : Reg (sharedWidth s r q)) :
    patternMatches (sharedPrepared s r q) 0 x = true ↔ ∀ w ∈ sharedPrepared s r q, x w = false := by
  rw [patternMatches_iff]
  constructor
  · intro h w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    simpa using h i hi
  · intro h i hi
    simpa using h _ (List.getElem_mem hi)

/-- Every zero-prepared physical register in this frame is one of the
actual outer-input columns, including the zero-width outer register. -/
theorem sharedFresh_zero_register (s r q : ℕ) (x : Reg (sharedWidth s r q))
    (hx : CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) x)
    (hz : ∀ w ∈ sharedPrepared s r q, x w = false) :
    ∃ a : Fin (2^s), x = sharedRegister s r q a.val 0 := by
  obtain ⟨ha,hbits⟩ := FixedAngle.labelValue_coordinates (sharedOuterLabel s r q) x
  refine ⟨⟨FixedAngle.labelValue (sharedOuterLabel s r q) x,ha⟩,?_⟩
  funext w
  by_cases hlo : w.val < s
  · rw [sharedRegister_outer _ _ _ _ _ _ hlo]
    have he : sharedOuterLabel s r q ⟨w.val,hlo⟩ = w := Fin.ext rfl
    simpa only [he] using hbits ⟨w.val,hlo⟩
  · have he : sharedRegister s r q (FixedAngle.labelValue (sharedOuterLabel s r q) x) 0 w = false := by
      simp [sharedRegister,hlo]
    rw [he]
    by_cases hp : w.val < s+sharedPreparedCount r q
    · exact hz w ((sharedPrepared_mem s r q w).mpr ⟨by omega,hp⟩)
    · exact (sharedFresh_clean_iff s r q x).mp hx w (by omega)

noncomputable def sharedZeroReflectionMatrix (s r q : ℕ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  finiteCodeWordMatrix (sharedWidth s r q) (sharedLower (sharedPatternPhaseNative
    (sharedReflectFlag s r q) (sharedPrepared s r q) 0 (sharedReflectWork s r q)))

theorem sharedZeroReflection_entry (s r q : ℕ) (x y : Reg (sharedWidth s r q))
    (hx : CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) x) :
    sharedZeroReflectionMatrix s r q y x =
      (if patternMatches (sharedPrepared s r q) 0 x then (-1 : ℂ) else 1) * Qatlib.Foundations.PureStateMath.Ket x y := by
  have h := congrFun (sharedPatternPhase_action (sharedReflectFlag s r q) (sharedPrepared s r q)
    0 (sharedReflectWork s r q) (sharedReflect_layout s r q).1 (sharedReflect_layout s r q).2 x
    hx.1 (fun w hw => hx.2 w (by simp [sharedFreshWork,hw]))) y
  simpa only [native_matrix_ket_entry, Pi.smul_apply, smul_eq_mul,
    sharedZeroReflectionMatrix] using h

theorem sharedInput_projector_column (s r q : ℕ) (a : Fin (2^s)) (y : Reg (sharedWidth s r q)) :
    (sharedInput s r q * (sharedInput s r q)ᴴ) y (sharedRegister s r q a.val 0) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val 0) y := by
  have h : (sharedInput s r q * (sharedInput s r q)ᴴ) * sharedInput s r q = sharedInput s r q := by
    rw [Matrix.mul_assoc, sharedInput_isometry, Matrix.mul_one]
  have he := congrArg (fun M => M y a) h
  change ApplyGate (sharedInput s r q * (sharedInput s r q)ᴴ)
    (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val 0)) y = Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val 0) y at he
  simpa only [native_matrix_ket_entry] using he

theorem sharedZeroReflection_projector_entry (s r q : ℕ) (x y : Reg (sharedWidth s r q))
    (hx : CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) x) :
    sharedZeroReflectionMatrix s r q y x =
      (1 - (2 : ℂ) • (sharedInput s r q * (sharedInput s r q)ᴴ) :
        Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) y x := by
  change _ = Qatlib.Foundations.PureStateMath.Ket x y - (2 : ℂ) * (sharedInput s r q * (sharedInput s r q)ᴴ) y x
  rw [sharedZeroReflection_entry s r q x y hx]
  cases hp : patternMatches (sharedPrepared s r q) 0 x
  · have hz : (sharedInput s r q * (sharedInput s r q)ᴴ) y x = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      have he : x ≠ sharedRegister s r q a.val 0 := by
        intro he
        have hh := (sharedPrepared_zero_matches s r q x).mpr (by
          rw [he]; exact sharedRegister_prepared_zero s r q a.val)
        simp [hp] at hh
      simp [sharedInput, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket, he]
    simp [hz]
  · obtain ⟨a,he⟩ := sharedFresh_zero_register s r q x hx ((sharedPrepared_zero_matches s r q x).mp hp)
    subst x
    rw [sharedInput_projector_column]
    simp only [↓reduceIte]
    ring

theorem sharedZeroReflection_columns (s r q : ℕ) :
    workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q) (sharedZeroReflectionMatrix s r q) =
      workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
        (1 - (2 : ℂ) • (sharedInput s r q * (sharedInput s r q)ᴴ)) := by
  ext y x
  exact sharedZeroReflection_projector_entry s r q x.val y x.property

theorem sharedZeroReflection_preservesFresh (s r q : ℕ) :
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q) (sharedZeroReflectionMatrix s r q) := by
  intro x y hx hy
  rw [sharedZeroReflection_entry s r q x y hx]
  have he : y ≠ x := fun he => hy (he ▸ hx)
  simp [Qatlib.Foundations.PureStateMath.Ket,he]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
