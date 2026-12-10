import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedSupport
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The separate fresh reflection frame is invariant under preparation

Every prepared bit, including internal preparation auxiliary bits, remains
unrestricted. Only the physical suffix outside the prepared block is zero.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

def sharedFreshWork (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedReflectWork s r q ++ [sharedOuterFlag s r q,sharedOuterExtra s r q]

theorem sharedFresh_mem (s r q : ℕ) (w : Fin (sharedWidth s r q)) :
    w ∈ sharedReflectFlag s r q :: sharedFreshWork s r q ↔ s+sharedPreparedCount r q ≤ w.val := by
  constructor
  · intro h
    simp only [sharedFreshWork, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl|h|rfl|rfl
    · exact le_refl _
    · have hh := ((sharedSegment_mem _ w).mp h).1
      omega
    · dsimp [sharedOuterFlag]; omega
    · dsimp [sharedOuterExtra]; omega
  · intro h
    have hn := w.isLt
    unfold sharedWidth at hn
    by_cases he : w.val = s+sharedPreparedCount r q
    · have he' : w = sharedReflectFlag s r q := Fin.ext he
      simp [he']
    · apply List.mem_cons_of_mem
      unfold sharedFreshWork
      by_cases hr : w.val < s+sharedPreparedCount r q+1+sharedReflectWorkCount r q
      · apply List.mem_append_left
        exact (sharedSegment_mem _ w).mpr ⟨by omega,hr⟩
      · apply List.mem_append_right
        by_cases hf : w.val = s+sharedPreparedCount r q+1+sharedReflectWorkCount r q
        · have hw : w = sharedOuterFlag s r q := Fin.ext hf
          simp [hw]
        · have hw : w = sharedOuterExtra s r q := by apply Fin.ext; dsimp [sharedOuterExtra]; omega
          simp [hw]

theorem sharedFresh_clean_iff (s r q : ℕ) (x : Reg (sharedWidth s r q)) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) x ↔
      ∀ w, s+sharedPreparedCount r q ≤ w.val → x w = false := by
  constructor
  · rintro ⟨hf,hw⟩ w h
    have hm := (sharedFresh_mem s r q w).mpr h
    rcases List.mem_cons.mp hm with he|he
    · simpa [he] using hf
    · exact hw w he
  · intro h
    exact ⟨h _ (le_refl _), fun w hw => h w ((sharedFresh_mem s r q w).mp (by simp [hw]))⟩

theorem sharedPreparation_freshBit (s r q : ℕ) (v : List ℚ) (w : Fin (sharedWidth s r q))
    (hw : s+sharedPreparedCount r q ≤ w.val) :
    PreservesBit w (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v)) := by
  have hl := (sharedLower_legal_iff _).mp (sharedPreparationWord_legal s r q v)
  have hs := sharedPreparation_within s r q v
  apply sharedLower_preservesBit
  intro g hg
  refine ⟨hl g hg,?_⟩
  intro hm
  have he := (sharedPrepared_mem s r q w).mp (hs g hg hm)
  omega

theorem sharedPreparation_preservesFresh (s r q : ℕ) (v : List ℚ) :
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v)) := by
  intro x y hx hy
  by_contra hn
  apply hy
  apply (sharedFresh_clean_iff s r q y).mpr
  intro w hw
  have he : y w = x w := by
    by_contra he
    exact hn (sharedPreparation_freshBit s r q v w hw x y he)
  rw [he, (sharedFresh_clean_iff s r q x).mp hx w hw]

theorem sharedPreparation_adjoint_preservesFresh (s r q : ℕ) (v : List ℚ) :
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v))ᴴ :=
  preservesWork_star _ _ _ (sharedPreparation_resources s r q v).2.1
    (sharedPreparation_preservesFresh s r q v)

noncomputable def sharedFreshColumns (s r q : ℕ) :
    Matrix (Reg (sharedWidth s r q)) (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ :=
  workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q) 1

theorem sharedFreshColumns_isometry (s r q : ℕ) :
    (sharedFreshColumns s r q)ᴴ * sharedFreshColumns s r q = 1 := by
  ext x y
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket x.val) (Qatlib.Foundations.PureStateMath.Ket y.val) = _
  rw [inner_ket_ket]
  simp only [Subtype.val_inj, Matrix.one_apply]

theorem sharedFreshColumns_mul (s r q : ℕ)
    (D : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    D * sharedFreshColumns s r q = workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q) D := by
  simpa only [Matrix.mul_one, sharedFreshColumns] using
    (workColumns_mul_left (sharedReflectFlag s r q) (sharedFreshWork s r q) D 1).symm

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
