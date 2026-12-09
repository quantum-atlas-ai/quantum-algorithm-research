import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! # The ideal comparison word preserves the actual error input frame

The selector and extra projections commute with the ideal word. This is a
property of the comparison, not a clean-output assumption on the actual word.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

theorem coherentMatrix_unitary {N : ℕ} (c : Fin N) (U : Matrix (Reg N) (Reg N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ) (hc : PreservesBit c U) :
    coherentMatrix c U ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coherentMatrix]
  cases hx : x c <;> cases hy : y c
  · simpa only [hx, hy, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
      Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Reg N) (Reg N) ℂ => M x y)
        (show (1 : Matrix (Reg N) (Reg N) ℂ)ᴴ * 1 = 1 by simp)
  · have hxy : x ≠ y := fun he => by simp [he, hy] at hx
    have hz := hc y x (by simp [hx, hy])
    simp [Matrix.one_apply, hz, hxy]
  · have hyx : y ≠ x := fun he => by simp [he, hx] at hy
    have hz := hc x y (by simp [hx, hy])
    simp [Matrix.one_apply, hz, Ne.symm hyx]
  · simpa only [hx, hy, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Reg N) (Reg N) ℂ => M x y) hu

theorem wireGate_preserves_bit {N : ℕ} (c target : Fin N) (hct : c ≠ target)
    (A : Matrix Bool Bool ℂ) : PreservesBit c (wireGate N target A) := by
  intro x y hxy
  rw [wireGate_apply]
  apply if_neg
  intro h
  exact hxy (h c hct)

theorem coherentMatrix_preserves_work {N : ℕ} (flag c : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) (hU : PreservesWork flag ws U) :
    PreservesWork flag ws (coherentMatrix c U) := by
  intro x y hx hy
  unfold coherentMatrix
  split
  · exact hU x y hx hy
  · have hyx : y ≠ x := fun he => hy (he ▸ hx)
    simp [hyx]

private theorem coherentFrame_commutes_diagonal {N : ℕ} (flag c : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) (f : WorkBasis flag ws → ℂ)
    (hU : workMatrix flag ws U * Matrix.diagonal f = Matrix.diagonal f * workMatrix flag ws U) :
    workMatrix flag ws (coherentMatrix c U) * Matrix.diagonal f =
      Matrix.diagonal f * workMatrix flag ws (coherentMatrix c U) := by
  ext y x
  have h := congrArg (fun M : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ => M y x) hU
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h ⊢
  change (if x.val c then U y.val x.val else (1 : Matrix (Reg N) (Reg N) ℂ) y.val x.val) * f x =
    f y * (if x.val c then U y.val x.val else (1 : Matrix (Reg N) (Reg N) ℂ) y.val x.val)
  split
  · exact h
  · by_cases he : y = x
    · subst y; ring
    · have he' : y.val ≠ x.val := fun h => he (Subtype.ext h)
      simp [he']

theorem patternIdealMatrix_unitary {N : ℕ} (c target : Fin N) (cs : List (Fin N))
    (v : ℕ) (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup)
    (hw : cs.length-2 ≤ ws.length) (hct : c ≠ target) (A : Matrix Bool Bool ℂ)
    (hA : A ∈ Matrix.unitaryGroup Bool ℂ) :
    patternIdealMatrix c cs v ws target A ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  have ht := patternMatrix_unitary c cs v ws hd hw
  have hu := coherentMatrix_unitary c (wireGate N target A) (wireGate_unitary N target A hA)
    (wireGate_preserves_bit c target hct A)
  exact (Matrix.unitaryGroup (Reg N) ℂ).mul_mem ((Matrix.unitaryGroup (Reg N) ℂ).mul_mem ht hu) ht

theorem patternIdealMatrix_preserves_work {N : ℕ} (flag c target : Fin N)
    (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup)
    (hw : cs.length-1 ≤ ws.length) (hfc : flag ≠ c) (hft : flag ≠ target)
    (htw : target ∉ ws) (A : Matrix Bool Bool ℂ) :
    PreservesWork flag ws (patternIdealMatrix c cs v ws target A) := by
  have ht := patternMatrix_preserves_work flag c cs v ws hd hfc hw
  have hu := coherentMatrix_preserves_work flag c ws _ (wireGate_preserves_work flag target ws hft htw A)
  exact preservesWork_mul flag ws _ _ (preservesWork_mul flag ws _ _ ht hu) ht

theorem patternIdealFrame_commutes_selector {q N : ℕ} (label : Fin q → Fin N)
    (flag c target : Fin N) (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (hfc : flag ≠ c) (hft : flag ≠ target) (htw : target ∉ ws)
    (hlc : ∀ i, label i ≠ c) (hlt : ∀ i, label i ≠ target) (A : Matrix Bool Bool ℂ) :
    workMatrix flag ws (patternIdealMatrix c cs v ws target A) * workZeroProjector label flag ws =
      workZeroProjector label flag ws * workMatrix flag ws (patternIdealMatrix c cs v ws target A) := by
  have ht := patternMatrix_preserves_work flag c cs v ws hd hfc hw
  have hu := coherentMatrix_preserves_work flag c ws _ (wireGate_preserves_work flag target ws hft htw A)
  have hc := coherentFrame_commutes_diagonal flag c ws (wireGate N target A) _
    (targetFrame_commutes_zero label flag target ws hlt A)
  change workMatrix flag ws (coherentMatrix c (wireGate N target A)) * workZeroProjector label flag ws =
    workZeroProjector label flag ws * workMatrix flag ws (coherentMatrix c (wireGate N target A)) at hc
  have hp := patternFrame_commutes_selector label flag c cs v ws hd hw hlc
  unfold patternIdealMatrix
  rw [workMatrix_mul flag ws _ _ ht, workMatrix_mul flag ws _ _ hu]
  calc
    _ = workMatrix flag ws (patternMatrix c cs v ws) *
        workMatrix flag ws (coherentMatrix c (wireGate N target A)) *
        (workZeroProjector label flag ws * workMatrix flag ws (patternMatrix c cs v ws)) := by
          rw [Matrix.mul_assoc, hp]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (workZeroProjector label flag ws), hc,
        ← Matrix.mul_assoc, hp]
      simp only [Matrix.mul_assoc]


theorem patternIdealFrame_commutes_extra {N : ℕ}
    (flag c target extra : Fin N) (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (hfc : flag ≠ c) (hft : flag ≠ target) (htw : target ∉ ws)
    (hec : extra ≠ c) (het : extra ≠ target) (A : Matrix Bool Bool ℂ) :
    workMatrix flag ws (patternIdealMatrix c cs v ws target A) * workExtraProjector flag ws extra =
      workExtraProjector flag ws extra * workMatrix flag ws (patternIdealMatrix c cs v ws target A) := by
  have he : workZeroProjector (fun _ : Fin 1 => extra) flag ws = workExtraProjector flag ws extra := by
    unfold workZeroProjector workExtraProjector
    congr 1
    funext x
    have hz : FixedAngle.labelValue (fun _ : Fin 1 => extra) x.val = 0 ↔ x.val extra = false := by
      rw [labelValue_zero_iff]
      simp
    simp only [hz]
  have h := patternIdealFrame_commutes_selector (fun _ : Fin 1 => extra) flag c target cs v ws
    hd hw hfc hft htw (fun _ => hec) (fun _ => het) A
  rwa [he] at h

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
