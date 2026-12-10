import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaStepError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! The complete descending actual half-packet fold is compared with the
same-array ideal fold in the real coefficient Hilbert norm. Each entering
ideal state has the original norm, so the local error telescopes linearly
in the actual number of pivots. This is not a distance between full quantum
unitaries. Negative singleton arrays remain outside the positive-root target. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGlobalError

open Matrix
open BoundaryMajoranaTailData BoundaryMajoranaIdealFold BoundaryMajoranaReferenceElimination
open BoundaryMajoranaActualFold BoundaryMajoranaStepError
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem coeffNorm_sub_triangle {I : Type*} [Fintype I] (u v w : I → ℝ) :
    coeffNorm (u-w) ≤ coeffNorm (u-v)+coeffNorm (v-w) := by
  exact norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 u : EuclideanSpace ℝ I)
    (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem coeffNorm_sub_self {I : Type*} [Fintype I] (u : I → ℝ) :
    coeffNorm (u-u)=0 := by simp [coeffNorm]

theorem idealStep_norm (v : Array ℚ) (j : Fin (v.size-1)) (u : Fin v.size → ℝ) :
    coeffNorm (idealStep v j u)=coeffNorm u := by
  by_cases hm : tailMass v j.val=0
  · rw [idealStep_zero_tail v j u hm]
  · have hp : 0 < (tailMass v j.val:ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (tailMass_nonneg v j.val) (Ne.symm hm))
    have hc : (referenceCos v j.val)^2+(referenceSin v j.val)^2=1 := by
      unfold referenceCos referenceSin
      rw [div_pow,div_pow,← add_div,pair_mass v j,Real.sq_sqrt (le_of_lt hp)]
      exact div_self (ne_of_gt hp)
    change coeffNorm (if tailMass v j.val=0 then u else
      twoCoordinateUpdate (pivotWire v j) (tailWire v j)
        (referenceCos v j.val) (referenceSin v j.val) u)=_
    rw [if_neg hm]
    exact twoCoordinateUpdate_norm _ _ _ _ u (pivot_ne_tail v j) hc

/-- Same finite list, arbitrary entering states; no caller norm/error law. -/
theorem fold_error (v : Array ℚ) (b : ℕ) (ps : List (BoundaryMajoranaTailData.Step v.size))
    (u w : Fin v.size → ℝ) :
    coeffNorm (ps.foldl (fun z p => actualStep v b p.pivot z) u-
      ps.foldl (fun z p => idealStep v p.pivot z) w) ≤
      coeffNorm (u-w)+(ps.length:ℝ)*(4/(2:ℝ)^b)*coeffNorm w := by
  induction ps generalizing u w with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,List.length_cons]
    have ht := ih (actualStep v b p.pivot u) (idealStep v p.pivot w)
    have hlocal : coeffNorm (actualStep v b p.pivot u-idealStep v p.pivot w) ≤
        coeffNorm (u-w)+(4/(2:ℝ)^b)*coeffNorm w := by
      calc
        _ ≤ coeffNorm (actualStep v b p.pivot u-actualStep v b p.pivot w)+
            coeffNorm (actualStep v b p.pivot w-idealStep v p.pivot w) :=
          coeffNorm_sub_triangle _ _ _
        _ = coeffNorm (u-w)+
            coeffNorm (actualStep v b p.pivot w-idealStep v p.pivot w) := by
          rw [← actualStep_sub,actualStep_norm]
        _ ≤ _ := add_le_add le_rfl (actualStep_error v b p.pivot w)
    rw [idealStep_norm] at ht
    have hh := ht.trans (add_le_add hlocal le_rfl)
    push_cast
    nlinarith

private theorem ideal_fold_eq (v : Array ℚ) (b : ℕ) :
    (produce v b).foldl (fun z p => idealStep v p.pivot z) (original v)=
      producedIdealFold v b := by
  unfold producedIdealFold
  congr 1
  funext z p
  dsimp only [stepAt]
  rw [dif_pos p.pivot.isLt]

theorem actualFold_error (v : Array ℚ) (b : ℕ) :
    coeffNorm (actualFold v b-producedIdealFold v b) ≤
      ((v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*coeffNorm (original v) := by
  have hh := fold_error v b (produce v b) (original v) (original v)
  rw [ideal_fold_eq,coeffNorm_sub_self,zero_add] at hh
  simpa only [actualFold,produce,List.length_map,List.length_reverse,List.length_finRange] using hh

theorem original_norm (v : Array ℚ) :
    coeffNorm (original v)=Real.sqrt (tailMass v 0:ℝ) := by
  have hm : (coeffNorm (original v))^2=(tailMass v 0:ℝ) := by
    rw [coeffNorm_sq]
    simpa only [original,BoundaryMajoranaNormData.mass,Rat.cast_sum,Rat.cast_pow]
      using (congrArg (fun q : ℚ => (q:ℝ)) (BoundaryMajoranaNormData.mass_eq_sum v)).symm
  rw [← hm,Real.sqrt_sq (coeffNorm_nonneg _)]

/-- Genuine same-array full-fold elimination error, for every signed input
of length at least two and every finite precision (including b=0). -/
theorem actualFold_elimination_error (v : Array ℚ) (b : ℕ) (hv : 2 ≤ v.size) :
    coeffNorm (actualFold v b-(fun i : Fin v.size =>
      if i.val=0 then Real.sqrt (tailMass v 0:ℝ) else 0)) ≤
      ((v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*Real.sqrt (tailMass v 0:ℝ) := by
  have hh := actualFold_error v b
  rwa [producedIdealFold_eliminates v b hv,original_norm] at hh

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGlobalError
