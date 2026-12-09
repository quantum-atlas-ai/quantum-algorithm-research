import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailError
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
The actual original-array reference plane eliminates its signed original
tail pair. Tail mass recursion and the last-square identity are derived
from TailData's finite sums. Only the first scheduled pivot uses the
signed last coefficient; subsequent entering tails are nonnegative roots.

All roots and beta below are proof-side definitions. The finite packet
producer remains TailData.halfData, with its original exact-array data.
No caller mass value, updated approximate vector, angle, or success law
is used. The final theorem is about the actual TailError.referencePlane,
including its exact-identity zero-tail branch. Its pivot is a real
Fin(v.size-1); empty/singleton arrays get no fabricated endpoint.

No global coefficient fold, physical C0 word, ODE or readout is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReferenceElimination

open Matrix BoundaryMajoranaTailData BoundaryMajoranaTailError
open BoundaryMajoranaGivensData TaylorTreeRotation
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem tailMass_outside (v : Array ℚ) (j : ℕ) (hj : v.size ≤ j) :
    tailMass v j=0 := by
  unfold tailMass
  apply Finset.sum_eq_zero
  intro k _
  have hk := k.isLt
  rw [if_neg (by omega)]

/-- Total recursion, with the existing default-zero out-of-range lookup. -/
theorem tailMass_succ (v : Array ℚ) (j : ℕ) :
    tailMass v j=(coefficient v j)^2+tailMass v (j+1) := by
  by_cases hj : j < v.size
  · have hsplit (k : Fin v.size) :
        (if j ≤ k.val then (coefficient v k.val)^2 else 0)=
          (if k.val=j then (coefficient v j)^2 else 0)+
            (if j+1 ≤ k.val then (coefficient v k.val)^2 else 0) := by
      by_cases hk : k.val=j
      · simp [hk]
      · have he : j ≤ k.val ↔ j+1 ≤ k.val := by omega
        simp [hk,he]
    change (∑ k : Fin v.size,if j ≤ k.val then (coefficient v k.val)^2 else 0)=
      (coefficient v j)^2+
        ∑ k : Fin v.size,if j+1 ≤ k.val then (coefficient v k.val)^2 else 0
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin v.size)]
    · simp
    · intro k _ hk
      have hn : k.val ≠ j := fun h => hk (Fin.ext h)
      simp [hn]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · have hge : v.size ≤ j := Nat.le_of_not_gt hj
    rw [tailMass_outside v j hge,coefficient_outside v j hge,
      tailMass_outside v (j+1) (by omega)]
    norm_num

theorem tailMass_last (v : Array ℚ) (hv : 0 < v.size) :
    tailMass v (v.size-1)=(coefficient v (v.size-1))^2 := by
  rw [tailMass_succ]
  have he : v.size-1+1=v.size := by omega
  rw [he,tailMass_outside v v.size le_rfl,add_zero]

theorem tailMass_succ_real (v : Array ℚ) (j : ℕ) :
    (tailMass v j:ℝ)=(coefficient v j:ℝ)^2+(tailMass v (j+1):ℝ) := by
  exact_mod_cast tailMass_succ v j

private theorem pivot_bounds (v : Array ℚ) (j : Fin (v.size-1)) :
    j.val < v.size ∧ j.val+1 < v.size := by
  have hj := j.isLt
  omega

/-- The first scheduled pair retains the original last sign. Every later
ideal entering tail is the nonnegative norm of the original suffix. -/
noncomputable def beta (v : Array ℚ) (j : ℕ) : ℝ :=
  if j+2=v.size then (coefficient v (v.size-1):ℝ)
  else Real.sqrt (tailMass v (j+1):ℝ)

theorem beta_square (v : Array ℚ) (j : Fin (v.size-1)) :
    (beta v j.val)^2=(tailMass v (j.val+1):ℝ) := by
  by_cases hj : j.val+2=v.size
  · have he : j.val+1=v.size-1 := by omega
    have hv : 0 < v.size := by omega
    rw [beta,if_pos hj,he]
    exact_mod_cast (tailMass_last v hv).symm
  · rw [beta,if_neg hj]
    exact Real.sq_sqrt (by exact_mod_cast tailMass_nonneg v (j.val+1))

theorem pair_mass (v : Array ℚ) (j : Fin (v.size-1)) :
    (coefficient v j.val:ℝ)^2+(beta v j.val)^2=(tailMass v j.val:ℝ) := by
  rw [beta_square]
  exact (tailMass_succ_real v j.val).symm

theorem beta_zero_tail (v : Array ℚ) (j : Fin (v.size-1))
    (ht : tailMass v j.val=0) : beta v j.val=0 := by
  have hnext : tailMass v (j.val+1)=0 := by
    have hh := tailMass_succ v j.val
    have hn := tailMass_nonneg v (j.val+1)
    rw [ht] at hh
    nlinarith [sq_nonneg (coefficient v j.val)]
  have hb : (beta v j.val)^2=0 := by
    rw [beta_square,hnext]
    norm_num
  exact sq_eq_zero_iff.mp hb

private theorem sign_rat_abs (a : ℚ) :
    signReal (decide (a<0))*|(a:ℝ)|=(a:ℝ) := by
  by_cases ha : a<0
  · have hr : (a:ℝ)<0 := by exact_mod_cast ha
    simp [signReal,ha,abs_of_neg hr]
  · have hr : (0:ℝ) ≤ a := by exact_mod_cast (le_of_not_gt ha)
    simp [signReal,ha,abs_of_nonneg hr]

/-- The original cosine sign recovers the signed coefficient, including
zero coefficients. The total division also makes this true on zero tails. -/
theorem signed_cos_ratio (v : Array ℚ) (j : ℕ) :
    signReal (negativeCos v j)*Real.sqrt ((coefficient v j:ℝ)^2/(tailMass v j:ℝ))=
      (coefficient v j:ℝ)/Real.sqrt (tailMass v j:ℝ) := by
  rw [Real.sqrt_div (sq_nonneg (coefficient v j:ℝ)),Real.sqrt_sq_eq_abs]
  calc
    _ = (signReal (negativeCos v j)*|(coefficient v j:ℝ)|)/
        Real.sqrt (tailMass v j:ℝ) := by ring
    _ = _ := by rw [negativeCos,sign_rat_abs]

/-- The exact original last coefficient is signed only at the actual
rightmost pivot, not at every later positive ideal suffix. -/
theorem signed_tail_root (v : Array ℚ) (j : Fin (v.size-1)) :
    signReal (negativeSin v j.val)*Real.sqrt (tailMass v (j.val+1):ℝ)=beta v j.val := by
  by_cases hj : j.val+2=v.size
  · have he : j.val+1=v.size-1 := by omega
    have hv : 0 < v.size := by omega
    have hm : (tailMass v (v.size-1):ℝ)=(coefficient v (v.size-1):ℝ)^2 := by
      exact_mod_cast tailMass_last v hv
    have hs : negativeSin v j.val=decide (coefficient v (v.size-1)<0) := by
      simp only [negativeSin,hj,true_and]
    rw [hs,he,hm,Real.sqrt_sq_eq_abs,beta,if_pos hj]
    exact sign_rat_abs _
  · rw [negativeSin_eq_false_of_not_last v j.val hj,beta,if_neg hj]
    simp only [signReal,Bool.false_eq_true,if_false,one_mul]

/-- This sine quotient is used only on positive tails. Zero tails instead
use the actual referencePlane identity branch. -/
theorem signed_sin_ratio (v : Array ℚ) (j : Fin (v.size-1))
    (ht : 0 < tailMass v j.val) :
    signReal (negativeSin v j.val)*
        Real.sqrt (1-(coefficient v j.val:ℝ)^2/(tailMass v j.val:ℝ))=
      beta v j.val/Real.sqrt (tailMass v j.val:ℝ) := by
  have hm : (0:ℝ) < tailMass v j.val := by exact_mod_cast ht
  have hn : (0:ℝ) ≤ tailMass v (j.val+1) := by
    exact_mod_cast tailMass_nonneg v (j.val+1)
  have hr : 1-(coefficient v j.val:ℝ)^2/(tailMass v j.val:ℝ)=
      (tailMass v (j.val+1):ℝ)/(tailMass v j.val:ℝ) := by
    have he := tailMass_succ_real v j.val
    field_simp [ne_of_gt hm]
    nlinarith
  rw [hr,Real.sqrt_div hn]
  calc
    _ = (signReal (negativeSin v j.val)*Real.sqrt (tailMass v (j.val+1):ℝ))/
        Real.sqrt (tailMass v j.val:ℝ) := by ring
    _ = _ := by rw [signed_tail_root]

theorem referencePlane_positive (v : Array ℚ) (j : Fin (v.size-1))
    (ht : 0 < tailMass v j.val) :
    referencePlane v j.val=planeRotation
      ((coefficient v j.val:ℝ)/Real.sqrt (tailMass v j.val:ℝ))
      (beta v j.val/Real.sqrt (tailMass v j.val:ℝ)) := by
  rw [referencePlane,if_neg (ne_of_gt ht),signed_cos_ratio,signed_sin_ratio v j ht]

noncomputable def pairVector (a b : ℝ) : Qatlib.Foundations.PureStateMath.QState Bool :=
  fun q => if q then (b:ℂ) else (a:ℂ)

private theorem plane_eliminates_pair (a b m : ℝ) (hm : 0 < m) (hs : m=a^2+b^2) :
    (planeRotation (a/Real.sqrt m) (b/Real.sqrt m))ᴴ*ᵥpairVector a b=
      pairVector (Real.sqrt m) 0 := by
  have hr : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsq := Real.sq_sqrt hm.le
  have hfirst : (a/Real.sqrt m)*a+(b/Real.sqrt m)*b=Real.sqrt m := by
    field_simp [ne_of_gt hr]
    nlinarith
  have hcfirst : ((a / Real.sqrt m : ℝ) : ℂ)*(a:ℂ)+
      ((b / Real.sqrt m : ℝ) : ℂ)*(b:ℂ)=(Real.sqrt m:ℂ) := by
    exact_mod_cast hfirst
  have hcsecond : -((b / Real.sqrt m : ℝ) : ℂ)*(a:ℂ)+
      ((a / Real.sqrt m : ℝ) : ℂ)*(b:ℂ)=0 := by
    push_cast
    ring
  funext q
  cases q
  · simpa [pairVector,planeRotation,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,add_comm] using hcfirst
  · simpa [pairVector,planeRotation,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,add_comm] using hcsecond

/-- Actual Array reference consumer: exact active elimination of the
original signed pair, including every zero-tail and last-sign branch. -/
theorem referencePlane_eliminates_pair (v : Array ℚ) (j : Fin (v.size-1)) :
    (referencePlane v j.val)ᴴ*ᵥ
      pairVector (coefficient v j.val:ℝ) (beta v j.val)=
        pairVector (Real.sqrt (tailMass v j.val:ℝ)) 0 := by
  by_cases ht : tailMass v j.val=0
  · have hc : coefficient v j.val=0 :=
      coefficient_eq_zero_of_tail_zero v j.val ht ⟨j.val,(pivot_bounds v j).1⟩ le_rfl
    have hb := beta_zero_tail v j ht
    rw [referencePlane,if_pos ht,Matrix.conjTranspose_one,Matrix.one_mulVec,hc,hb,ht]
    simp
  · have hp : 0 < tailMass v j.val :=
      lt_of_le_of_ne (tailMass_nonneg v j.val) (Ne.symm ht)
    rw [referencePlane_positive v j hp]
    exact plane_eliminates_pair _ _ _ (by exact_mod_cast hp) (pair_mass v j).symm

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReferenceElimination
