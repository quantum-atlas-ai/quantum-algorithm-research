import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReferenceElimination
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
Descending ideal coefficient elimination for the same actual rational array.
The full coefficient step uses original-array cosine/sine ratios, with the
actual zero-tail identity branch. Its two coordinates equal the action of
TailError.referencePlane-adjoint; all other coordinates are unchanged.

The ideal entering state at the last array coordinate is the ORIGINAL
signed vector. Later entering tails are the nonnegative original suffix
roots. A uniform state-boundary step theorem proves the descending fold.
The finite range order is identified with actual TailData.produce pivots.
The final positive-root target requires size>=2: a negative singleton has
no step and must not be silently made positive.

These are proof-side ideal coefficients only. No approximately updated
array is read to select angles, no elimination law is an input, and no
actual approximation telescope, C0 word, or ODE claim is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIdealFold

open Matrix BoundaryMajoranaTailData BoundaryMajoranaTailError
open BoundaryMajoranaReferenceElimination TaylorTreeRotation
open scoped Classical BigOperators Matrix.Norms.L2Operator

def pivotWire (v : Array ℚ) (j : Fin (v.size-1)) : Fin v.size :=
  ⟨j.val,by have hj := j.isLt; omega⟩

def tailWire (v : Array ℚ) (j : Fin (v.size-1)) : Fin v.size :=
  ⟨j.val+1,by have hj := j.isLt; omega⟩

theorem pivot_ne_tail (v : Array ℚ) (j : Fin (v.size-1)) : pivotWire v j ≠ tailWire v j := by
  intro he
  have hh := congrArg Fin.val he
  change j.val=j.val+1 at hh
  omega

noncomputable def referenceCos (v : Array ℚ) (j : ℕ) : ℝ :=
  (coefficient v j:ℝ)/Real.sqrt (tailMass v j:ℝ)

noncomputable def referenceSin (v : Array ℚ) (j : ℕ) : ℝ :=
  beta v j/Real.sqrt (tailMass v j:ℝ)

/-- Complete real coefficient update. The ratios read only original v. -/
noncomputable def idealStep (v : Array ℚ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) : Fin v.size → ℝ :=
  if tailMass v j.val=0 then u else
    Function.update
      (Function.update u (pivotWire v j)
        (referenceCos v j.val*u (pivotWire v j)+referenceSin v j.val*u (tailWire v j)))
      (tailWire v j)
      (-referenceSin v j.val*u (pivotWire v j)+referenceCos v j.val*u (tailWire v j))

theorem idealStep_zero_tail (v : Array ℚ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) (ht : tailMass v j.val=0) : idealStep v j u=u :=
  if_pos ht

theorem idealStep_outside (v : Array ℚ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) (i : Fin v.size)
    (hip : i.val ≠ j.val) (hit : i.val ≠ j.val+1) : idealStep v j u i=u i := by
  have hp : i ≠ pivotWire v j := fun he => hip (congrArg Fin.val he)
  have ht : i ≠ tailWire v j := fun he => hit (congrArg Fin.val he)
  by_cases hm : tailMass v j.val=0
  · rw [idealStep_zero_tail v j u hm]
  · simp only [idealStep,if_neg hm,Function.update_of_ne hp,Function.update_of_ne ht]

private theorem plane_adjoint_pair (c s a b : ℝ) :
    (planeRotation c s)ᴴ*ᵥpairVector a b=pairVector (c*a+s*b) (-s*a+c*b) := by
  funext q
  cases q <;>
    simp [planeRotation,pairVector,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,add_comm]

/-- The actual Array reference plane, on both full-vector coordinates. -/
theorem idealStep_pair (v : Array ℚ) (j : Fin (v.size-1)) (u : Fin v.size → ℝ) :
    pairVector (idealStep v j u (pivotWire v j)) (idealStep v j u (tailWire v j))=
      (referencePlane v j.val)ᴴ*ᵥpairVector (u (pivotWire v j)) (u (tailWire v j)) := by
  by_cases ht : tailMass v j.val=0
  · rw [idealStep_zero_tail v j u ht,referencePlane,if_pos ht,
      Matrix.conjTranspose_one,Matrix.one_mulVec]
  · have hp : 0 < tailMass v j.val :=
      lt_of_le_of_ne (tailMass_nonneg v j.val) (Ne.symm ht)
    rw [referencePlane_positive v j hp,plane_adjoint_pair]
    simp only [idealStep,if_neg ht,Function.update_of_ne (pivot_ne_tail v j),
      Function.update_self,referenceCos,referenceSin]

noncomputable def original (v : Array ℚ) : Fin v.size → ℝ :=
  fun i => (coefficient v i.val:ℝ)

/-- Last-boundary state is the signed original array. Below it, exactly
one original suffix has been replaced by its nonnegative norm. -/
noncomputable def idealState (v : Array ℚ) (k : ℕ) : Fin v.size → ℝ :=
  if k=v.size-1 then original v else
    fun i => if i.val < k then (coefficient v i.val:ℝ)
      else if i.val=k then Real.sqrt (tailMass v k:ℝ) else 0

theorem idealState_top (v : Array ℚ) : idealState v (v.size-1)=original v :=
  if_pos rfl

private theorem entering_pair (v : Array ℚ) (j : Fin (v.size-1)) :
    pairVector (idealState v (j.val+1) (pivotWire v j))
      (idealState v (j.val+1) (tailWire v j))=
        pairVector (coefficient v j.val:ℝ) (beta v j.val) := by
  by_cases hj : j.val+1=v.size-1
  · have hlast : j.val+2=v.size := by have hjlt := j.isLt; omega
    simp only [idealState,if_pos hj,original,pivotWire,tailWire,beta,if_pos hlast]
    rw [hj]
  · have hlast : j.val+2 ≠ v.size := by omega
    simp [idealState,hj,pivotWire,tailWire,beta,hlast]

private theorem state_pivot (v : Array ℚ) (j : Fin (v.size-1)) :
    idealState v j.val (pivotWire v j)=Real.sqrt (tailMass v j.val:ℝ) := by
  have hj : j.val ≠ v.size-1 := by have hjlt := j.isLt; omega
  simp [idealState,hj,pivotWire]

private theorem state_tail (v : Array ℚ) (j : Fin (v.size-1)) :
    idealState v j.val (tailWire v j)=0 := by
  have hj : j.val ≠ v.size-1 := by have hjlt := j.isLt; omega
  simp only [idealState,if_neg hj,tailWire]
  rw [if_neg (by omega : ¬(j.val+1 < j.val)),if_neg (by omega : j.val+1 ≠ j.val)]

private theorem state_outside (v : Array ℚ) (j : Fin (v.size-1)) (i : Fin v.size)
    (hip : i.val ≠ j.val) (hit : i.val ≠ j.val+1) :
    idealState v (j.val+1) i=idealState v j.val i := by
  have hj : j.val ≠ v.size-1 := by have hjlt := j.isLt; omega
  by_cases htop : j.val+1=v.size-1
  · have hi : i.val < j.val := by have hi := i.isLt; have hjlt := j.isLt; omega
    simp only [idealState,if_pos htop,if_neg hj,original,if_pos hi]
  · by_cases hi : i.val < j.val
    · have hi' : i.val < j.val+1 := by omega
      simp only [idealState,if_neg htop,if_neg hj,if_pos hi,if_pos hi']
    · have hi' : ¬i.val < j.val+1 := by omega
      simp only [idealState,if_neg htop,if_neg hj,if_neg hi,if_neg hi',if_neg hip,if_neg hit]

/-- One exact shift of the original-tail invariant; no step-success law
is supplied. The rightmost signed case is handled by entering_pair. -/
theorem idealStep_state (v : Array ℚ) (j : Fin (v.size-1)) :
    idealStep v j (idealState v (j.val+1))=idealState v j.val := by
  have hp : pairVector
      (idealStep v j (idealState v (j.val+1)) (pivotWire v j))
      (idealStep v j (idealState v (j.val+1)) (tailWire v j))=
        pairVector (Real.sqrt (tailMass v j.val:ℝ)) 0 := by
    rw [idealStep_pair,entering_pair,referencePlane_eliminates_pair]
  have hleft : idealStep v j (idealState v (j.val+1)) (pivotWire v j)=
      Real.sqrt (tailMass v j.val:ℝ) := by
    simpa [pairVector] using congrArg (fun ψ : Qatlib.Foundations.PureStateMath.QState Bool => (ψ false).re) hp
  have hright : idealStep v j (idealState v (j.val+1)) (tailWire v j)=0 := by
    simpa [pairVector] using congrArg (fun ψ : Qatlib.Foundations.PureStateMath.QState Bool => (ψ true).re) hp
  funext i
  by_cases hip : i.val=j.val
  · have he : i=pivotWire v j := Fin.ext hip
    rw [he,hleft,state_pivot]
  · by_cases hit : i.val=j.val+1
    · have he : i=tailWire v j := Fin.ext hit
      rw [he,hright,state_tail]
    · rw [idealStep_outside v j _ i hip hit,state_outside v j i hip hit]

/-- Total natural-index reader for a reversed List.range schedule. Only a
proved in-range branch constructs a finite pivot. -/
noncomputable def stepAt (v : Array ℚ) (j : ℕ) (u : Fin v.size → ℝ) : Fin v.size → ℝ :=
  if hj : j < v.size-1 then idealStep v ⟨j,hj⟩ u else u

theorem stepAt_state (v : Array ℚ) (j : ℕ) (hj : j < v.size-1) :
    stepAt v j (idealState v (j+1))=idealState v j := by
  rw [stepAt,dif_pos hj]
  exact idealStep_state v ⟨j,hj⟩

private theorem fold_state (v : Array ℚ) : ∀ k : ℕ,k ≤ v.size-1 →
    (List.range k).reverse.foldl (fun u j => stepAt v j u) (idealState v k)=idealState v 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [stepAt_state v k (by omega)]
    exact ih (by omega)

noncomputable def idealFold (v : Array ℚ) : Fin v.size → ℝ :=
  (List.range (v.size-1)).reverse.foldl (fun u j => stepAt v j u) (original v)

/-- The positive norm target genuinely needs size>=2. A negative singleton
has no pivot and is deliberately outside this conclusion. -/
theorem idealFold_eliminates (v : Array ℚ) (hv : 2 ≤ v.size) :
    idealFold v=(fun i : Fin v.size =>
      if i.val=0 then Real.sqrt (tailMass v 0:ℝ) else 0) := by
  have hh := fold_state v (v.size-1) le_rfl
  rw [idealState_top] at hh
  change idealFold v=idealState v 0 at hh
  rw [hh]
  have hz : (0:ℕ) ≠ v.size-1 := by omega
  funext i
  simp [idealState,hz]

private theorem finRange_values (d : ℕ) : (List.finRange d).map Fin.val=List.range d := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Exact connection to the existing finite producer's original pivot
order, independent of payload precision and without modulo addressing. -/
theorem produce_pivot_values (v : Array ℚ) (b : ℕ) :
    (produce v b).map (fun p => p.pivot.val)=(List.range (v.size-1)).reverse := by
  rw [produce,List.map_map]
  change (List.finRange (v.size-1)).reverse.map Fin.val=(List.range (v.size-1)).reverse
  rw [List.map_reverse,finRange_values]

noncomputable def producedIdealFold (v : Array ℚ) (b : ℕ) : Fin v.size → ℝ :=
  (produce v b).foldl (fun u p => stepAt v p.pivot.val u) (original v)

theorem producedIdealFold_eq (v : Array ℚ) (b : ℕ) : producedIdealFold v b=idealFold v := by
  have hh := List.foldl_map (f:=fun p : BoundaryMajoranaTailData.Step v.size => p.pivot.val)
    (g:=fun u j => stepAt v j u) (l:=produce v b) (init:=original v)
  rw [produce_pivot_values] at hh
  exact hh.symm

/-- Same-array, actual-producer-order ideal elimination. No caller tail
invariant, mass certificate, or final-success premise occurs. -/
theorem producedIdealFold_eliminates (v : Array ℚ) (b : ℕ) (hv : 2 ≤ v.size) :
    producedIdealFold v b=(fun i : Fin v.size =>
      if i.val=0 then Real.sqrt (tailMass v 0:ℝ) else 0) := by
  rw [producedIdealFold_eq]
  exact idealFold_eliminates v hv

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIdealFold
