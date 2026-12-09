import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaActualFold
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIdealFold
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
One actual halfData step versus the original-array ideal reference, on
the complete real coefficient vector. All norms are Euclidean L2 norms,
never bare-function Pi supremum norms. Outside the two real pivot wires
the difference is exactly zero, so its full norm is exactly the complex
Bool-pair norm. The actual_active_square_error theorem then gives the
pair-norm budget and the dimension-free whole-vector corollary.

The public twoCoordinateUpdate_norm/sub helpers are exact algebraic laws.
Their actualStep consumers derive the full circle from the actual finite
halfData circle, without a caller isometry or approximation certificate.
No global product telescope, C0, quantum-unitary approximation, or ODE is
asserted. ActualFold names the same physical word and original-array finite data.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaStepError

open Matrix Qatlib
open BoundaryMajoranaTailData BoundaryMajoranaTailError
open BoundaryMajoranaReferenceElimination BoundaryMajoranaIdealFold TaylorTreeRotation
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The true real coefficient Hilbert norm. -/
noncomputable def coeffNorm {I : Type*} [Fintype I] (u : I → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 u : EuclideanSpace ℝ I)‖

theorem coeffNorm_nonneg {I : Type*} [Fintype I] (u : I → ℝ) : 0 ≤ coeffNorm u :=
  norm_nonneg _

theorem coeffNorm_sq {I : Type*} [Fintype I] (u : I → ℝ) :
    (coeffNorm u)^2=∑ i,u i^2 := by
  simpa only [coeffNorm] using
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u : EuclideanSpace ℝ I)

private theorem sum_sq_split {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) (u : I → ℝ) :
    (∑ i,u i^2)=u a^2+u b^2+
      ∑ i ∈ ((Finset.univ : Finset I).erase a).erase b,u i^2 := by
  have hb : b ∈ (Finset.univ : Finset I).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩
  calc
    _ = u a^2+∑ i ∈ (Finset.univ : Finset I).erase a,u i^2 :=
      (Finset.add_sum_erase _ (fun i => u i^2) (Finset.mem_univ a)).symm
    _ = u a^2+(u b^2+∑ i ∈ ((Finset.univ : Finset I).erase a).erase b,u i^2) := by
      rw [Finset.add_sum_erase _ (fun i => u i^2) hb]
    _ = _ := (add_assoc _ _ _).symm

theorem pairNorm_sq (a b : ℝ) :
    ‖toEuclidean_fromVec (pairVector a b)‖^2=a^2+b^2 := by
  rw [norm_toEuclidean_fromVec_sq]
  simp [pairVector,Complex.norm_real,Real.norm_eq_abs,sq_abs,add_comm]

private theorem pairVector_sub (a b c d : ℝ) :
    pairVector (a-c) (b-d)=pairVector a b-pairVector c d := by
  funext q
  cases q <;> simp [pairVector]

/-- No dimension factor: projecting to two coordinates is a contraction. -/
theorem pairNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) (u : I → ℝ) :
    ‖toEuclidean_fromVec (pairVector (u a) (u b))‖ ≤ coeffNorm u := by
  apply (sq_le_sq₀ (norm_nonneg _) (coeffNorm_nonneg u)).mp
  rw [pairNorm_sq,coeffNorm_sq,sum_sq_split a b hab u]
  have hr : 0 ≤ ∑ i ∈ ((Finset.univ : Finset I).erase a).erase b,u i^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  linarith

/-- A vector supported on exactly these coordinates has the pair norm. -/
theorem coeffNorm_eq_pair_of_outside {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) (u : I → ℝ)
    (hout : ∀ i,i ≠ a → i ≠ b → u i=0) :
    coeffNorm u=‖toEuclidean_fromVec (pairVector (u a) (u b))‖ := by
  apply (sq_eq_sq₀ (coeffNorm_nonneg u) (norm_nonneg _)).mp
  rw [coeffNorm_sq,pairNorm_sq,sum_sq_split a b hab u]
  have hr : (∑ i ∈ ((Finset.univ : Finset I).erase a).erase b,u i^2)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hout i hia hib]
    norm_num
  rw [hr,add_zero]

/-- Generic exact full coefficient update, available to the ideal consumer
as well as the actual finite-packet instantiation below. -/
noncomputable def twoCoordinateUpdate {I : Type*} [DecidableEq I]
    (a b : I) (C S : ℝ) (u : I → ℝ) : I → ℝ :=
  Function.update (Function.update u a (C*u a+S*u b)) b (-S*u a+C*u b)

theorem twoCoordinateUpdate_left {I : Type*} [DecidableEq I]
    (a b : I) (C S : ℝ) (u : I → ℝ) (hab : a ≠ b) :
    twoCoordinateUpdate a b C S u a=C*u a+S*u b := by
  simp only [twoCoordinateUpdate,Function.update_of_ne hab,Function.update_self]

theorem twoCoordinateUpdate_right {I : Type*} [DecidableEq I]
    (a b : I) (C S : ℝ) (u : I → ℝ) :
    twoCoordinateUpdate a b C S u b= -S*u a+C*u b := Function.update_self _ _ _

theorem twoCoordinateUpdate_outside {I : Type*} [DecidableEq I]
    (a b : I) (C S : ℝ) (u : I → ℝ) (i : I) (hia : i ≠ a) (hib : i ≠ b) :
    twoCoordinateUpdate a b C S u i=u i := by
  simp only [twoCoordinateUpdate,Function.update_of_ne hib,Function.update_of_ne hia]

theorem twoCoordinateUpdate_norm {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (C S : ℝ) (u : I → ℝ) (hab : a ≠ b) (hcircle : C^2+S^2=1) :
    coeffNorm (twoCoordinateUpdate a b C S u)=coeffNorm u := by
  apply (sq_eq_sq₀ (coeffNorm_nonneg _) (coeffNorm_nonneg u)).mp
  rw [coeffNorm_sq,coeffNorm_sq,sum_sq_split a b hab (twoCoordinateUpdate a b C S u),
    sum_sq_split a b hab u,twoCoordinateUpdate_left a b C S u hab,twoCoordinateUpdate_right]
  have hp : (C*u a+S*u b)^2+(-S*u a+C*u b)^2=u a^2+u b^2 := by
    calc
      _ = (C^2+S^2)*(u a^2+u b^2) := by ring
      _ = _ := by rw [hcircle,one_mul]
  have hr : (∑ i ∈ ((Finset.univ : Finset I).erase a).erase b,
      twoCoordinateUpdate a b C S u i^2)=
        ∑ i ∈ ((Finset.univ : Finset I).erase a).erase b,u i^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [twoCoordinateUpdate_outside a b C S u i hia hib]
  rw [hp,hr]

theorem twoCoordinateUpdate_sub {I : Type*} [DecidableEq I]
    (a b : I) (C S : ℝ) (u w : I → ℝ) (hab : a ≠ b) :
    twoCoordinateUpdate a b C S (u-w)=
      twoCoordinateUpdate a b C S u-twoCoordinateUpdate a b C S w := by
  funext i
  by_cases hia : i=a
  · subst i
    simp only [Pi.sub_apply,twoCoordinateUpdate_left a b C S (u-w) hab,
      twoCoordinateUpdate_left a b C S u hab,twoCoordinateUpdate_left a b C S w hab]
    ring
  · by_cases hib : i=b
    · subst i
      simp only [Pi.sub_apply,twoCoordinateUpdate_right]
      ring
    · simp only [Pi.sub_apply,twoCoordinateUpdate_outside a b C S (u-w) i hia hib,
        twoCoordinateUpdate_outside a b C S u i hia hib,
        twoCoordinateUpdate_outside a b C S w i hia hib]

private noncomputable def fullCos (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1)) : ℝ :=
  ((halfData v j.val b).1:ℝ)^2-((halfData v j.val b).2:ℝ)^2

private noncomputable def fullSin (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1)) : ℝ :=
  2*((halfData v j.val b).1:ℝ)*((halfData v j.val b).2:ℝ)

private theorem actualStep_eq_update (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) :
    BoundaryMajoranaActualFold.actualStep v b j u=
      twoCoordinateUpdate (pivotWire v j) (tailWire v j) (fullCos v b j) (fullSin v b j) u := rfl

private theorem actual_full_circle (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1)) :
    (fullCos v b j)^2+(fullSin v b j)^2=1 := by
  have hc : ((halfData v j.val b).1:ℝ)^2+((halfData v j.val b).2:ℝ)^2=1 := by
    exact_mod_cast halfData_circle v j.val b
  calc
    _ = (((halfData v j.val b).1:ℝ)^2+((halfData v j.val b).2:ℝ)^2)^2 := by
      unfold fullCos fullSin
      ring
    _ = 1 := by rw [hc]; norm_num

/-- Exact L2 isometry of the actual finite half-packet update. -/
theorem actualStep_norm (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) :
    coeffNorm (BoundaryMajoranaActualFold.actualStep v b j u)=coeffNorm u := by
  rw [actualStep_eq_update]
  exact twoCoordinateUpdate_norm _ _ _ _ u (pivot_ne_tail v j) (actual_full_circle v b j)

theorem actualStep_sub (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u w : Fin v.size → ℝ) :
    BoundaryMajoranaActualFold.actualStep v b j (u-w)=
      BoundaryMajoranaActualFold.actualStep v b j u-BoundaryMajoranaActualFold.actualStep v b j w := by
  simp only [actualStep_eq_update]
  exact twoCoordinateUpdate_sub _ _ _ _ u w (pivot_ne_tail v j)

private theorem difference_outside (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) (i : Fin v.size) (hip : i ≠ pivotWire v j) (hit : i ≠ tailWire v j) :
    (BoundaryMajoranaActualFold.actualStep v b j u-idealStep v j u) i=0 := by
  have hp : i.val ≠ j.val := fun he => hip (Fin.ext he)
  have ht : i.val ≠ j.val+1 := fun he => hit (Fin.ext he)
  change BoundaryMajoranaActualFold.actualStep v b j u i-idealStep v j u i=0
  rw [BoundaryMajoranaActualFold.actualStep_outside v b j u i hip hit,
    idealStep_outside v j u i hp ht,sub_self]

/-- Complete-vector error with the sharper actual pair norm. -/
theorem actualStep_pair_error (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) :
    coeffNorm (BoundaryMajoranaActualFold.actualStep v b j u-idealStep v j u) ≤
      (4/(2:ℝ)^b)*‖toEuclidean_fromVec (pairVector (u (pivotWire v j)) (u (tailWire v j)))‖ := by
  have hpair : pairVector
      ((BoundaryMajoranaActualFold.actualStep v b j u-idealStep v j u) (pivotWire v j))
      ((BoundaryMajoranaActualFold.actualStep v b j u-idealStep v j u) (tailWire v j))=
      (((realRotation (halfData v j.val b)*realRotation (halfData v j.val b))ᴴ-
        (referencePlane v j.val)ᴴ)*ᵥpairVector (u (pivotWire v j)) (u (tailWire v j))) := by
    change pairVector
      (BoundaryMajoranaActualFold.actualStep v b j u (pivotWire v j)-idealStep v j u (pivotWire v j))
      (BoundaryMajoranaActualFold.actualStep v b j u (tailWire v j)-idealStep v j u (tailWire v j))= _
    rw [pairVector_sub,BoundaryMajoranaActualFold.actualStep_pair,idealStep_pair,Matrix.sub_mulVec]
  rw [coeffNorm_eq_pair_of_outside (pivotWire v j) (tailWire v j) (pivot_ne_tail v j)
    _ (difference_outside v b j u),hpair]
  have he := actual_active_square_error v (pivotWire v j) b
  have hm := l2_norm_mulVec_fromVec_le
    ((realRotation (halfData v j.val b)*realRotation (halfData v j.val b))ᴴ-
      (referencePlane v j.val)ᴴ)
    (pairVector (u (pivotWire v j)) (u (tailWire v j)))
  exact hm.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- Actual finite data, original reference, and true complete coefficient
L2 error. No supplied local-error or isometry law is an input. -/
theorem actualStep_error (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) :
    coeffNorm (BoundaryMajoranaActualFold.actualStep v b j u-idealStep v j u) ≤
      (4/(2:ℝ)^b)*coeffNorm u := by
  exact (actualStep_pair_error v b j u).trans
    (mul_le_mul_of_nonneg_left (pairNorm_le _ _ (pivot_ne_tail v j) u) (by positivity))

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaStepError
