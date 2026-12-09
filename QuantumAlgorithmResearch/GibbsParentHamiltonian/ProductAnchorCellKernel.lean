module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductAnchorPolynomialCell
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! The explicit anchored frame determines the whole complex commutant.
The number operator used to pin the vacuum is a linear combination of the two
original Z axes and the identity. Nothing projects the physical input. -/
open Matrix
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
set_option maxHeartbeats 1200000

def anchorCellNumber : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if i=j then (match i.val with | 0 => 0 | 3 => 2 | _ => 1) else 0

private theorem anchorNumber_zero_col (u : ℝ) (i : Fin 4) :
    anchorCellFiltered u anchorCellNumber i 0 = 0 := by
  fin_cases i <;> norm_num [anchorCellFiltered,anchorCellNumber,anchorCellBasis,
    Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,Fin.isValue]

private theorem anchorNumber_minor_det (u : ℝ) :
    ((anchorCellFiltered u anchorCellNumber).submatrix Fin.succ Fin.succ).det =
      (261290-25524*u^2+2592*u^6-3060*u^8)/117649 := by
  rw [Matrix.det_fin_three]
  norm_num [anchorCellFiltered,anchorCellNumber,anchorCellBasis,
    Matrix.submatrix,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,Fin.isValue]
  ring

private def anchorWord {K : Type*} [Semiring K] (L R : Matrix (Fin 4) (Fin 4) K)
    (j : Fin 4) : Matrix (Fin 4) (Fin 4) K :=
  match j.val with | 0 => 1 | 1 => L | 2 => R | _ => L*R

private def anchorFrame {K : Type*} [Semiring K] (L R : Matrix (Fin 4) (Fin 4) K) :
    Matrix (Fin 4) (Fin 4) K := fun i j => anchorWord L R j i 0

private theorem anchorFrame_det (u : ℝ) :
    (anchorFrame (anchorCellFiltered u anchorXLeft) (anchorCellFiltered u anchorXRight)).det =
      (anchorCellMinor u).det := by
  let L := anchorCellFiltered u anchorXLeft
  let R := anchorCellFiltered u anchorXRight
  change (anchorFrame L R).det=_
  have hcol (i : Fin 4) : anchorFrame L R i 0 = if i=0 then 1 else 0 := by
    simp [anchorFrame,anchorWord,Matrix.one_apply]
  have hm : (anchorFrame L R).submatrix Fin.succ Fin.succ = anchorCellMinor u := by
    ext i j; fin_cases j <;> rfl
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [hcol,ite_true,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,hm,
    Fin.succ_ne_zero,ite_false,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

private theorem anchorFrame_commutant {Y N L R : Matrix (Fin 4) (Fin 4) ℂ}
    (hzero : ∀ i, N i 0=0) (hpin : IsUnit (N.submatrix Fin.succ Fin.succ))
    (hcyc : IsUnit (anchorFrame L R)) (hN : Commute Y N)
    (hL : Commute Y L) (hR : Commute Y R) : Y = (Y 0 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hz : (N.submatrix Fin.succ Fin.succ).mulVec (fun j => Y j.succ 0) = 0 := by
    funext i
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i.succ 0) hN.eq
    simp only [Matrix.mul_apply,hzero,mul_zero,Finset.sum_const_zero] at h
    rw [Fin.sum_univ_succ,hzero,zero_mul,zero_add] at h
    exact h.symm
  have htail : (fun j : Fin 3 => Y j.succ 0)=0 :=
    Matrix.mulVec_injective_of_isUnit hpin (hz.trans (Matrix.mulVec_zero _).symm)
  have hw (j : Fin 4) : Commute Y (anchorWord L R j) := by
    fin_cases j
    · exact Commute.one_right _
    · exact hL
    · exact hR
    · exact hL.mul_right hR
  apply hcyc.mul_right_cancel
  ext i j
  change (∑ k, Y i k*anchorWord L R j k 0) = _
  have hj := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i 0) (hw j).eq
  change (∑ k, Y i k*anchorWord L R j k 0) = ∑ k, anchorWord L R j i k*Y k 0 at hj
  rw [hj,Fin.sum_univ_succ,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply,smul_eq_mul]
  have htail' (k : Fin 3) : Y k.succ 0=0 := congrFun htail k
  simp only [htail',mul_zero,Finset.sum_const_zero,add_zero,anchorFrame]
  ring

private theorem anchorFrame_map (L R : Matrix (Fin 4) (Fin 4) ℝ) :
    Complex.ofRealHom.mapMatrix (anchorFrame L R) =
      anchorFrame (Complex.ofRealHom.mapMatrix L) (Complex.ofRealHom.mapMatrix R) := by
  ext i j; fin_cases j
  · change ((1 : Matrix (Fin 4) (Fin 4) ℝ) i 0 : ℂ) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i 0
    simp [Matrix.one_apply]; split <;> simp_all
  · rfl
  · rfl
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i 0)
      (map_mul Complex.ofRealHom.mapMatrix L R)

/-- For every finite temperature the exact four-level cell has scalar complex
commutant already for its two filtered X generators and filtered number sum. -/
theorem anchorCell_filtered_commutant {u : ℝ} (hu : 0<u) (hu1 : u≤1)
    (Y : Matrix (Fin 4) (Fin 4) ℂ)
    (hN : Commute Y (Complex.ofRealHom.mapMatrix (anchorCellFiltered u anchorCellNumber)))
    (hL : Commute Y (Complex.ofRealHom.mapMatrix (anchorCellFiltered u anchorXLeft)))
    (hR : Commute Y (Complex.ofRealHom.mapMatrix (anchorCellFiltered u anchorXRight))) :
    Y = Y 0 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  let N := anchorCellFiltered u anchorCellNumber
  let L := anchorCellFiltered u anchorXLeft
  let R := anchorCellFiltered u anchorXRight
  have hminor : 0<(N.submatrix Fin.succ Fin.succ).det := by
    rw [show N=anchorCellFiltered u anchorCellNumber by rfl,anchorNumber_minor_det]
    have h2 := pow_le_pow_left₀ hu.le hu1 2
    have h8 := pow_le_pow_left₀ hu.le hu1 8
    simp only [one_pow] at h2 h8
    nlinarith only [h2,h8,pow_nonneg hu.le 6]
  have hT : 0<(anchorFrame L R).det := by
    rw [show (anchorFrame L R).det=(anchorCellMinor u).det from anchorFrame_det u]
    exact lt_of_lt_of_le (by positivity) (anchorCellMinor_det_lower hu.le hu1)
  apply anchorFrame_commutant (N:=Complex.ofRealHom.mapMatrix N) (L:=Complex.ofRealHom.mapMatrix L)
    (R:=Complex.ofRealHom.mapMatrix R) _ _ _ hN hL hR
  · intro i; change (N i 0 : ℂ)=0; rw [show N i 0=0 from anchorNumber_zero_col u i]; simp
  · change IsUnit (Complex.ofRealHom.mapMatrix (N.submatrix Fin.succ Fin.succ))
    exact ((N.submatrix Fin.succ Fin.succ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hminor.ne')).map _
  · rw [← anchorFrame_map]
    exact ((anchorFrame L R).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hT.ne')).map _

#print axioms anchorCell_filtered_commutant
end QuantumAlgorithmResearch.GibbsParentHamiltonian
