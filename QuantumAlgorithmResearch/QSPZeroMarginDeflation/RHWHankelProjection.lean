module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelProjectionModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_hankel_projection_value (d : ℕ) (input : GaussianDyadicArray d) (j : Fin (d+1)) :
    (rhwHankelProjection d input).stages[j.val].value=input.coefficients[j.val].2 ∧
    (rhwHankelProjection d input).output.coefficients[j.val]=((0:ℤ),input.coefficients[j.val].2) := by
  simp only [rhwHankelProjection,Vector.getElem_map,gaussianScanIntAdd,zero_add,and_self]

theorem rhw_hankel_imaginary_error (b : ℕ) (x : GaussianDyadicScalar) (z : ℂ) (hz : z.re=0) :
    ‖gaussianScalarDecode b (0,x.2)-z‖≤‖gaussianScalarDecode b x-z‖ := by
  have hv : gaussianScalarDecode b (0,x.2)=(⟨0,(gaussianScalarDecode b x).im⟩:ℂ) := by
    simp only [gaussianScalarDecode,Int.cast_zero,zero_div]
  have he : (⟨0,(gaussianScalarDecode b x).im⟩:ℂ)-z=Complex.I*((gaussianScalarDecode b x-z).im:ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [hv,he]
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using
    Complex.abs_im_le_norm (gaussianScalarDecode b x-z)

theorem rhw_hankel_projection_fee (d : ℕ) (input : GaussianDyadicArray d) :
    (rhwHankelProjection d input).charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) := by
  let F := fun j : Fin (d+1) => input.coefficients[j.val].1.natAbs.size+input.coefficients[j.val].2.natAbs.size+2
  let Q := fun j : Fin (d+1) =>
    (gaussianScanIntAdd 0 input.coefficients[j.val].2).charge+
      8*(j.val.size+input.coefficients[j.val].2.natAbs.size+
        (gaussianScanIntAdd 0 input.coefficients[j.val].2).value.natAbs.size+4)
  have hpoint (j : Fin (d+1)) : Q j≤64*F j+8*(d+2).size := by
    have hj : j.val.size≤(d+2).size := Nat.size_le_size (by have := j.isLt; omega)
    dsimp only [Q,F,gaussianScanIntAdd]
    norm_num only [Int.natAbs_zero,Nat.size_zero,zero_add]
    omega
  have hsum : (∑ j : Fin (d+1), Q j)≤64*(∑ j : Fin (d+1), F j)+8*((d+1)*(d+2).size) := by
    calc
      _ ≤ ∑ j : Fin (d+1), (64*F j+8*(d+2).size) := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin]; ring
  have hn : (d+1).size≤(d+2).size := Nat.size_le_size (by omega)
  have hns : (d+2).size≤(d+1)*(d+2).size := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [rhwHankelProjection]
  simp only [Vector.getElem_map]
  change 8*(input.precision.size+(d+1).size+8)+(∑ j : Fin (d+1), Q j)≤_
  dsimp only [gaussianArrayPayload]
  change _≤512*(input.precision.size+(∑ j : Fin (d+1), F j)+(d+1)*(d+2).size+input.precision.size+32)
  omega

/-- G558: exact finite projection and its own declared primitive/output cost. -/
theorem rhw_hankel_projection_certificate : ∀ (d : ℕ) (input : GaussianDyadicArray d),
  let p := rhwHankelProjection d input
  p.output.precision=input.precision ∧ p.output.coefficients.toArray.size=d+1 ∧
  (∀ j : Fin (d+1), p.stages[j.val].value=input.coefficients[j.val].2 ∧
    p.output.coefficients[j.val]=((0:ℤ),input.coefficients[j.val].2)) ∧
  (∀ (W : ℕ) (j : Fin (d+1)), GaussianScalarBits input.coefficients[j.val] W →
    GaussianScalarBits p.output.coefficients[j.val] W) ∧
  (∀ (j : Fin (d+1)) (z : ℂ), z.re=0 →
    ‖gaussianScalarDecode p.output.precision p.output.coefficients[j.val]-z‖≤
    ‖gaussianScalarDecode input.precision input.coefficients[j.val]-z‖) ∧
  p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) := by
  intro d input
  refine ⟨rfl,Vector.size_toArray _,rhw_hankel_projection_value d input,?_,?_,rhw_hankel_projection_fee d input⟩
  · intro W j hx
    rw [(rhw_hankel_projection_value d input j).2]
    exact ⟨by simp,hx.2⟩
  · intro j z hz
    rw [(rhw_hankel_projection_value d input j).2]
    exact rhw_hankel_imaginary_error input.precision input.coefficients[j.val] z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
