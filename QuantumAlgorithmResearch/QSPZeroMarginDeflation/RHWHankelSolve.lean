module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def rhwHankelShifted (S : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := LinearMap.id+S

theorem rhw_hankel_real_energy (S : E →ₗ[ℝ] E) (hS : S.adjoint=-S) (x : E) :
    inner ℝ x (x+S x)=‖x‖^2 := by
  have hh := LinearMap.adjoint_inner_right S x x
  rw [hS,LinearMap.neg_apply,inner_neg_right] at hh
  have hsym : inner ℝ (S x) x=inner ℝ x (S x) := real_inner_comm _ _
  have hz : inner ℝ x (S x)=0 := by linarith only [hh,hsym]
  rw [inner_add_right,hz,add_zero,real_inner_self_eq_norm_sq]

theorem rhw_hankel_real_lower (S : E →ₗ[ℝ] E) (hS : S.adjoint=-S) (x : E) : ‖x‖≤‖x+S x‖ := by
  have h := (real_inner_le_norm x (x+S x))
  rw [rhw_hankel_real_energy S hS] at h
  by_cases hz : ‖x‖=0
  · rw [hz]; positivity
  · have hp : 0<‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith only [h,hp]

theorem rhw_hankel_real_bijective (S : E →ₗ[ℝ] E) (hS : S.adjoint=-S) :
    Function.Bijective (rhwHankelShifted S) := by
  have hi : Function.Injective (rhwHankelShifted S) := by
    intro x z hxz
    change x+S x=z+S z at hxz
    have hh := rhw_hankel_real_lower S hS (x-z)
    have he : (x-z)+S (x-z)=0 := by
      rw [map_sub]
      calc
        _ = (x+S x)-(z+S z) := by abel
        _ = 0 := sub_eq_zero.mpr hxz
    rw [he,norm_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

theorem rhw_hankel_real_inverse (S : E →ₗ[ℝ] E) (hS : S.adjoint=-S) (y : E) :
    let x := Function.invFun (rhwHankelShifted S) y
    x+S x=y ∧ ‖x‖≤‖y‖ := by
  have hs := (rhw_hankel_real_bijective S hS).2
  have he := Function.rightInverse_invFun hs y
  change Function.invFun (rhwHankelShifted S) y+S (Function.invFun (rhwHankelShifted S) y)=y at he
  exact ⟨he,by simpa only [he] using rhw_hankel_real_lower S hS (Function.invFun (rhwHankelShifted S) y)⟩

theorem rhw_hankel_first_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (S : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hS : S.adjoint=-S) :
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
    let x := Function.invFun (rhwHankelShifted S) e
    x i=‖x‖^2 ∧ 0<x i ∧ x i≤1 := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let x := Function.invFun (rhwHankelShifted S) e
  have hx := rhw_hankel_real_inverse S hS e
  have he : ‖e‖=1 := by simp [e]
  have hn : x≠0 := by
    intro hz
    have hsolve := hx.1
    change x+S x=e at hsolve
    rw [hz,map_zero,add_zero] at hsolve
    have h0 : e=0 := hsolve.symm
    rw [h0,norm_zero] at he
    norm_num at he
  have hid : x i=‖x‖^2 := by
    have hh := rhw_hankel_real_energy S hS x
    have hs : x+S x=e := hx.1
    rw [hs] at hh
    simpa [e,EuclideanSpace.inner_single_right] using hh
  have hpos : 0<‖x‖ := norm_pos_iff.mpr hn
  have hnorm : ‖x‖≤1 := by simpa only [he] using hx.2
  exact ⟨hid,by rw [hid]; positivity,by rw [hid]; nlinarith only [hnorm,hpos]⟩

theorem rhw_hankel_matrix_symmetric (d k : ℕ) (c : Fin (d+1) → ℝ) :
    (rhwHankelMatrix d k c).transpose=rhwHankelMatrix d k c := by
  ext i j
  have he : j.val+i.val+k=i.val+j.val+k := by omega
  simp only [Matrix.transpose_apply,rhwHankelMatrix,he]

theorem rhw_hankel_block_skew (d k : ℕ) (c : Fin (d+1) → ℝ) :
    (rhwHankelBlock d k c).transpose=-rhwHankelBlock d k c := by
  simp only [rhwHankelBlock,Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg,
    Matrix.transpose_zero,Matrix.transpose_neg,rhw_hankel_matrix_symmetric,neg_neg,neg_zero]

theorem rhw_hankel_linear_skew (d k : ℕ) (c : Fin (d+1) → ℝ) :
    (rhwHankelBlock d k c).toEuclideanLin.adjoint=-(rhwHankelBlock d k c).toEuclideanLin := by
  have he : (rhwHankelBlock d k c).conjTranspose=-rhwHankelBlock d k c := by
    ext i j
    change star (rhwHankelBlock d k c j i)=-(rhwHankelBlock d k c i j)
    simp only [star_trivial]
    exact congrFun (congrFun (rhw_hankel_block_skew d k c) i) j
  rw [←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,he]
  exact map_neg _ _

/-- G559: the actual data define their own symmetric/skew system and unique inverse. -/
theorem rhw_hankel_solve_certificate : ∀ (d k : ℕ) (c : Fin (d+1) → ℝ),
  (rhwHankelMatrix d k c).transpose=rhwHankelMatrix d k c ∧
  (rhwHankelBlock d k c).transpose=-rhwHankelBlock d k c ∧
  Function.Bijective (rhwHankelSystem d k c) ∧
  ∀ y : RHWHankelSpace d k,
    let x := rhwHankelSolve d k c y
    rhwHankelSystem d k c x=y ∧
    (∀ z : RHWHankelSpace d k, rhwHankelSystem d k c z=y → z=x) ∧ ‖x‖≤‖y‖ := by
  intro d k c
  have hs := rhw_hankel_linear_skew d k c
  have hb : Function.Bijective (rhwHankelSystem d k c) := rhw_hankel_real_bijective _ hs
  refine ⟨rhw_hankel_matrix_symmetric d k c,rhw_hankel_block_skew d k c,hb,?_⟩
  intro y
  have hx := rhw_hankel_real_inverse _ hs y
  refine ⟨hx.1,?_,hx.2⟩
  intro z hz
  exact hb.1 (hz.trans hx.1.symm)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
