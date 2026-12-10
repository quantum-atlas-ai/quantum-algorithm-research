import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaLinear
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
Physical two-Majorana rotations and their exact real coefficient-plane action.
Every gamma is the literal Pauli word already defined in Algebra. The CAR,
adjoints and squares used here are proved physical matrix identities, not
caller-supplied representation laws. The rotation matrix is proof-side;
no finite quantum-word construction is claimed by this file.

The actual coefficient-plane matrix is [[c^2-s^2,2cs],[-2cs,c^2-s^2]].
The observable theorem updates exactly those two coefficients and keeps
every other physical Majorana coefficient unchanged. No statement equates
coefficient-plane approximation error with whole quantum-unitary error.
There is no endpoint index at n=0. No elimination schedule or ODE is added.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPlaneAction

open Matrix BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def bivector {n : ℕ} (a b : MajoranaIndex n) : Matrix (Reg n) (Reg n) ℂ :=
  gamma a*gamma b

noncomputable def rotation {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ) :
    Matrix (Reg n) (Reg n) ℂ := (c:ℂ) • 1+(s:ℂ) • bivector a b

theorem bivector_adjoint {n : ℕ} (a b : MajoranaIndex n) (hab : a≠b) :
    (bivector a b)ᴴ= -bivector a b := by
  change (gamma a*gamma b)ᴴ= -(gamma a*gamma b)
  rw [Matrix.conjTranspose_mul,(gamma_hermitian a).eq,(gamma_hermitian b).eq]
  exact gamma_anticommute b a hab.symm

theorem bivector_square {n : ℕ} (a b : MajoranaIndex n) (hab : a≠b) :
    bivector a b*bivector a b= -(1 : Matrix (Reg n) (Reg n) ℂ) := by
  change (gamma a*gamma b)*(gamma a*gamma b)= -1
  calc
    _ = gamma a*(gamma b*gamma a)*gamma b := by simp only [Matrix.mul_assoc]
    _ = gamma a*(-(gamma a*gamma b))*gamma b := by rw [gamma_anticommute b a hab.symm]
    _ = -((gamma a*gamma a)*(gamma b*gamma b)) := by noncomm_ring
    _ = _ := by rw [gamma_square,gamma_square,Matrix.one_mul]

theorem a_mul_bivector {n : ℕ} (a b : MajoranaIndex n) : gamma a*bivector a b=gamma b := by
  change gamma a*(gamma a*gamma b)=gamma b
  rw [← Matrix.mul_assoc,gamma_square,Matrix.one_mul]

theorem bivector_mul_b {n : ℕ} (a b : MajoranaIndex n) : bivector a b*gamma b=gamma a := by
  change (gamma a*gamma b)*gamma b=gamma a
  rw [Matrix.mul_assoc,gamma_square,Matrix.mul_one]

theorem bivector_mul_a {n : ℕ} (a b : MajoranaIndex n) (hab : a≠b) :
    bivector a b*gamma a= -gamma b := by
  change (gamma a*gamma b)*gamma a= -gamma b
  rw [gamma_anticommute a b hab,neg_mul,Matrix.mul_assoc,gamma_square,Matrix.mul_one]

theorem b_mul_bivector {n : ℕ} (a b : MajoranaIndex n) (hab : a≠b) :
    gamma b*bivector a b= -gamma a := by
  change gamma b*(gamma a*gamma b)= -gamma a
  rw [← Matrix.mul_assoc,gamma_anticommute b a hab.symm,neg_mul,
    Matrix.mul_assoc,gamma_square,Matrix.mul_one]

theorem bivector_sandwich_a {n : ℕ} (a b : MajoranaIndex n) (hab : a≠b) :
    bivector a b*gamma a*bivector a b=gamma a := by
  rw [bivector_mul_a a b hab,neg_mul,b_mul_bivector a b hab,neg_neg]

theorem bivector_sandwich_b {n : ℕ} (a b : MajoranaIndex n) :
    bivector a b*gamma b*bivector a b=gamma b := by
  rw [bivector_mul_b,a_mul_bivector]

theorem bivector_commutes_gamma {n : ℕ} (a b k : MajoranaIndex n)
    (hka : k≠a) (hkb : k≠b) : bivector a b*gamma k=gamma k*bivector a b := by
  change (gamma a*gamma b)*gamma k=gamma k*(gamma a*gamma b)
  calc
    _ = gamma a*(gamma b*gamma k) := Matrix.mul_assoc _ _ _
    _ = gamma a*(-(gamma k*gamma b)) := by rw [gamma_anticommute b k hkb.symm]
    _ = -(gamma a*gamma k)*gamma b := by noncomm_ring
    _ = -(-(gamma k*gamma a))*gamma b := by rw [gamma_anticommute a k hka.symm]
    _ = _ := by simp only [neg_neg,Matrix.mul_assoc]

theorem bivector_sandwich_other {n : ℕ} (a b k : MajoranaIndex n) (hab : a≠b)
    (hka : k≠a) (hkb : k≠b) : bivector a b*gamma k*bivector a b= -gamma k := by
  rw [bivector_commutes_gamma a b k hka hkb,Matrix.mul_assoc,bivector_square a b hab,
    mul_neg,Matrix.mul_one]

theorem rotation_adjoint {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ) (hab : a≠b) :
    (rotation a b c s)ᴴ=(c:ℂ) • 1-(s:ℂ) • bivector a b := by
  simp [rotation,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    bivector_adjoint a b hab,sub_eq_add_neg]

theorem rotation_adjoint_eq {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ) (hab : a≠b) :
    (rotation a b c s)ᴴ=rotation a b c (-s) := by
  rw [rotation_adjoint a b c s hab]
  simp [rotation,sub_eq_add_neg]

private theorem minus_plus {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (c s : ℂ) (hB : B*B= -1) :
    (c • 1-s • B)*(c • 1+s • B)=(c*c+s*s) • (1 : Matrix I I ℂ) := by
  simp only [sub_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,smul_smul,hB,smul_neg]
  module

theorem rotation_unitary {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (hab : a≠b) (hcircle : c^2+s^2=1) :
    rotation a b c s ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,rotation_adjoint a b c s hab]
  change ((c:ℂ) • 1-(s:ℂ) • bivector a b)*
    ((c:ℂ) • 1+(s:ℂ) • bivector a b)=1
  rw [minus_plus _ _ _ (bivector_square a b hab)]
  have hcR : c*c+s*s=1:=by simpa only [pow_two] using hcircle
  have hc : (c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ)=1:=by exact_mod_cast hcR
  rw [hc,one_smul]

theorem rotation_norm {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (hab : a≠b) (hcircle : c^2+s^2=1) : ‖rotation a b c s‖=1 :=
  CStarRing.norm_of_mem_unitary (rotation_unitary a b c s hab hcircle)

private theorem sandwich_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (B X : Matrix I I ℂ) (c s : ℂ) :
    (c • 1+s • B)*X*(c • 1-s • B)=
      (c*c) • X+(s*c) • (B*X)-(c*s) • (X*B)-(s*s) • (B*X*B) := by
  simp only [add_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,smul_smul]
  module

/-- These endpoint formulas are algebraic, even before imposing the circle. -/
theorem conjugate_a {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ) (hab : a≠b) :
    rotation a b c s*gamma a*(rotation a b c s)ᴴ=
      ((c^2-s^2:ℝ):ℂ) • gamma a-((2*c*s:ℝ):ℂ) • gamma b := by
  rw [rotation_adjoint a b c s hab]
  change ((c:ℂ) • 1+(s:ℂ) • bivector a b)*gamma a*
    ((c:ℂ) • 1-(s:ℂ) • bivector a b)=_
  rw [sandwich_expansion,bivector_sandwich_a a b hab,bivector_mul_a a b hab,a_mul_bivector]
  push_cast
  module

theorem conjugate_b {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ) (hab : a≠b) :
    rotation a b c s*gamma b*(rotation a b c s)ᴴ=
      ((2*c*s:ℝ):ℂ) • gamma a+((c^2-s^2:ℝ):ℂ) • gamma b := by
  rw [rotation_adjoint a b c s hab]
  change ((c:ℂ) • 1+(s:ℂ) • bivector a b)*gamma b*
    ((c:ℂ) • 1-(s:ℂ) • bivector a b)=_
  rw [sandwich_expansion,bivector_sandwich_b,bivector_mul_b,b_mul_bivector a b hab]
  push_cast
  module

theorem conjugate_other {n : ℕ} (a b k : MajoranaIndex n) (c s : ℝ)
    (hab : a≠b) (hcircle : c^2+s^2=1) (hka : k≠a) (hkb : k≠b) :
    rotation a b c s*gamma k*(rotation a b c s)ᴴ=gamma k := by
  rw [rotation_adjoint a b c s hab]
  change ((c:ℂ) • 1+(s:ℂ) • bivector a b)*gamma k*
    ((c:ℂ) • 1-(s:ℂ) • bivector a b)=_
  rw [sandwich_expansion,bivector_sandwich_other a b k hab hka hkb,
    bivector_commutes_gamma a b k hka hkb]
  have hcR : c*c+s*s=1:=by simpa only [pow_two] using hcircle
  have hc : (c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ)=1:=by exact_mod_cast hcR
  calc
    _ = ((c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ)) • gamma k := by module
    _ = _ := by rw [hc,one_smul]

/-- A finite real coefficient update. Only a and b are changed. -/
def updateCoefficients {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (v : MajoranaIndex n → ℝ) : MajoranaIndex n → ℝ :=
  Function.update
    (Function.update v a ((c^2-s^2)*v a+(2*c*s)*v b))
    b (-(2*c*s)*v a+(c^2-s^2)*v b)

theorem update_a {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (v : MajoranaIndex n → ℝ) (hab : a≠b) :
    updateCoefficients a b c s v a=(c^2-s^2)*v a+(2*c*s)*v b := by
  simp only [updateCoefficients,Function.update_of_ne hab,Function.update_self]

theorem update_b {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (v : MajoranaIndex n → ℝ) :
    updateCoefficients a b c s v b= -(2*c*s)*v a+(c^2-s^2)*v b := Function.update_self _ _ _

theorem update_other {n : ℕ} (a b k : MajoranaIndex n) (c s : ℝ)
    (v : MajoranaIndex n → ℝ) (hka : k≠a) (hkb : k≠b) :
    updateCoefficients a b c s v k=v k := by
  simp only [updateCoefficients,Function.update_of_ne hkb,Function.update_of_ne hka]

private theorem split_two {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    (a b : I) (hab : a≠b) (f : I → M) :
    (∑ k,f k)=f a+f b+∑ k ∈ (Finset.univ.erase a).erase b,f k := by
  have hb : b∈(Finset.univ : Finset I).erase a:=Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩
  calc
    _ = f a+∑ k ∈ (Finset.univ : Finset I).erase a,f k :=
      (Finset.add_sum_erase _ f (Finset.mem_univ a)).symm
    _ = f a+(f b+∑ k ∈ ((Finset.univ : Finset I).erase a).erase b,f k) := by
      rw [Finset.add_sum_erase _ f hb]
    _ = _ := (add_assoc _ _ _).symm

private theorem observable_conjugation_sum {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (v : MajoranaIndex n → ℝ) :
    rotation a b c s*observable v*(rotation a b c s)ᴴ=
      ∑ k,(v k:ℂ) • (rotation a b c s*gamma k*(rotation a b c s)ᴴ) := by
  unfold observable
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- Exact complete conjugation of the original physical observable. -/
theorem conjugate_observable {n : ℕ} (a b : MajoranaIndex n) (c s : ℝ)
    (v : MajoranaIndex n → ℝ) (hab : a≠b) (hcircle : c^2+s^2=1) :
    rotation a b c s*observable v*(rotation a b c s)ᴴ=
      observable (updateCoefficients a b c s v) := by
  rw [observable_conjugation_sum]
  rw [split_two a b hab (fun k => (v k:ℂ) •
    (rotation a b c s*gamma k*(rotation a b c s)ᴴ))]
  unfold observable
  rw [split_two a b hab (fun k => (updateCoefficients a b c s v k:ℂ) • gamma k)]
  rw [conjugate_a a b c s hab,conjugate_b a b c s hab,update_a a b c s v hab,update_b]
  have hrest :
      (∑ k ∈ (Finset.univ.erase a).erase b,(v k:ℂ) •
        (rotation a b c s*gamma k*(rotation a b c s)ᴴ))=
      ∑ k ∈ (Finset.univ.erase a).erase b,(updateCoefficients a b c s v k:ℂ) • gamma k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkb : k≠b:=(Finset.mem_erase.mp hk).1
    have hka : k≠a:=(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [conjugate_other a b k c s hab hcircle hka hkb,update_other a b k c s v hka hkb]
  rw [hrest]
  push_cast
  module

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPlaneAction
