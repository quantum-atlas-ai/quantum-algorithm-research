import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAlgebra
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Real linear combinations of the literal physical X-prefix Majoranas.
No CAR, square identity, or operator norm law is supplied by a caller.
The finite cross terms cancel by BoundaryMajoranaAlgebra.gamma_anticommute.
Self-adjointness and the actual L2 C-star matrix norm then give the exact
coefficient-L2 / operator-norm identity, uniformly in the number of spins.

The statements include n=0. Its Majorana index set is empty and observable
is zero; this is distinct from the original boundary observable Y on zero
spins, which PaidLocalY defines as the empty tensor identity.
No ODE, quantum compilation, measurement, or runtime bound is added here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaLinear

open Matrix BoundaryMajoranaAlgebra
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def observable {n : ℕ} (v : MajoranaIndex n → ℝ) :
    Matrix (Reg n) (Reg n) ℂ := ∑ a,(v a : ℂ) • gamma a

noncomputable def squareMass {n : ℕ} (v : MajoranaIndex n → ℝ) : ℝ := ∑ a,v a^2

theorem squareMass_nonneg {n : ℕ} (v : MajoranaIndex n → ℝ) : 0 ≤ squareMass v :=
  Finset.sum_nonneg (fun a _ => sq_nonneg (v a))

theorem observable_hermitian {n : ℕ} (v : MajoranaIndex n → ℝ) :
    (observable v).IsHermitian := by
  unfold observable Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.conjTranspose_smul,(gamma_hermitian a).eq]
  simp

/-- The actual cross terms vanish as matrices, without a basis-input premise. -/
private theorem weighted_cross {n : ℕ} (v : MajoranaIndex n → ℝ)
    (a b : MajoranaIndex n) (hab : a≠b) :
    ((v a : ℂ) • gamma a)*((v b : ℂ) • gamma b)+
      ((v b : ℂ) • gamma b)*((v a : ℂ) • gamma a)=0 := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (v b : ℂ) (v a : ℂ),← smul_add,gamma_anticommute a b hab]
  simp

/-- Square identity in the original n-spin matrix algebra. -/
theorem observable_square {n : ℕ} (v : MajoranaIndex n → ℝ) :
    observable v*observable v=squareMass v • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  let f (a : MajoranaIndex n) : Matrix (Reg n) (Reg n) ℂ := (v a : ℂ) • gamma a
  have hs (a : MajoranaIndex n) :
      f a*f a=(v a^2 : ℝ) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    simp [f,gamma_square,smul_smul,pow_two]
  have hsum (s : Finset (MajoranaIndex n)) :
      (∑ a ∈ s,f a)*(∑ a ∈ s,f a)=
        (∑ a ∈ s,v a^2) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hcross : f a*(∑ b ∈ s,f b)+(∑ b ∈ s,f b)*f a=0 := by
        rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro b hb
        exact weighted_cross v a b (by intro h; subst b; exact ha hb)
      simp only [Finset.sum_insert ha]
      calc
        (f a+∑ b ∈ s,f b)*(f a+∑ b ∈ s,f b)=
            f a*f a+(∑ b ∈ s,f b)*(∑ b ∈ s,f b)+
              (f a*(∑ b ∈ s,f b)+(∑ b ∈ s,f b)*f a) := by noncomm_ring
        _ = (v a^2+∑ b ∈ s,v b^2) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
          rw [hs,ih,hcross,add_zero,add_smul]
  simpa [observable,squareMass,f] using hsum Finset.univ

theorem observable_sub {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    observable v-observable w=observable (fun a => v a-w a) := by
  unfold observable
  simp only [Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]

theorem difference_square {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    (observable v-observable w)*(observable v-observable w)=
      squareMass (fun a => v a-w a) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  rw [observable_sub,observable_square]

/-- C-star norm, with the L2 operator matrix norm instance fixed above.
Reg n is nonempty even for n=0; no Hilbert-space dimension factor appears. -/
theorem observable_norm_sq {n : ℕ} (v : MajoranaIndex n → ℝ) :
    ‖observable v‖^2=squareMass v := by
  letI : Nonempty (Reg n):=⟨ZeroStr n⟩
  have hh:= (observable_hermitian v).isSelfAdjoint.norm_mul_self
  rw [observable_square,norm_smul,l2_norm_one_eq,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (squareMass_nonneg v)] at hh
  exact hh.symm

theorem observable_norm {n : ℕ} (v : MajoranaIndex n → ℝ) :
    ‖observable v‖=Real.sqrt (squareMass v) := by
  calc
    _ = Real.sqrt (‖observable v‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := congrArg Real.sqrt (observable_norm_sq v)

/-- Exact isometry from the real Euclidean coefficient vector to operator norm. -/
theorem observable_norm_euclidean {n : ℕ} (v : MajoranaIndex n → ℝ) :
    ‖observable v‖=‖(WithLp.toLp 2 v : EuclideanSpace ℝ (MajoranaIndex n))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [observable_norm_sq,EuclideanSpace.real_norm_sq_eq]
  rfl

theorem difference_norm_sq {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    ‖observable v-observable w‖^2=squareMass (fun a => v a-w a) := by
  rw [observable_sub,observable_norm_sq]

theorem difference_norm {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    ‖observable v-observable w‖=Real.sqrt (squareMass (fun a => v a-w a)) := by
  rw [observable_sub,observable_norm]

/-- An explicit coefficient squared-error budget gives its actual physical
operator error, rather than requiring the norm comparison as an input law. -/
theorem difference_norm_le {n : ℕ} (v w : MajoranaIndex n → ℝ) (ε : ℝ)
    (hε : 0≤ε) (hbudget : squareMass (fun a => v a-w a)≤ε^2) :
    ‖observable v-observable w‖≤ε := by
  have hh : ‖observable v-observable w‖^2≤ε^2 := by
    rw [difference_norm_sq]
    exact hbudget
  nlinarith [norm_nonneg (observable v-observable w)]

/-- Uniform full-state bound on arbitrary coherent n-spin inputs. -/
theorem difference_output_error {n : ℕ} (v w : MajoranaIndex n → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec (observable v*ᵥψ-observable w*ᵥψ)‖≤
      Real.sqrt (squareMass (fun a => v a-w a))*‖toEuclidean_fromVec ψ‖ := by
  have hh:=l2_norm_mulVec_fromVec_le (observable v-observable w) ψ
  rw [Matrix.sub_mulVec,difference_norm] at hh
  exact hh

theorem observable_zero_coefficients (n : ℕ) :
    observable (fun _ : MajoranaIndex n => (0:ℝ))=0 := by simp [observable]

/-- Empty Majorana sums are zero, not the empty-tensor boundary observable I. -/
theorem observable_zero_qubits (v : MajoranaIndex 0 → ℝ) : observable v=0 := by
  simp [observable,MajoranaIndex]

theorem squareMass_zero_qubits (v : MajoranaIndex 0 → ℝ) : squareMass v=0 := by
  simp [squareMass,MajoranaIndex]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaLinear
