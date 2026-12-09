import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOrthogonal
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Orthogonal real combinations of the actual full-register Majoranas.
The CAR is derived from the literal Jordan--Wigner matrices, rather than
postulated for a replacement Clifford representation. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem combination_hermitian {n : ℕ} (v : MajoranaIndex n → ℝ) :
    (majoranaCombination v)ᴴ = majoranaCombination v := by
  simp only [majoranaCombination, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, star_trivial, majorana_hermitian]

/-- Bilinear CAR for arbitrary real combinations in the original register. -/
theorem combination_car {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    majoranaCombination v * majoranaCombination w +
      majoranaCombination w * majoranaCombination v =
        (2 * ∑ p, v p * w p) • (1 : Register n) := by
  calc
    _ = ∑ q, w q • (majoranaCombination v * majorana q +
        majorana q * majoranaCombination v) := by
      change majoranaCombination v * (∑ q, w q • majorana q) +
        (∑ q, w q • majorana q) * majoranaCombination v = _
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
    _ = _ := by
      simp_rw [majorana_combination_car, smul_smul]
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      ring

/-- Columns of Q as actual Majorana combinations. No orientation is required. -/
def frameMajorana {n : ℕ} (Q : SingleParticle n) (p : MajoranaIndex n) : Register n :=
  majoranaCombination (fun r => Q r p)

theorem frameMajorana_hermitian {n : ℕ} (Q : SingleParticle n) (p : MajoranaIndex n) :
    (frameMajorana Q p)ᴴ = frameMajorana Q p := combination_hermitian _

theorem frameMajorana_car {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (p q : MajoranaIndex n) :
    frameMajorana Q p * frameMajorana Q q + frameMajorana Q q * frameMajorana Q p =
      if p = q then (2 : ℝ) • (1 : Register n) else 0 := by
  have he := congrArg (fun M : SingleParticle n => M p q) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at he
  rw [frameMajorana, frameMajorana, combination_car, he]
  by_cases h : p = q <;> simp [h]

theorem frameMajorana_square {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (p : MajoranaIndex n) : frameMajorana Q p * frameMajorana Q p = 1 := by
  have h := frameMajorana_car Q hQ p p
  have he : (2 : ℝ) • (frameMajorana Q p * frameMajorana Q p) =
      (2 : ℝ) • (1 : Register n) := by simpa only [if_true, two_smul] using h
  exact (smul_right_injective (Register n) (by norm_num : (2 : ℝ) ≠ 0)) he

theorem frameMajorana_anticommute {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (p q : MajoranaIndex n) (hpq : p ≠ q) :
    frameMajorana Q p * frameMajorana Q q = -(frameMajorana Q q * frameMajorana Q p) := by
  have h := frameMajorana_car Q hQ p q
  rw [if_neg hpq] at h
  exact eq_neg_of_add_eq_zero_left h


/-- Commuting physical Hermitian involutions attached to each orthogonal pair. -/
def frameSign {n : ℕ} (Q : SingleParticle n) (j : Fin n) : Register n :=
  Complex.I • (frameMajorana Q (j,false) * frameMajorana Q (j,true))

theorem frameSign_hermitian {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (j : Fin n) : (frameSign Q j)ᴴ = frameSign Q j := by
  simp only [frameSign, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    frameMajorana_hermitian, Complex.star_def, Complex.conj_I]
  rw [frameMajorana_anticommute Q hQ (j,true) (j,false) (by simp)]
  simp

theorem frameSign_square {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (j : Fin n) : frameSign Q j * frameSign Q j = 1 := by
  let a := frameMajorana Q (j,false)
  let b := frameMajorana Q (j,true)
  have hab : b*a = -(a*b) := frameMajorana_anticommute Q hQ _ _ (by simp)
  have ha : a*a = 1 := frameMajorana_square Q hQ _
  have hb : b*b = 1 := frameMajorana_square Q hQ _
  have hp : (a*b)*(a*b) = -(1 : Register n) := by
    calc
      _ = a*(b*a)*b := by noncomm_ring
      _ = -(a*a*(b*b)) := by rw [hab]; noncomm_ring
      _ = _ := by rw [ha,hb,mul_one]
  change (Complex.I • (a*b)) * (Complex.I • (a*b)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hp]
  simp

/-- A Majorana anticommutes with its own paired sign observable. -/
theorem frameSign_flip {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (j : Fin n) :
    frameMajorana Q (j,false) * frameSign Q j =
      -(frameSign Q j * frameMajorana Q (j,false)) := by
  let a := frameMajorana Q (j,false)
  let b := frameMajorana Q (j,true)
  have hab : b*a = -(a*b) := frameMajorana_anticommute Q hQ _ _ (by simp)
  change a * (Complex.I • (a*b)) = -((Complex.I • (a*b))*a)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have he : (a*b)*a = -(a*(a*b)) := by
    calc
      _ = a*(b*a) := by noncomm_ring
      _ = _ := by rw [hab]; simp
  rw [he]
  simp

/-- Two sign changes cancel when moving across a disjoint Majorana pair. -/
theorem frameMajorana_commute_sign {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (j k : Fin n) (b : Bool) (hjk : j ≠ k) :
    Commute (frameMajorana Q (j,b)) (frameSign Q k) := by
  let c := frameMajorana Q (j,b)
  let a := frameMajorana Q (k,false)
  let d := frameMajorana Q (k,true)
  have hca : c*a = -(a*c) := frameMajorana_anticommute Q hQ _ _
    (fun h => hjk (congrArg Prod.fst h))
  have hcd : c*d = -(d*c) := frameMajorana_anticommute Q hQ _ _
    (fun h => hjk (congrArg Prod.fst h))
  change c * (Complex.I • (a*d)) = (Complex.I • (a*d))*c
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    _ = (c*a)*d := by noncomm_ring
    _ = -(a*(c*d)) := by rw [hca]; noncomm_ring
    _ = _ := by rw [hcd]; noncomm_ring

theorem frameSign_commute {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (j k : Fin n) : Commute (frameSign Q j) (frameSign Q k) := by
  by_cases h : j = k
  · subst k; exact Commute.refl _
  · have ha := frameMajorana_commute_sign Q hQ j k false h
    have hb := frameMajorana_commute_sign Q hQ j k true h
    exact (ha.mul_left hb).smul_left Complex.I

#print axioms combination_hermitian
#print axioms combination_car
#print axioms frameMajorana_hermitian
#print axioms frameMajorana_car
#print axioms frameMajorana_square
#print axioms frameMajorana_anticommute
#print axioms frameSign_hermitian
#print axioms frameSign_square
#print axioms frameSign_flip
#print axioms frameMajorana_commute_sign
#print axioms frameSign_commute
end TrotterConnectedIsingResearch
