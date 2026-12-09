import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSignProjectors
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! The actual rho of a real skew normal form acts on every nonzero
full-register sign projector. The orthogonal frame is explicit input;
no controlled logarithm of the original error word is assumed constructed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The rank-one real matrix expansion uses the same literal rho. -/
theorem rho_outer {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    rho (fun p q => v p * w q) =
      (1/4 : ℝ) • (majoranaCombination v * majoranaCombination w) := by
  simp only [rho, majoranaCombination, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  ring

def framePlane {n : ℕ} (Q : SingleParticle n) (j : Fin n) : SingleParticle n :=
  fun p q => Q p (j,false) * Q q (j,true) - Q p (j,true) * Q q (j,false)

theorem framePlane_skew {n : ℕ} (Q : SingleParticle n) (j : Fin n) :
    IsSkew (framePlane Q j) := by
  intro p q
  simp only [framePlane]
  ring

theorem rho_framePlane {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1) (j : Fin n) :
    rho (framePlane Q j) = (-Complex.I / 2 : ℂ) • frameSign Q j := by
  have hs : rho (framePlane Q j) =
      rho (fun p q => Q p (j,false)*Q q (j,true)) -
      rho (fun p q => Q p (j,true)*Q q (j,false)) := by
    simp only [rho, framePlane, sub_smul, Finset.sum_sub_distrib, smul_sub]
  rw [hs, rho_outer, rho_outer]
  change (1/4 : ℝ) • (frameMajorana Q (j,false) * frameMajorana Q (j,true)) -
    (1/4 : ℝ) • (frameMajorana Q (j,true) * frameMajorana Q (j,false)) = _
  rw [frameMajorana_anticommute Q hQ (j,true) (j,false) (by simp)]
  simp only [frameSign, smul_neg, sub_neg_eq_add, smul_smul]
  have hc : (-Complex.I / 2 : ℂ) * Complex.I = (1/2 : ℝ) := by
    calc
      _ = -(Complex.I * Complex.I) / 2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; norm_num
  rw [hc, ← add_smul]
  norm_num
  ext x y
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, smul_eq_mul]

def frameNormal {n : ℕ} (Q : SingleParticle n) (angles : Fin n → ℝ) : SingleParticle n :=
  ∑ j, angles j • framePlane Q j

theorem frameNormal_skew {n : ℕ} (Q : SingleParticle n) (angles : Fin n → ℝ) :
    IsSkew (frameNormal Q angles) := by
  intro p q
  simp only [frameNormal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [framePlane_skew Q j p q]
  ring

theorem rho_frameNormal {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (angles : Fin n → ℝ) :
    rho (frameNormal Q angles) =
      ∑ j, angles j • ((-Complex.I / 2 : ℂ) • frameSign Q j) := by
  rw [frameNormal, rho_sum]
  simp_rw [rho_smul, rho_framePlane Q hQ]

def signedAngle {n : ℕ} (angles : Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  ∑ j, signValue (e j) * angles j

/-- All signed eigenvalues actually occur; each right-hand projector has trace1. -/
theorem rho_frameNormal_projector {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (angles : Fin n → ℝ) (e : Fin n → Bool) :
    rho (frameNormal Q angles) * jointSignProjector Q e =
      ((-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ)) • jointSignProjector Q e := by
  rw [rho_frameNormal Q hQ]
  simp_rw [Finset.sum_mul, Matrix.smul_mul, jointSignProjector_eigen Q hQ e]
  simp only [signedAngle, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  ext x y
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

#print axioms rho_outer
#print axioms framePlane_skew
#print axioms rho_framePlane
#print axioms frameNormal_skew
#print axioms rho_frameNormal
#print axioms rho_frameNormal_projector
end TrotterConnectedIsingResearch
