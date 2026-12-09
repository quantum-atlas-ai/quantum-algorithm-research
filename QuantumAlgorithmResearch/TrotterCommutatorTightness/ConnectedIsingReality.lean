import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingCenter
import Mathlib.Order.Interval.Finset.Fin
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! A concrete charge-conjugation real structure on the full spin register.
It fixes every real quadratic Majorana exponential and excludes arbitrary
complex phases from the kernel. This is not a hypothesis on the desired word. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped BigOperators Matrix.Norms.L2Operator

def chargeLocal (j : ℕ) : Local := if Even j then Z else Y

def chargeMatrix (n : ℕ) : Register n := productMatrix (fun j => chargeLocal j.val)

private theorem chargeLocal_square (j : ℕ) : chargeLocal j * chargeLocal j = 1 := by
  by_cases h : Even j <;> ext a b : 2 <;> fin_cases a <;> fin_cases b <;>
    norm_num [chargeLocal, h, Y, Z]

private theorem conj_X : X.map (starRingEnd ℂ) = X := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [X, Matrix.map]
private theorem conj_Y : Y.map (starRingEnd ℂ) = -Y := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Y, Matrix.map]
private theorem conj_Z : Z.map (starRingEnd ℂ) = Z := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Z, Matrix.map]

private theorem chargeLocal_X (j : ℕ) :
    chargeLocal j * X.map (starRingEnd ℂ) * chargeLocal j = -X := by
  rw [conj_X]
  by_cases h : Even j <;> ext a b : 2 <;> fin_cases a <;> fin_cases b <;>
    norm_num [chargeLocal, h, X, Y, Z]

private theorem chargeLocal_terminal (j : ℕ) (b : Bool) :
    chargeLocal j * (if b then Y else Z).map (starRingEnd ℂ) * chargeLocal j =
      ((-1 : ℂ)^j) • (if b then Y else Z) := by
  have he : (if b then Y else Z).map (starRingEnd ℂ) = if b then -Y else Z := by
    cases b <;> simp [conj_Y, conj_Z]
  rw [he, neg_one_pow_eq_ite]
  by_cases h : Even j <;> cases b <;> ext a b : 2 <;> fin_cases a <;> fin_cases b <;>
    norm_num [chargeLocal, h, X, Y, Z]

theorem chargeMatrix_square (n : ℕ) : chargeMatrix n * chargeMatrix n = 1 := by
  unfold chargeMatrix
  rw [productMatrix_mul]
  simp only [chargeLocal_square]
  exact productMatrix_one

private theorem productMatrix_conj {n : ℕ} (f : Fin n → Local) :
    (productMatrix f).map (starRingEnd ℂ) =
      productMatrix (fun j => (f j).map (starRingEnd ℂ)) := by
  ext x y
  simp [productMatrix]

private theorem productMatrix_scalars {n : ℕ} (a : Fin n → ℂ) (f : Fin n → Local) :
    productMatrix (fun j => a j • f j) = (∏ j, a j) • productMatrix f := by
  ext x y
  simp [productMatrix, Finset.prod_mul_distrib]

private theorem prefix_sign_cancel {n : ℕ} (j : Fin n) :
    (∏ i : Fin n, if i < j then (-1 : ℂ) else if i = j then (-1 : ℂ)^j.val else 1) = 1 := by
  have hsplit : (fun i : Fin n => if i < j then (-1 : ℂ) else if i = j then (-1 : ℂ)^j.val else 1) =
      (fun i => (if i < j then (-1 : ℂ) else 1) *
        (if i = j then (-1 : ℂ)^j.val else 1)) := by
    funext i
    by_cases h : i < j
    · simp [h, ne_of_lt h]
    · simp [h]
  rw [hsplit, Finset.prod_mul_distrib]
  have hprefix : (∏ i : Fin n, if i < j then (-1 : ℂ) else 1) = (-1 : ℂ)^j.val := by
    rw [← Finset.prod_filter]
    have he : Finset.univ.filter (fun i : Fin n => i < j) = Finset.Iio j := by
      ext i; simp
    rw [he, Finset.prod_const, Fin.card_Iio]
  rw [hprefix]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [← pow_add, ← two_mul]
  simp

/-- Actual Jordan--Wigner matrices are fixed by this antilinear conjugation. -/
theorem chargeMatrix_majorana {n : ℕ} (p : MajoranaIndex n) :
    chargeMatrix n * (majorana p).map (starRingEnd ℂ) * chargeMatrix n = majorana p := by
  rcases p with ⟨j, b⟩
  have he : majorana (j,b) = productMatrix
      (fun i => if i < j then X else if i = j then (if b then Y else Z) else 1) := by
    cases b <;> rfl
  rw [he, productMatrix_conj]
  unfold chargeMatrix
  rw [productMatrix_mul, productMatrix_mul]
  have hf : (fun i : Fin n => chargeLocal i.val *
      (if i < j then X else if i = j then (if b then Y else Z) else 1).map (starRingEnd ℂ) *
        chargeLocal i.val) =
      (fun i => (if i < j then (-1 : ℂ) else if i = j then (-1 : ℂ)^j.val else 1) •
        (if i < j then X else if i = j then (if b then Y else Z) else 1)) := by
    funext i
    by_cases hil : i < j
    · simp [hil, chargeLocal_X]
    · by_cases hie : i = j
      · subst i; simp [chargeLocal_terminal]
      · simp [hil, hie, chargeLocal_square]
  rw [hf, productMatrix_scalars, prefix_sign_cancel, one_smul]

#print axioms chargeMatrix_square
#print axioms chargeMatrix_majorana

/-- Entrywise conjugation followed by the explicit involutory inner conjugation.
This is a real algebra homomorphism, not a complex-linear map. -/
def chargeHom (n : ℕ) : Register n →ₐ[ℝ] Register n where
  toFun U := chargeMatrix n * (Complex.conjAe.toAlgHom.mapMatrix U) * chargeMatrix n
  map_one' := by simp [chargeMatrix_square]
  map_zero' := by simp
  map_add' U V := by rw [map_add]; noncomm_ring
  map_mul' U V := by
    simp only [map_mul]
    calc
      _ = chargeMatrix n * (Complex.conjAe.toAlgHom.mapMatrix U) *
          (chargeMatrix n * chargeMatrix n) *
            (Complex.conjAe.toAlgHom.mapMatrix V) * chargeMatrix n := by
        rw [chargeMatrix_square]; simp only [mul_one]; noncomm_ring
      _ = _ := by noncomm_ring
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, chargeMatrix_square]

theorem chargeHom_majorana {n : ℕ} (p : MajoranaIndex n) :
    chargeHom n (majorana p) = majorana p := chargeMatrix_majorana p

theorem chargeHom_rho {n : ℕ} (K : SingleParticle n) : chargeHom n (rho K) = rho K := by
  simp only [rho, map_smul, map_sum, map_mul, chargeHom_majorana]

theorem chargeHom_exp {n : ℕ} (U : Register n) :
    chargeHom n (NormedSpace.exp U) = NormedSpace.exp (chargeHom n U) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (chargeHom n)
    (chargeHom n).toLinearMap.continuous_of_finiteDimensional U
    (by simp [NormedSpace.expSeries_radius_eq_top])

theorem chargeHom_quadratic_exp {n : ℕ} (K : SingleParticle n) (t : ℝ) :
    chargeHom n (NormedSpace.exp (t • rho K)) = NormedSpace.exp (t • rho K) := by
  rw [chargeHom_exp, map_smul, chargeHom_rho]

#print axioms chargeHom_majorana
#print axioms chargeHom_rho
#print axioms chargeHom_exp
#print axioms chargeHom_quadratic_exp

/-- Charge conjugation squares to the identity on matrices, even when its
underlying antilinear spinor operation has a dimension-dependent square. -/
theorem chargeHom_involutive (n : ℕ) (U : Register n) :
    chargeHom n (chargeHom n U) = U := by
  let q : ℂ := ∏ j : Fin n, if Even j.val then (1 : ℂ) else -1
  have hq : q*q = 1 := by
    unfold q
    rw [← Finset.prod_mul_distrib]
    have hf : (fun j : Fin n => (if Even j.val then (1 : ℂ) else -1) *
        (if Even j.val then (1 : ℂ) else -1)) = fun _ => (1 : ℂ) := by
      funext j
      by_cases h : Even j.val <;> simp [h]
    rw [hf]
    simp
  have hbar : (chargeMatrix n).map (starRingEnd ℂ) = q • chargeMatrix n := by
    unfold chargeMatrix
    rw [productMatrix_conj]
    have hf : (fun j : Fin n => (chargeLocal j.val).map (starRingEnd ℂ)) =
        (fun j => (if Even j.val then (1 : ℂ) else -1) • chargeLocal j.val) := by
      funext j
      by_cases h : Even j.val <;> simp [chargeLocal, h, conj_Z, conj_Y]
    rw [hf, productMatrix_scalars]
  have huu : (U.map (starRingEnd ℂ)).map (starRingEnd ℂ) = U := by
    ext a b
    simp [Matrix.map]
  change chargeMatrix n *
    (chargeMatrix n * U.map (starRingEnd ℂ) * chargeMatrix n).map (starRingEnd ℂ) *
      chargeMatrix n = U
  simp only [Matrix.map_mul, hbar, huu, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hq, one_smul]
  calc
    _ = (chargeMatrix n * chargeMatrix n) * U * (chargeMatrix n * chargeMatrix n) := by
      noncomm_ring
    _ = U := by rw [chargeMatrix_square, one_mul, mul_one]

#print axioms chargeHom_involutive
end TrotterConnectedIsingResearch
