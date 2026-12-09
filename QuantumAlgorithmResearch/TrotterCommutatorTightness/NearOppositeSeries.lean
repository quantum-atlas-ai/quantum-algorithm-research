import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeTangent
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Coefficientwise square-zero algebra for the near-opposite base word. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterNearOppositeResearch
open TrotterConnectedIsingResearch
open scoped Classical BigOperators

variable {R : Type} [Ring R] [Algebra ℝ R]

def fstSeries (f : PowerSeries (TrivSqZeroExt R R)) : PowerSeries R :=
  PowerSeries.map (TrivSqZeroExt.fstHom ℝ R R).toRingHom f

def sndSeries (f : PowerSeries (TrivSqZeroExt R R)) : PowerSeries R :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).snd

@[simp] theorem coeff_fstSeries (f : PowerSeries (TrivSqZeroExt R R)) (n : ℕ) :
    PowerSeries.coeff n (fstSeries f) = (PowerSeries.coeff n f).fst := by
  simp [fstSeries]

omit [Algebra ℝ R] in
@[simp] theorem coeff_sndSeries (f : PowerSeries (TrivSqZeroExt R R)) (n : ℕ) :
    PowerSeries.coeff n (sndSeries f) = (PowerSeries.coeff n f).snd := by
  simp [sndSeries]

/-- This ring homomorphism moves value/variation outside the time series.
It is coefficientwise, so it does not exchange analytic derivatives. -/
def splitSeries : PowerSeries (TrivSqZeroExt R R) →+*
    TrivSqZeroExt (PowerSeries R) (PowerSeries R) where
  toFun f := (fstSeries f, sndSeries f)
  map_zero' := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
    all_goals simp [PowerSeries.coeff_one]; split_ifs <;> simp_all
  map_add' f g := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n <;> simp
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul (PowerSeries.map (TrivSqZeroExt.fstHom ℝ R R).toRingHom) f g
    · apply PowerSeries.ext
      intro n
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        coeff_sndSeries, PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum,
        map_add, Finset.sum_add_distrib, coeff_fstSeries]

@[simp] theorem splitSeries_fst (f : PowerSeries (TrivSqZeroExt R R)) :
    (splitSeries f).fst = fstSeries f := rfl

@[simp] theorem splitSeries_snd (f : PowerSeries (TrivSqZeroExt R R)) :
    (splitSeries f).snd = sndSeries f := rfl

theorem splitSeries_C (z : TrivSqZeroExt R R) :
    splitSeries (PowerSeries.C z) = (PowerSeries.C z.fst, PowerSeries.C z.snd) := by
  apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
  all_goals simp only [splitSeries_fst, splitSeries_snd, coeff_fstSeries,
    coeff_sndSeries, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, PowerSeries.coeff_C]
  all_goals split_ifs <;> simp_all

theorem splitSeries_exp_inl (X : R) (a : ℝ) :
    splitSeries (coefficientExp (TrivSqZeroExt.inl X : TrivSqZeroExt R R) a) =
      (coefficientExp X a, 0) := by
  apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
  all_goals simp [splitSeries, coefficientExp_coeff]

theorem coefficientExp_zero_time (X : R) : coefficientExp X 0 = 1 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coefficientExp_coeff]

theorem coefficientExp_conjugate (P Q X : R) (hPQ : P*Q=1) (hQP : Q*P=1) (a : ℝ) :
    coefficientExp (P*X*Q) a =
      PowerSeries.C P * coefficientExp X a * PowerSeries.C Q := by
  have hp (n : ℕ) : (P*X*Q)^n=P*X^n*Q := by
    induction n with
    | zero => simpa using! hPQ.symm
    | succ n ih =>
      rw [pow_succ, ih]
      calc
        _ = P*X^n*(Q*P)*X*Q := by noncomm_ring
        _ = P*X^(n+1)*Q := by rw [hQP]; simp [pow_succ, mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, coefficientExp_coeff, hp]
  simp only [smul_mul_assoc, mul_smul_comm]

theorem coefficientExp_cross (X C : R) (h : X*C=C*(-X)) (a : ℝ) :
    coefficientExp X a * PowerSeries.C C =
      PowerSeries.C C * coefficientExp X (-a) := by
  have hp (n : ℕ) : X^n*C=C*(-X)^n := (SemiconjBy.pow_right h.symm n).symm
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, coefficientExp_coeff]
  calc
    _ = ((a^n / (n.factorial : ℝ)) * (-1 : ℝ)^n) • (C*X^n) := by
      rw [smul_mul_assoc, hp, ← neg_one_smul ℝ X, smul_pow,
        mul_smul_comm, smul_smul]
    _ = C * (((-a)^n / (n.factorial : ℝ)) • X^n) := by
      rw [mul_smul_comm]
      congr 1
      ring

theorem splitSeries_exp_conjugate (X C : R) (a : ℝ) :
    splitSeries (coefficientExp
      (tangentPair 1 C * TrivSqZeroExt.inl X * tangentPair 1 (-C)) a) =
      (coefficientExp X a,
        PowerSeries.C C * coefficientExp X a - coefficientExp X a * PowerSeries.C C) := by
  have hPQ : (tangentPair 1 C * tangentPair 1 (-C))=1 := by
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
  have hQP : (tangentPair 1 (-C) * tangentPair 1 C)=1 := by
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
  rw [coefficientExp_conjugate _ _ _ hPQ hQP, map_mul, map_mul,
    splitSeries_C, splitSeries_exp_inl, splitSeries_C]
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul,
    MulOpposite.smul_eq_mul_unop, smul_eq_mul, sub_eq_add_neg, add_comm]

/-- Real time rescaling remains multiplicative for noncommutative matrix
coefficients. The built-in coefficient-valued rescale requires commutativity. -/
def timeScale (a : ℝ) : PowerSeries R →+* PowerSeries R where
  toFun f := PowerSeries.mk fun n => a^n • PowerSeries.coeff n f
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_one' := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst n; simp
    · simp
  map_add' f g := by apply PowerSeries.ext; intro n; simp [smul_add]
  map_mul' f g := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro kl hk
    rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hk]

@[simp] theorem coeff_timeScale (f : PowerSeries R) (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (timeScale a f) = a^n • PowerSeries.coeff n f := by
  simp [timeScale]

theorem coefficientExp_scale (X : R) (a : ℝ) :
    coefficientExp (a • X) 1 = timeScale a (coefficientExp X 1) := by
  apply PowerSeries.ext
  intro n
  simp only [coefficientExp_coeff, coeff_timeScale, smul_pow, smul_smul, one_pow]
  congr 1
  ring

theorem coefficientWord_scale (xs : List R) (a : ℝ) :
    coefficientWord (xs.map fun X => a • X) = timeScale a (coefficientWord xs) := by
  induction xs with
  | nil => simp [coefficientWord]
  | cons X xs ih =>
    change coefficientExp (a • X) 1 * coefficientWord (xs.map fun X => a • X) =
      timeScale a (coefficientExp X 1 * coefficientWord xs)
    rw [coefficientExp_scale, ih, map_mul]

theorem splitSeries_timeScale (f : PowerSeries (TrivSqZeroExt R R)) (a : ℝ) :
    splitSeries (timeScale a f) = (timeScale a (fstSeries f), timeScale a (sndSeries f)) := by
  apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n <;> simp

#print axioms splitSeries
#print axioms splitSeries_exp_inl
#print axioms coefficientExp_conjugate
#print axioms coefficientExp_cross
end TrotterNearOppositeResearch
