import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exact eighth-root phases and the edgeless and three-vertex local identities. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- The primitive eighth root in the first quadrant. -/
noncomputable def omega8 : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

/-- The root has squared modulus one. -/
theorem omega8_mul_conj : omega8 * conj omega8 = 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply Complex.ext <;> (simp [omega8, Complex.mul_re, Complex.mul_im]; try nlinarith)

/-- Two eighth-root phases give the fourth root `I`. -/
theorem omega8_sq : omega8 ^ 2 = Complex.I := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply Complex.ext <;> (simp [omega8, pow_two, Complex.mul_re, Complex.mul_im]; try nlinarith)

/-- Four eighth-root phases give a sign flip. -/
theorem omega8_four : omega8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, omega8_sq, Complex.I_sq]

/-- Three powers and one further multiplication implement the inverse root. -/
theorem conj_omega8 : conj omega8 = -(omega8 ^ 3) := by
  have hprod : omega8 * (-(omega8 ^ 3)) = 1 := by
    rw [mul_neg, ← pow_succ', omega8_four, neg_neg]
  have hne : omega8 ≠ 0 := by
    intro he
    have h := omega8_mul_conj
    simp [he] at h
  exact mul_left_cancel₀ hne (omega8_mul_conj.trans hprod.symm)

/-- An isolated path bit contributes a one-body phase. -/
noncomputable def oneBody (a : Fin 8) (b : Bit) : ℂ :=
  if b = 0 then 1 else omega8 ^ a.val

/-- Its correlation at a flipped bit is the exact average of the two conjugate phases. -/
noncomputable def oneBodyWeight (a : Fin 8) : ℂ :=
  (omega8 ^ a.val + conj (omega8 ^ a.val)) / 2

/-- The binary local sum for any one-body eighth-root phase. -/
theorem sum_oneBody (a : Fin 8) (d : Bit) :
    (∑ b : Bit, oneBody a b * conj (oneBody a (b + d))) =
      2 * (if d = 0 then 1 else oneBodyWeight a) := by
  change (∑ b : Fin 2, oneBody a b * conj (oneBody a ((show Bit from b) + d))) = _
  rw [Fin.sum_univ_two]
  have hu : omega8 ^ a.val * conj (omega8 ^ a.val) = 1 := by
    rw [map_pow, ← mul_pow, omega8_mul_conj, one_pow]
  rcases bit_zero_or_one d with rfl | rfl
  · change (oneBody a 0 * conj (oneBody a (0 + 0)) +
      oneBody a 1 * conj (oneBody a (1 + 0))) = 2 * (if (0 : Bit) = 0 then 1 else _)
    simp [oneBody, map_pow] at hu ⊢
    rw [hu]
    norm_num
  · change (oneBody a 0 * conj (oneBody a (0 + 1)) +
      oneBody a 1 * conj (oneBody a (1 + 1))) = 2 * (if (1 : Bit) = 0 then 1 else _)
    simp [oneBody, oneBodyWeight]
    ring

/-- Phase of an edgeless path graph, with an arbitrary unit constant factor. -/
noncomputable def edgelessPhase {V : Type*} [Fintype V] (a : V → Fin 8)
    (global : ℂ) (x : Bits V) : ℂ :=
  global * ∏ i, oneBody (a i) (x i)

/-- The edgeless difference correlation is a product of one-body weights. -/
theorem edgeless_correlation {V : Type*} [Fintype V] [DecidableEq V] (a : V → Fin 8)
    (global : ℂ) (hu : global * conj global = 1) (d : Bits V) :
    correlationSum (edgelessPhase a global) (conj ∘ edgelessPhase a global) d =
      (2 : ℂ) ^ Fintype.card V * ∏ i, if d i = 0 then 1 else oneBodyWeight (a i) := by
  classical
  simp only [correlationSum, edgelessPhase, Function.comp_apply, map_mul, map_prod, Pi.add_apply]
  conv_lhs =>
    enter [2, x]
    rw [mul_mul_mul_comm, hu, one_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : V) (b : Bit) => oneBody (a i) b * conj (oneBody (a i) (b + d i)))]
  simp only [sum_oneBody, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Three wire values, ordered as left endpoint, center, and right endpoint. -/
abbrev Path3 := Bit × Bit × Bit

/-- The phase of `T` on the left, `T⁻¹` on the right, and `CZ` on both path edges. -/
noncomputable def path3Phase (x : Path3) : ℂ :=
  (if x.1 = 0 then 1 else omega8) *
  (if x.2.2 = 0 then 1 else conj omega8) *
  bitSign ℂ (x.1 * x.2.1 + x.2.1 * x.2.2)

/-- The normalized local autocorrelation obtained by summing all eight initial bit strings. -/
noncomputable def path3Correlation (d : Path3) : ℂ :=
  (∑ x : Path3, path3Phase x * conj (path3Phase (x + d))) / 8

/-- The three allowed binary differences and their exact normalized weights. -/
def path3Weight (d : Path3) : ℚ :=
  if d.1 ≠ d.2.2 then 0 else if d.1 = 1 then 1 / 2
    else if d.2.1 = 0 then 1 else 0

/-- The complete eight-entry path correlation, evaluated from the actual gate phases. -/
theorem path3Correlation_exact (a b c : Bit) :
    path3Correlation (a, b, c) = (path3Weight (a, b, c) : ℂ) := by
  have hc := omega8_mul_conj
  have hc' : conj omega8 * omega8 = 1 := by rw [mul_comm, hc]
  have hq : omega8 ^ 2 * (conj omega8) ^ 2 = 1 := by rw [← mul_pow, hc, one_pow]
  have hq' : (conj omega8) ^ 2 * omega8 ^ 2 = 1 := by rw [mul_comm, hq]
  have hself : omega8 ^ 2 + (conj omega8) ^ 2 = 0 := by
    rw [← map_pow, omega8_sq]
    simp
  rcases bit_zero_or_one a with rfl | rfl <;> rcases bit_zero_or_one b with rfl | rfl <;>
    rcases bit_zero_or_one c with rfl | rfl <;>
    simp [path3Correlation, path3Weight, path3Phase, Fintype.sum_prod_type,
      show (Finset.univ : Finset Bit) = {0, 1} by decide, Finset.sum_insert, bitSign,
      show (1 : Bit) + 1 = 0 by decide] <;>
    try ring_nf
  all_goals
    first
    | rw [hc', hq']; norm_num
    | linear_combination (1 / 2 : ℂ) * hc' + (1 / 4 : ℂ) * hself
    | linear_combination (1 / 2 : ℂ) * hc' - (1 / 4 : ℂ) * hself

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
