module

public import QuantumAlgorithmResearch.QlsParallelDepth.PeriodicFilter
public import QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

The exact periodic cutoff is applied at the signed eigenphases of the shifted
walk. Its scalar response determines the zero-mode projection on the signal
register, with a uniform truncation error.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.WindowOnWalk

open PeriodicFilter

local instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Convert the signed shifted-walk phase to turns on a period-one circle. -/
noncomputable def phase (sign eigen : ℝ) : AddCircle (1 : ℝ) :=
  ↑(sign * Real.arcsin eigen / Real.pi : ℝ)

/-- The first Fourier character is the physical eigenvalue on a signed branch. -/
theorem phase_character (sign eigen : ℝ) :
    fourier 1 (phase sign eigen) = Complex.exp (((2 * sign * Real.arcsin eigen : ℝ) : ℂ) * Complex.I) := by
  rw [phase, fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The principal phase lies in the half-turn interval and its circle norm
inherits the lower singular-value bound. -/
theorem phase_norm (sign eigen : ℝ) (hSign : |sign| = 1) (hl : -1 ≤ eigen) (hu : eigen ≤ 1) :
    |eigen| / Real.pi ≤ ‖phase sign eigen‖ := by
  have hθ := Real.abs_sin_le_abs (x := Real.arcsin eigen)
  rw [Real.sin_arcsin hl hu] at hθ
  have hangle : |Real.arcsin eigen| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have h : |sign * Real.arcsin eigen / Real.pi| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, abs_mul, hSign, one_mul, abs_of_pos Real.pi_pos, abs_one]
    exact (div_le_iff₀ Real.pi_pos).2 (by linarith)
  rw [phase, (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2 h,
    abs_div, abs_of_pos Real.pi_pos, abs_mul, hSign, one_mul]
  exact div_le_div_of_nonneg_right hθ Real.pi_pos.le

/-- The infinite filter is constant at every zero mode and vanishes on every
compressed eigenvalue outside the inverse-gap window. -/
theorem phase_response (h gap : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (u J : ℕ)
    (hu : 0 < u) (hr : radius u J ≤ h / 2) (hsep : h + radius u J ≤ gap / Real.pi)
    (sign eigen : ℝ) (hSign : |sign| = 1) (hl : -1 ≤ eigen) (heigenu : eigen ≤ 1)
    (hg : eigen = 0 ∨ gap ≤ |eigen|) :
    filter h u J (phase sign eigen) = if eigen = 0 then filter h u J 0 else 0 := by
  by_cases hz : eigen = 0
  · subst eigen
    simp [phase]
  · rw [ite_eq_right hz]
    exact (pass_stop h hh hh' u J hu hr).2.2 _ (hsep.trans
      ((div_le_div_of_nonneg_right (hg.resolve_left hz) Real.pi_pos.le).trans
        (phase_norm sign eigen hSign hl heigenu)))

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The zero compressed eigenvalues are the actual modes selected by refinement. -/
noncomputable def zeroCorner (E : Matrix K I ℂ) (eigen : K → ℝ) : Matrix I I ℂ :=
  Eᴴ * diagonal (fun i => if eigen i = 0 then (1 : ℂ) else 0) * E

/-- The cutoff removes the nonzero modes from the ideal block and the actual
schedule deviates from that exact block by at most its coefficient tail. -/
theorem stopband_operator {m : ℕ}
    (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ m)) K ℂ) (E : Matrix K I ℂ) (eigen sign : K → ℝ)
    (h gap : ℝ) (u J : ℕ) (hu : 0 < u) (hm : 0 < m) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (hr : radius u J ≤ h / 2) (hsep : h + radius u J ≤ gap / Real.pi)
    (heigenl : ∀ i, -1 ≤ eigen i) (heigenu : ∀ i, eigen i ≤ 1) (hgap : ∀ i, eigen i = 0 ∨ gap ≤ |eigen i|)
    (hSign : ∀ i, |sign i| = 1)
    (hB : Bᴴ * B = 1) (hE : ‖E‖ ≤ 1)
    (hV : V * B = B * diagonal (fun i => fourier 1 (phase (sign i) (eigen i))))
    (hVstar : Vᴴ * B = B * diagonal (fun i => star (fourier 1 (phase (sign i) (eigen i))))) :
    let C := SignalFilter.compressedSuccess V (B * E) h u J
    let mass := filter h u J 0
    1 / 2 ≤ mass ∧ ‖C‖ ≤ 1 ∧ ‖C - (mass : ℂ) • zeroCorner E eigen‖ ≤ (1 / 4 : ℝ) ^ J := by
  let x (i : K) := phase (sign i) (eigen i)
  let z (i : K) := fourier 1 (x i)
  let f (i : K) : ℂ := (filter h u J (x i) : ℂ)
  let mass := filter h u J 0
  have hprofile : f = (mass : ℂ) • (fun i => if eigen i = 0 then 1 else 0) := by
    funext i
    change (filter h u J (x i) : ℂ) = _
    rw [phase_response h gap hh hh' u J hu hr hsep _ _ (hSign i) (heigenl i) (heigenu i) (hgap i)]
    by_cases hi : eigen i = 0 <;> simp [hi, mass]
  have htarget : Eᴴ * diagonal f * E = (mass : ℂ) • zeroCorner E eigen := by
    have hd : diagonal f = (mass : ℂ) • diagonal (fun i => if eigen i = 0 then (1 : ℂ) else 0) := by
      rw [hprofile]
      exact Matrix.diagonal_smul (mass : ℂ) (fun i : K => if eigen i = 0 then (1 : ℂ) else 0)
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, zeroCorner]
  have hspec := SignalFilter.compressed_filter V B E z f h u J hu hm hh (by linarith) hB hE hV hVstar
    (fun i => by dsimp only [z]; rw [fourier_apply, Circle.norm_coe])
    (fun i => by simpa only [z, phasePower_character] using filter_hasSum h hh hh' u J hu (x i))
  rw [htarget] at hspec
  exact ⟨(pass_stop h hh hh' u J hu hr).1, hspec⟩

/-- The normalized solution to the actual basis-state right-hand side. -/
noncomputable def solution (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I) : I → ℂ :=
  let x := A.symm (Pi.single b 1)
  (Complex.ofReal ((Real.sqrt (∑ i, ‖x i‖ ^ 2))⁻¹)) • x

/-- Invertibility makes the basis-state solution nonzero, so normalization
always has unit squared norm. -/
theorem solution_norm (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I) :
    ∑ i, ‖solution A b i‖ ^ 2 = 1 := by
  let x := A.symm (Pi.single b 1)
  have hx : x ≠ 0 := by
    intro he
    have hb : (Pi.single b (1 : ℂ) : I → ℂ) = 0 :=
      A.symm.injective (he.trans (map_zero A.symm).symm)
    have := congrFun hb b
    simp at this
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let n := ∑ i, ‖x i‖ ^ 2
  have hn : 0 < n :=
    Finset.sum_pos' (fun j _ => sq_nonneg ‖x j‖) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩
  change (∑ i, ‖(Complex.ofReal ((Real.sqrt n)⁻¹)) * x i‖ ^ 2) = 1
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  change ‖Complex.ofReal ((Real.sqrt n)⁻¹)‖ ^ 2 * n = 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hn.le,
    inv_mul_cancel₀ hn.ne']


/-- The normalized solution spans the same line as the exact inverse result. -/
theorem solution_scale (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I) :
    ∃ c : ℂ, c ≠ 0 ∧ A.symm (Pi.single b 1) = c • solution A b := by
  let n := ∑ i, ‖A.symm (Pi.single b 1) i‖ ^ 2
  let r := Real.sqrt n
  have hr : r ≠ 0 := by
    intro he
    have hzero : solution A b = 0 := by
      unfold solution
      change Complex.ofReal r⁻¹ • A.symm (Pi.single b 1) = 0
      simp [he]
    have hn := solution_norm A b
    simp [hzero] at hn
  have hrc : Complex.ofReal r ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  refine ⟨Complex.ofReal r, hrc, ?_⟩
  unfold solution
  change _ = Complex.ofReal r • (Complex.ofReal r⁻¹ • _)
  rw [Complex.ofReal_inv, smul_smul, mul_inv_cancel₀ hrc, one_smul]

end QuantumAlgorithmResearch.QlsParallelDepth.WindowOnWalk
