module

public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
public import Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs

@[expose] public section

/-! # Exact matrix-exponential bridge for the rescaled dissipative family -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

private theorem exp_of_negative_square {I : Type} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (ν t : ℝ) (hν : ν ≠ 0)
    (hB : B * B = (-(ν ^ 2) : ℝ) • (1 : Matrix I I ℂ)) :
    exp (t • B) = Real.cos (ν * t) • (1 : Matrix I I ℂ) +
      (Real.sin (ν * t) / ν) • B := by
  let f : ℝ → Matrix I I ℂ := fun u =>
    Real.cos (ν * u) • (1 : Matrix I I ℂ) + (Real.sin (ν * u) / ν) • B
  have hf (u : ℝ) : HasDerivAt f (B * f u) u := by
    have hc := ((Real.hasDerivAt_cos (ν * u)).comp u ((hasDerivAt_id u).const_mul ν)).smul_const
      (1 : Matrix I I ℂ)
    have hs := (((Real.hasDerivAt_sin (ν * u)).comp u
      ((hasDerivAt_id u).const_mul ν)).div_const ν).smul_const B
    have hd := hc.add hs
    change HasDerivAt f _ u at hd
    convert hd using 1
    dsimp only [f]
    rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul, hB, smul_smul]
    have hsin : Real.sin (ν * u) / ν * -(ν ^ 2) = -Real.sin (ν * u) * ν := by
      field_simp
    rw [hsin]
    simp [hν, add_comm]
  have he (u : ℝ) : HasDerivAt (fun v : ℝ => exp (v • B))
      (-((-B) * exp (u • B))) u := by
    simpa using hasDerivAt_exp_smul_const' (𝕂 := ℝ) B u
  have heq := Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.ordered_matrix_ode_unique
    (fun _ : ℝ => -B) continuous_const
    (fun u : ℝ => exp (u • B)) f 0 (by simp [f]) he
    (fun u => by simpa using hf u)
  exact congrFun heq t

/-- G4: the trigonometric formula is the actual matrix exponential. -/
theorem shifted_evolution_closed_form
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν t : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : ν ≠ 0) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    exp (t • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω) =
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν) := by
  have hB : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω =
      (-(ν ^ 2) : ℝ) • (1 : Matrix I I ℂ) := by
    rw [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator_square P Q a ω hP hQ hPQ]
    have he : a ^ 2 - ω ^ 2 = -(ν ^ 2) := by linarith
    rw [he]
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [exp_of_negative_square _ ν t hν hB]
  ext i j
  simp [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep, Matrix.smul_apply, Complex.real_smul]

/-- G5: split the known common attenuation before any postselection. -/
theorem physical_attenuation_factor
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω t : ℝ) :
    exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) =
      (Real.exp (-a * t) : ℂ) • exp (t • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω) := by
  rw [smul_add]
  have hc : Commute (t • (-(a : ℂ) • (1 : Matrix I I ℂ)))
      (t • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω) := by
    exact ((Commute.one_left _).smul_left (-(a : ℂ))).smul_left t
  rw [Matrix.exp_add_of_commute _ _ hc]
  have hexp : exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ))) =
      (Real.exp (-a * t) : ℂ) • (1 : Matrix I I ℂ) := by
    have hid : t • (-(a : ℂ) • (1 : Matrix I I ℂ)) =
        Matrix.diagonal (fun _ : I => ((-a * t : ℝ) : ℂ)) := by
      ext i j
      simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.real_smul]
      split_ifs <;> simp
      ring
    rw [hid, Matrix.exp_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      ← Complex.exp_eq_exp_ℂ, -Complex.ofReal_mul, -Complex.ofReal_neg,
      ← Complex.ofReal_exp]
  rw [hexp, smul_mul_assoc, one_mul]

/-- Combined physical evolution: the original matrix exponential still contains its attenuation. -/
theorem physical_evolution_closed_form
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν t : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : ν ≠ 0) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) =
      (Real.exp (-a * t) : ℂ) •
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν) := by
  rw [physical_attenuation_factor,
    shifted_evolution_closed_form I P Q a ω ν t hP hQ hPQ hν hsq]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
