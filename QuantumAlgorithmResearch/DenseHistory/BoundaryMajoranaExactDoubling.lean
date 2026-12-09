import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.Matrix
/-!
Exact normalized integral doubling for a genuine finite real matrix generator.
evolution L t is the Banach-algebra exponential exp(t*L). average L t u is
the actual Bochner interval integral of exp((s*t)*L) acting on u, for s in
[0,1]; it is not defined recursively, through L inverse, or through t inverse.

The vector-valued integral uses the usual finite function-space Banach
structure. Only exact equalities are proved, so no Pi norm is substituted
for a Euclidean error bound. The matrix exponential uses the L2 operator
norm instance. All main claims hold for arbitrary signed real t, arbitrary
source, arbitrary generator, and dimension zero. No skew/orthogonality,
source normalization, rounding, bootstrap, ODE-input adapter or CPU result
is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaExactDoubling

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

noncomputable def evolution (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp (t • L)

noncomputable def orbit (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (u : Fin d → ℝ) (s : ℝ) : Fin d → ℝ := evolution L (s*t)*ᵥu

/-- The normalized true average exists at t=0 without a division by time. -/
noncomputable def average (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (u : Fin d → ℝ) : Fin d → ℝ := ∫ s in (0 : ℝ)..1, orbit L t u s

theorem evolution_add (L : Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    evolution L (s+t)=evolution L s*evolution L t := by
  unfold evolution
  rw [add_smul,Matrix.exp_add_of_commute _ _
    (((Commute.refl L).smul_left s).smul_right t)]

theorem evolution_double (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    evolution L (2*t)=(evolution L t)^2 := by
  simpa only [two_mul,pow_two] using evolution_add L t t

@[simp] theorem evolution_zero_time (L : Matrix (Fin d) (Fin d) ℝ) :
    evolution L 0=1 := by simp [evolution]

@[simp] theorem evolution_zero_generator (t : ℝ) :
    evolution (0 : Matrix (Fin d) (Fin d) ℝ) t=1 := by simp [evolution]

theorem orbit_continuous (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (u : Fin d → ℝ) :
    Continuous (orbit L t u) := by
  unfold orbit evolution
  have hexp : Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _) :=
    continuous_iff_continuousAt.mpr (fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt)
  exact (hexp.comp
    ((continuous_id.mul continuous_const).smul continuous_const)).matrix_mulVec continuous_const

theorem orbit_intervalIntegrable (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (u : Fin d → ℝ) (a b : ℝ) :
    IntervalIntegrable (orbit L t u) volume a b :=
  (orbit_continuous L t u).intervalIntegrable a b

/-- The fixed matrix action is the actual finite-dimensional continuous
linear map, not an assumed integral-commutation oracle. -/
noncomputable def matrixAction (M : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.toLin' M).toContinuousLinearMap

@[simp] theorem matrixAction_apply (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    matrixAction M u=M*ᵥu := rfl

theorem matrix_mulVec_integral (M : Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → Fin d → ℝ) (a b : ℝ) (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, M*ᵥf s)=M*ᵥ(∫ s in a..b, f s) :=
  (matrixAction M).intervalIntegral_comp_comm hf

/-- Translation by one in the normalized integration variable, with no
sign restriction on the physical time. -/
theorem orbit_add_one (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (u : Fin d → ℝ) (s : ℝ) :
    orbit L t u (s+1)=evolution L t*ᵥorbit L t u s := by
  have hs : (s+1)*t=t+s*t := by ring
  unfold orbit
  rw [hs,evolution_add,Matrix.mulVec_mulVec]

private theorem average_scale_two (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (u : Fin d → ℝ) :
    average L (2*t) u=(1/2 : ℝ) • ∫ s in (0 : ℝ)..2, orbit L t u s := by
  unfold average
  have he : (fun s : ℝ => orbit L (2*t) u s)=
      (fun s : ℝ => orbit L t u (s*2)) := by
    funext s
    simp only [orbit,mul_assoc]
  rw [he]
  simpa only [zero_mul,one_mul,one_div] using
    (intervalIntegral.integral_comp_mul_right (f := orbit L t u)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (2 : ℝ)) (by norm_num))

private theorem second_interval (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (u : Fin d → ℝ) :
    (∫ s in (1 : ℝ)..2, orbit L t u s)=evolution L t*ᵥaverage L t u := by
  calc
    _ = ∫ s in (0 : ℝ)..1, orbit L t u (s+1) := by
      simpa only [zero_add,show (1 : ℝ)+1=2 by norm_num] using
        (intervalIntegral.integral_comp_add_right (f := orbit L t u)
        (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)).symm
    _ = ∫ s in (0 : ℝ)..1, evolution L t*ᵥorbit L t u s := by
      apply intervalIntegral.integral_congr
      intro s _
      exact orbit_add_one L t u s
    _ = evolution L t*ᵥaverage L t u :=
      matrix_mulVec_integral (evolution L t) (orbit L t u) 0 1
        (orbit_intervalIntegrable L t u 0 1)

/-- The actual analytic averaged recurrence. Both terms on the right are
at the same OLD time t. No semigroup or average law is supplied by a caller. -/
theorem average_double (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (u : Fin d → ℝ) :
    average L (2*t) u=(1/2 : ℝ) • (average L t u+evolution L t*ᵥaverage L t u) := by
  have hsplit : (∫ s in (0 : ℝ)..2, orbit L t u s)=
      average L t u+(∫ s in (1 : ℝ)..2, orbit L t u s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (orbit_intervalIntegrable L t u 0 1) (orbit_intervalIntegrable L t u 1 2)).symm
  rw [average_scale_two,hsplit,second_interval]

@[simp] theorem average_zero_time (L : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    average L 0 u=u := by
  simp [average,orbit]

@[simp] theorem average_zero_generator (t : ℝ) (u : Fin d → ℝ) :
    average (0 : Matrix (Fin d) (Fin d) ℝ) t u=u := by
  simp [average,orbit]

@[simp] theorem average_zero_source (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    average L t (0 : Fin d → ℝ)=0 := by
  simp [average,orbit]

/-- Proof-side time grid; choosing a dyadic rational tau is a later finite
input adapter and is not needed for the exact signed-time identities. -/
def time (τ : ℝ) (j : ℕ) : ℝ := (2 : ℝ)^j*τ

@[simp] theorem time_zero (τ : ℝ) : time τ 0=τ := by simp [time]

theorem time_succ (τ : ℝ) (j : ℕ) : time τ (j+1)=2*time τ j := by
  unfold time
  rw [pow_succ]
  ring

theorem evolution_time_succ (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (j : ℕ) :
    evolution L (time τ (j+1))=(evolution L (time τ j))^2 := by
  rw [time_succ,evolution_double]

theorem average_time_succ (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (u : Fin d → ℝ) (j : ℕ) :
    average L (time τ (j+1)) u=(1/2 : ℝ) •
      (average L (time τ j) u+evolution L (time τ j)*ᵥaverage L (time τ j) u) := by
  rw [time_succ,average_double]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaExactDoubling
