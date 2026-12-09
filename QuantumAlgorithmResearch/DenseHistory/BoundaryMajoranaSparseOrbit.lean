import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaExactDoubling
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseFlowNorm
set_option backward.isDefEq.respectTransparency false
/-!
True signed-time reference for successive matrix-free small steps. exactU
is the genuine exponential orbit and exactV is the genuine integrated orbit,
written as time times the true normalized Bochner average. Neither reference
is recursively defined by a successful numerical recurrence.

The recurrence is derived by adjacent oriented interval integrals and an
actual translation of the integration variable. There is no inverse of L,
inverse of tau, positive-time assumption, caller group/integration law,
orthogonality premise or numerical error certificate. Dimension zero and all
zero-time/source/generator cases remain total. This exact analytic bridge
does not implement or certify the numerical producer, its parameters, CPU
cost or quantum readout.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseOrbit

open Matrix MeasureTheory
open BoundaryMajoranaExactDoubling (evolution average)
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The linear small-step time grid, distinct from ExactDoubling's dyadic grid. -/
def time (τ : ℝ) (j : ℕ) : ℝ := (j : ℝ)*τ

@[simp] theorem time_zero (τ : ℝ) : time τ 0=0 := by simp [time]

theorem time_succ (τ : ℝ) (j : ℕ) : time τ (j+1)=time τ j+τ := by
  simp only [time, Nat.cast_add, Nat.cast_one]
  ring

noncomputable def exactU (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) (j : ℕ) : Fin d → ℝ :=
  evolution L (time τ j)*ᵥsource

noncomputable def exactV (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) (j : ℕ) : Fin d → ℝ :=
  time τ j • average L (time τ j) source

theorem evolution_action_continuous (L : Matrix (Fin d) (Fin d) ℝ)
    (source : Fin d → ℝ) : Continuous (fun r : ℝ => evolution L r*ᵥsource) := by
  have hc := BoundaryMajoranaExactDoubling.orbit_continuous L 1 source
  change Continuous (fun r : ℝ => evolution L (r*1)*ᵥsource) at hc
  simpa only [mul_one] using hc

theorem evolution_action_integrable (L : Matrix (Fin d) (Fin d) ℝ)
    (source : Fin d → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => evolution L r*ᵥsource) volume a b :=
  (evolution_action_continuous L source).intervalIntegrable a b

/-- Actual translation on oriented intervals. The segment after old time s
is the same local tau orbit started at the exact OLD state, with no sign
restriction on either interval endpoint. -/
theorem shifted_integral (L : Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (source : Fin d → ℝ) :
    (∫ r in s..(s+t), evolution L r*ᵥsource) =
      ∫ r in (0 : ℝ)..t, evolution L r*ᵥ(evolution L s*ᵥsource) := by
  calc
    _ = ∫ r in (0 : ℝ)..t, evolution L (r+s)*ᵥsource := by
      simpa only [zero_add, add_comm t s] using
        (intervalIntegral.integral_comp_add_right
          (f := fun r : ℝ => evolution L r*ᵥsource)
          (a := (0 : ℝ)) (b := t) s).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r _
      change evolution L (r+s)*ᵥsource=evolution L r*ᵥ(evolution L s*ᵥsource)
      rw [BoundaryMajoranaExactDoubling.evolution_add, Matrix.mulVec_mulVec]

/-- The actual full integral, not a reference defined by the desired
recurrence. The public signed substitution also covers t=0 directly. -/
theorem time_mul_average_add (L : Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (source : Fin d → ℝ) :
    (s+t) • average L (s+t) source =
      s • average L s source+t • average L t (evolution L s*ᵥsource) := by
  simp only [BoundaryMajoranaSparseFlowNorm.time_mul_average]
  calc
    _ = (∫ r in (0 : ℝ)..s, evolution L r*ᵥsource)+
        (∫ r in s..(s+t), evolution L r*ᵥsource) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (evolution_action_integrable L source 0 s)
        (evolution_action_integrable L source s (s+t))).symm
    _ = _ := by rw [shifted_integral]

/-- The stored-time notation refers to the complete genuine orbit integral. -/
theorem exactV_integral (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) (j : ℕ) :
    exactV L τ source j =
      ∫ r in (0 : ℝ)..time τ j, evolution L r*ᵥsource :=
  BoundaryMajoranaSparseFlowNorm.time_mul_average L (time τ j) source

theorem exactU_succ (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) (j : ℕ) :
    exactU L τ source (j+1)=evolution L τ*ᵥexactU L τ source j := by
  unfold exactU
  rw [time_succ, add_comm (time τ j) τ,
    BoundaryMajoranaExactDoubling.evolution_add, Matrix.mulVec_mulVec]

/-- Integral reference recurrence used by the sparse-step stability proof.
Both local terms consume the same OLD exact orbit state. -/
theorem exactV_succ (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) (j : ℕ) :
    exactV L τ source (j+1)=
      exactV L τ source j+τ • average L τ (exactU L τ source j) := by
  simpa only [exactV, time_succ, exactU] using
    time_mul_average_add L (time τ j) τ source

@[simp] theorem exactU_zero (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) : exactU L τ source 0=source := by
  simp [exactU]

@[simp] theorem exactV_zero (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (source : Fin d → ℝ) : exactV L τ source 0=0 := by
  simp [exactV]

@[simp] theorem exactU_zero_time (L : Matrix (Fin d) (Fin d) ℝ)
    (source : Fin d → ℝ) (j : ℕ) : exactU L 0 source j=source := by
  simp [exactU, time]

@[simp] theorem exactV_zero_time (L : Matrix (Fin d) (Fin d) ℝ)
    (source : Fin d → ℝ) (j : ℕ) : exactV L 0 source j=0 := by
  simp [exactV, time]

@[simp] theorem exactU_zero_generator (τ : ℝ) (source : Fin d → ℝ) (j : ℕ) :
    exactU (0 : Matrix (Fin d) (Fin d) ℝ) τ source j=source := by
  simp [exactU]

/-- A singular generator's stationary contribution is retained. In particular
L=0 gives j*tau*source, rather than an invalid inverse-generator zero. -/
@[simp] theorem exactV_zero_generator (τ : ℝ) (source : Fin d → ℝ) (j : ℕ) :
    exactV (0 : Matrix (Fin d) (Fin d) ℝ) τ source j=time τ j • source := by
  simp [exactV]

@[simp] theorem exactU_zero_source (L : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (j : ℕ) : exactU L τ (0 : Fin d → ℝ) j=0 := by
  simp [exactU]

@[simp] theorem exactV_zero_source (L : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (j : ℕ) : exactV L τ (0 : Fin d → ℝ) j=0 := by
  simp [exactV]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseOrbit
