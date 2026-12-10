import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseNorm
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEBootstrap
import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
set_option backward.isDefEq.respectTransparency false
/-! Actual rational parameter schedule for the dense stored ODE variant.
The separate scan bound B is not replaced by a combined coefficient maximum.
The generated precision is the one used by the rational Python value
algorithm; dense Taylor multiplication does not inherit its sparse CPU count.
No caller precision, small-step norm or bootstrap certificate is an input.
The final array producer and its original-integral theorem are separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEParameters

open Matrix
open scoped Classical Matrix.Norms.L2Operator

abbrev Input := BoundaryMajoranaSparseGenerator.Input

def k (x : Input) (T : ℚ) : ℕ :=
  FilteredEvolution.Clock.dyadicBits (max 1 (2*BoundaryMajoranaSparseGenerator.B x*|T|))

def smallTime (x : Input) (T : ℚ) : ℚ := T/(2:ℚ)^(k x T)

def tolerance (eps : ℚ) : ℚ := min eps 1

def precision (x : Input) (T eps : ℚ) : ℕ :=
  FilteredEvolution.Clock.dyadicBits
    (16*((2*BoundaryMajoranaSparseGenerator.n x+1:ℕ):ℚ)*
      (4:ℚ)^(k x T+1)*(1+|T|)/tolerance eps)

def normalizedError (x : Input) (T eps : ℚ) : ℚ :=
  (4:ℚ)^(k x T+1)*(((2*BoundaryMajoranaSparseGenerator.n x+1:ℕ):ℚ)/
    (2:ℚ)^(precision x T eps))

theorem tolerance_pos (eps : ℚ) (heps : 0 < eps) : 0 < tolerance eps :=
  lt_min heps (by norm_num)

theorem tolerance_le_one (eps : ℚ) : tolerance eps ≤ 1 := min_le_right _ _
theorem tolerance_le_eps (eps : ℚ) : tolerance eps ≤ eps := min_le_left _ _

private theorem dyadic_ratio_budget (a b : ℚ) (hb : 0 < b) :
    a/(2:ℚ)^(FilteredEvolution.Clock.dyadicBits (a/b)) ≤ b := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^FilteredEvolution.Clock.dyadicBits (a/b))).mpr
  simpa only [mul_comm] using
    (div_le_iff₀ hb).mp (FilteredEvolution.Clock.dyadicBits_bound (a/b))

theorem smallTime_bound (x : Input) (T : ℚ) :
    |smallTime x T| * BoundaryMajoranaSparseGenerator.B x ≤ 1/2 := by
  have hb := (le_max_right (1:ℚ) (2*BoundaryMajoranaSparseGenerator.B x*|T|)).trans
    (FilteredEvolution.Clock.dyadicBits_bound (max 1 (2*BoundaryMajoranaSparseGenerator.B x*|T|)))
  have hs : (0:ℚ) < (2:ℚ)^(k x T) := by positivity
  unfold smallTime
  rw [abs_div,abs_of_pos hs,div_mul_eq_mul_div]
  apply (div_le_iff₀ hs).mpr
  dsimp only [k] at *
  nlinarith

theorem normalizedError_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    normalizedError x T eps ≤ tolerance eps/(16*(1+|T|)) := by
  have hden : 0 < tolerance eps/(16*(1+|T|)) :=
    div_pos (tolerance_pos eps heps) (by positivity)
  let a : ℚ := (4:ℚ)^(k x T+1)*((2*BoundaryMajoranaSparseGenerator.n x+1:ℕ):ℚ)
  let b : ℚ := tolerance eps/(16*(1+|T|))
  have hrequest : a/b=16*((2*BoundaryMajoranaSparseGenerator.n x+1:ℕ):ℚ)*
      (4:ℚ)^(k x T+1)*(1+|T|)/tolerance eps := by
    dsimp [a,b]
    field_simp
  have hh := dyadic_ratio_budget a b hden
  rw [hrequest] at hh
  simpa only [normalizedError,precision,a,b,mul_div_assoc] using hh

theorem normalizedError_le_sixteenth (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    normalizedError x T eps ≤ 1/16 := by
  have hh := normalizedError_budget x T eps heps
  have hden : (0:ℚ) < 16*(1+|T|) := by positivity
  have hu := tolerance_le_one eps
  have ht := abs_nonneg T
  apply hh.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem outputError_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    |T| * normalizedError x T eps ≤ eps/16 := by
  have hh := mul_le_mul_of_nonneg_left (normalizedError_budget x T eps heps) (abs_nonneg T)
  have hden : (0:ℚ) < 16*(1+|T|) := by positivity
  have hu := tolerance_le_eps eps
  have ht := abs_nonneg T
  have hscaled := mul_le_mul_of_nonneg_left hu ht
  apply hh.trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem actual_smallStep_norm (x : Input) (T : ℚ) :
    ‖(smallTime x T:ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ 1/2 := by
  rw [norm_smul,Real.norm_eq_abs]
  have hb := BoundaryMajoranaSparseNorm.realMatrix_norm_le_B x
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg (smallTime x T:ℝ))
  have hs := (Rat.cast_le (K := ℝ)).mpr (smallTime_bound x T)
  push_cast at hs
  exact hh.trans hs

theorem actual_bootstrap_budget (x : Input) (T eps : ℚ) (heps : 0 < eps) :
    BoundaryMajoranaODEBootstrap.budget (2*BoundaryMajoranaSparseGenerator.n x)
      (precision x T eps) (k x T) ≤ 1/16 := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (normalizedError_le_sixteenth x T eps heps)
  simpa [normalizedError,BoundaryMajoranaODEBootstrap.budget,BoundaryMajoranaDoublingStability.rho]
    using hh

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEParameters
