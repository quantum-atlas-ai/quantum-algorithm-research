module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTangentialPairing
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochNormalZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Exact source profiles for the separated energy norm
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The two tangential layers of the weighted mean-zero source profile. -/
@[expose] public noncomputable def tangentialSourceStep (x : ℝ) : ℝ :=
  if tangentialProfile x = 1 then 1 else -(4096/4097)

/-- The constant tangential eigenfunction normalized in the weighted mass. -/
@[expose] public noncomputable def tangentialConstantMode : ℝ := (Real.sqrt (8193/8192))⁻¹

/-- The load multiplying the tangential mismatch profile in the actual source. -/
@[expose] public noncomputable def normalMismatchSource {M : ℕ} (label : Option (Fin M)) (y : ℝ) : ℝ :=
  (4097/8193 : ℝ) *
    ((8194/8193 : ℝ)^2*(1-(4096/4097 : ℝ)^2)*normalProfile label y -
      (4097/2731 : ℝ)*(1-4096/4097))

/-- The physical source after changing to weighted tangential mass
is a constant and the fixed two-layer mismatch. -/
public theorem gaugedSource_split {M : ℕ} (label : Option (Fin M)) (y x : ℝ) :
    (materialGaugePotential label y x-4097/2731)/tangentialProfile x =
      tangentialConstantMode*normalZeroSource label y+
        normalMismatchSource label y*tangentialSourceStep x := by
  have hP : Real.sqrt (8193/8192 : ℝ) ≠ 0 := by positivity
  have hs : (Real.sqrt (8193/8192 : ℝ))^2 = 8193/8192 := Real.sq_sqrt (by norm_num)
  have hz :
      tangentialConstantMode*normalZeroSource label y =
      (8194/8193 : ℝ)/(8193/8192)*(normalProfile label y-3/2) := by
    let R := Real.sqrt (8193/8192 : ℝ)
    change R⁻¹*((8194/8193 : ℝ)/R*(normalProfile label y-3/2)) = _
    calc
      _ = (8194/8193 : ℝ)/R^2*(normalProfile label y-3/2) := by
        have hR : R ≠ 0 := hP
        field_simp [hR]
      _ = _ := by rw [show R^2 = (8193/8192 : ℝ) from hs]
  rw [hz]
  unfold normalMismatchSource materialGaugePotential tangentialSourceStep tangentialProfile
  split <;> norm_num <;> ring

/-- The coefficient of the mismatch profile for the normalized odd
tangential cosine, including its alternating sign. -/
@[expose] public noncomputable def tangentialMismatchCoeff (n : ℕ) : ℝ :=
  2*(2*Real.sqrt (4097/8193))*(1+4096/4097)*((-1 : ℝ)^n/quarterFrequency n)

/-- The projected normal force obtained from the mismatch is the same
force used in the actual normal weak solution. -/
public theorem normalMismatch_mode {M : ℕ} (label : Option (Fin M)) (n : ℕ) (y : ℝ) :
    normalMismatchSource label y*tangentialMismatchCoeff n =
      modeSource (modeAlpha (2*n+1)) (modeBeta (2*n+1)) (normalProfile label) y := by
  unfold normalMismatchSource tangentialMismatchCoeff modeSource modeAlpha modeBeta modeFactor
  change _ = (8/8193 : ℝ)*(2*Real.sqrt (4097/8193)*Real.sin (quarterFrequency n/4)) /
    quarterFrequency n*normalProfile label y -
    (6/8193 : ℝ)*(2*Real.sqrt (4097/8193)*Real.sin (quarterFrequency n/4))/quarterFrequency n
  rw [quarter_sin]
  ring

/-- The squared mismatch coefficients sum exactly to its weighted
tangential squared mass. -/
public theorem tangentialMismatchCoeff_hasSum :
    HasSum (fun n : ℕ => tangentialMismatchCoeff n^2) (8193/8194) := by
  let A : ℝ := 2*Real.sqrt (4097/8193)
  let C := (2*A*(1+4096/4097))^2
  have h := quarter_reciprocal_sum.mul_left C
  have he (n : ℕ) : tangentialMismatchCoeff n^2 = C*((quarterFrequency n)⁻¹)^2 := by
    unfold tangentialMismatchCoeff C A
    rw [mul_pow,div_pow,← pow_mul,show n*2 = 2*n by omega,pow_mul]
    norm_num
  have hA : A^2 = 4*(4097/8193 : ℝ) := by
    unfold A
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hc : C*(1/32 : ℝ) = 8193/8194 := by
    unfold C
    rw [mul_pow,mul_pow,hA]
    norm_num
  rw [hc] at h
  exact h.congr_fun he

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
