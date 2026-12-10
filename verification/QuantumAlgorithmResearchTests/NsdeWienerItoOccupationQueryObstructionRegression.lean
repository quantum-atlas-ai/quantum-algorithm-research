module

public import QuantumAlgorithmResearch.NsdeWiener.ItoOccupationQueryObstruction

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Strict consumer for the bounded-feedback Itô amplifier
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerItoOccupationQueryObstructionRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The auxiliary equation and the calibrated initial amplitude give a
terminal threshold crossing on a path that satisfies the occupation budget. -/
theorem capped_ito_reference_crosses
    (v Y u : ℝ → ℝ) (T r xEnd : ℝ) (hT : 0 < T) (hr : 0 < r)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (hSix : (∫ t in 0..T, v t ^ 6) ≤ 1024 * T)
    (hEnergy : T / 4 ≤
      (∫ t in 0..T, v t ^ 2) + (∫ t in 0..T, v t ^ 4) + T / 32)
    (hBalance : (∫ t in 0..T, Y t) =
      (∫ t in 0..T, v t ^ 2) - (∫ t in 0..T, u t) - Y T)
    (hu : (∫ t in 0..T, u t) ≤ T / 4194304) (hY : Y T ≤ T / 4194304)
    (hEndpoint : |xEnd| = r * Real.exp ((∫ t in 0..T, Y t) - 3 * T / 8388608)) :
    r < |xEnd| := by
  have hOccupation := ito_occupation_lower_from_energy v T hT hv hSix hEnergy
  have hExponent : 0 < (∫ t in 0..T, Y t) - 3 * T / 8388608 := by
    linarith only [hOccupation, hBalance, hu, hY, hT]
  have hGain : 1 < Real.exp ((∫ t in 0..T, Y t) - 3 * T / 8388608) := by
    calc
      _ = Real.exp 0 := Real.exp_zero.symm
      _ < _ := Real.exp_lt_exp.mpr hExponent
  calc
    r = r * 1 := (mul_one r).symm
    _ < _ := mul_lt_mul_of_pos_left hGain hr
    _ = |xEnd| := hEndpoint.symm

end QuantumAlgorithmResearchTests.NsdeWienerItoOccupationQueryObstructionRegression
