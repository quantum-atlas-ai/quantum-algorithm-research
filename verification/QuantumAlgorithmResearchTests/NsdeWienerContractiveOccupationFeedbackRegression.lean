module

public import QuantumAlgorithmResearch.NsdeWiener.ContractiveOccupationFeedback

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incremental energy under the centered Itô bridge forcing
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerContractiveOccupationFeedbackRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- Shifting the reference abscissa by the actual bridge displacement
leaves the positive occupation condition intact. The energy pairing
for the shifted difference is bounded by damping plus the forcing
from this displacement and the deterministic cell correction. -/
theorem corrected_ito_bridge_energy_pairing_le
    (a b omega decay x y xc yc sigma bridge h : ℝ)
    (hd : 0 < decay) (ha : decay ≤ a) (hb : decay ≤ b) (hOmega : 0 ≤ omega)
    (hy : 0 ≤ y) (hyc : 0 ≤ yc) :
    let vx := x - (xc + sigma * bridge)
    let vy := y - yc
    let forceX := -(a + omega * yc) * (sigma * bridge)
    let forceY := 2 * omega * xc * (sigma * bridge) +
      omega * sigma ^ 2 * (bridge ^ 2 - h / 6)
    2 * vx * ((occupationFeedbackDrift a b omega x y).1 -
        (occupationFeedbackDrift a b omega xc yc).1) +
      vy * ((occupationFeedbackDrift a b omega x y).2 -
        (occupationFeedbackDrift a b omega xc yc).2 - h * (omega * sigma ^ 2) / 6) ≤
      -(decay / 2) * (2 * vx ^ 2 + vy ^ 2) +
        (2 * forceX ^ 2 + forceY ^ 2) / (2 * decay) := by
  let shifted := xc + sigma * bridge
  let vx := x - shifted
  let vy := y - yc
  let forceX := -(a + omega * yc) * (sigma * bridge)
  let forceY := 2 * omega * xc * (sigma * bridge) +
    omega * sigma ^ 2 * (bridge ^ 2 - h / 6)
  let truth := occupationFeedbackDrift a b omega x y
  let reference := occupationFeedbackDrift a b omega xc yc
  let moved := occupationFeedbackDrift a b omega shifted yc
  have hStable :
      2 * vx * (truth.1 - moved.1) + vy * (truth.2 - moved.2) ≤
        -decay * (2 * vx ^ 2 + vy ^ 2) :=
    occupation_feedback_drift_contracts a b omega decay x y shifted yc ha hb hOmega hy hyc
  have hDouble : 0 < 2 * decay := mul_pos (by norm_num) hd
  have hYoung (u v : ℝ) : u * v ≤ decay / 2 * u ^ 2 + v ^ 2 / (2 * decay) := by
    apply (mul_le_mul_iff_right₀ hDouble).1
    calc
      _ ≤ (decay * u) ^ 2 + v ^ 2 := by nlinarith only [sq_nonneg (decay * u - v)]
      _ = _ := by
        field_simp [hd.ne']
  have hForce : 2 * vx * forceX + vy * forceY ≤
      decay / 2 * (2 * vx ^ 2 + vy ^ 2) +
        (2 * forceX ^ 2 + forceY ^ 2) / (2 * decay) := by
    calc
      _ = 2 * (vx * forceX) + vy * forceY := by ring
      _ ≤ 2 * (decay / 2 * vx ^ 2 + forceX ^ 2 / (2 * decay)) +
          (decay / 2 * vy ^ 2 + forceY ^ 2 / (2 * decay)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hYoung vx forceX) (by norm_num))
          (hYoung vy forceY)
      _ = _ := by rw [add_div]; ring
  change 2 * vx * (truth.1 - reference.1) +
      vy * (truth.2 - reference.2 - h * (omega * sigma ^ 2) / 6) ≤
    -(decay / 2) * (2 * vx ^ 2 + vy ^ 2) +
      (2 * forceX ^ 2 + forceY ^ 2) / (2 * decay)
  calc
    _ = (2 * vx * (truth.1 - moved.1) + vy * (truth.2 - moved.2)) +
        (2 * vx * forceX + vy * forceY) := by
      simp only [truth, reference, moved, shifted, forceX, forceY, occupationFeedbackDrift]
      ring
    _ ≤ -decay * (2 * vx ^ 2 + vy ^ 2) +
        (decay / 2 * (2 * vx ^ 2 + vy ^ 2) +
          (2 * forceX ^ 2 + forceY ^ 2) / (2 * decay)) := add_le_add hStable hForce
    _ = _ := by ring

end QuantumAlgorithmResearchTests.NsdeWienerContractiveOccupationFeedbackRegression
