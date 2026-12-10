module

public import Init.Data.Int.Lemmas
import Lean.Elab.Tactic.Omega

/-!

# Integer energy bounds for complex-frequency Koopman residuals
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification

/-- Squared edge residual at a real test vector and a complex frequency,
    after clearing a common denominator. -/
def edgeEnergy (destination sourceReal sourceImag : Int) : Int :=
  (destination - sourceReal) * (destination - sourceReal) + sourceImag * sourceImag

/-- Flipping one destination sign adds four times the real cross term.
    The imaginary frequency component contributes equally to both edge energies. -/
theorem marked_edge_delta (b x y : Int) :
    edgeEnergy (-b) x y - edgeEnergy b x y = 4 * (b * x) := by
  have hneg : -b - x = -(b + x) := by omega
  unfold edgeEnergy
  rw [hneg, Int.neg_mul_neg]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm x b]
  omega

/-- Clearing a common denominator in the positive-real-frequency keep energy
    gives a squared distance bound to the public frequency one. Here
    `x / unit`, `y / unit` and `rayleigh / unit` are the real part,
    imaginary part and real Rayleigh quotient, respectively. -/
theorem keep_frequency {x y unit rayleigh energy : Int}
    (hx : 0 ≤ x) (hp : rayleigh ≤ unit)
    (hkeep : unit * unit + x * x + y * y - 2 * (x * rayleigh) ≤ energy) :
    (unit - x) * (unit - x) + y * y ≤ energy := by
  have hmul := Int.mul_le_mul_of_nonneg_left hp hx
  simp only [Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm unit x]
  omega

/-- Clearing denominators in the keep-branch inequality yields a bound on
    off-direction mass when the real frequency is at least half the unit scale.
    The energy and offset on this scale include the inverse graph spectral gap. -/
theorem keep_direction {energy offset coefficient unit off : Int}
    (henergy : offset + coefficient * off ≤ energy)
    (hoffset : 0 ≤ offset) (hoff : 0 ≤ off) (hcoefficient : unit ≤ 2 * coefficient)
    (hunit : 0 ≤ unit) :
    offset ≤ energy ∧ unit * off ≤ 2 * energy := by
  have hHalf := Int.mul_le_mul_of_nonneg_right hcoefficient hoff
  have hMass := Int.mul_nonneg hunit hoff
  rw [Int.mul_assoc] at hHalf
  omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification
