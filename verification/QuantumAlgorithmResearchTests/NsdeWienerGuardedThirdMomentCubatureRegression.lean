module

public import QuantumAlgorithmResearch.NsdeWiener.GuardedThirdMomentCubature

import Mathlib.Tactic.Ring

/-!
# Physical third mixed moment of the fourth-order Wiener rule
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerGuardedThirdMomentCubatureRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Map a residual direction to its physical ordinate increment at the
endpoint normal and twelve protected normals. -/
def guardedOrdinate (z : Fin 13 → ℝ) (v : Fin 15 → ℝ) : ℝ :=
  v 1 + ∑ j, z j * v j.succ.succ

/-- The actual positive and negative cubic pairs, together with the
symmetric covariance filler, deliver the signed physical
`r_x * (r_y)^2` contraction of the cubic directions. -/
theorem guarded_physical_cubic_mixture
    {I : Type*} [Fintype I] (weight : I → ℝ) (direction : I → Fin 15 → ℝ)
    (z : Fin 13 → ℝ) (column : Fin 15 → Fin 15 → ℝ)
    (L s fillWeight : ℝ) (hL : 0 < L) :
    let a (i : I) := direction i 0
    let b (i : I) := guardedOrdinate z (direction i)
    let p (i : I) := 4 * max (weight i) 0 / (3 * L ^ 3)
    let n (i : I) := 4 * max (-weight i) 0 / (3 * L ^ 3)
    (∑ i, ((p i * ((L * a i) * (L * b i) ^ 2) +
        (2 * p i) * ((-(L / 2) * a i) * (-(L / 2) * b i) ^ 2)) +
      (n i * ((L * -a i) * (L * -b i) ^ 2) +
        (2 * n i) * ((-(L / 2) * -a i) * (-(L / 2) * -b i) ^ 2)))) +
      (∑ j, fillWeight * ((s * column j 0) * (s * guardedOrdinate z (column j)) ^ 2 +
        (-s * column j 0) * (-s * guardedOrdinate z (column j)) ^ 2)) =
      ∑ i, weight i * a i * b i ^ 2 := by
  dsimp only
  have hSymmetric :
      (∑ j, fillWeight * ((s * column j 0) * (s * guardedOrdinate z (column j)) ^ 2 +
        (-s * column j 0) * (-s * guardedOrdinate z (column j)) ^ 2)) = 0 := by
    calc
      _ = ∑ _j : Fin 15, (0 : ℝ) := Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by simp
  rw [hSymmetric, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [pow_two, mul_assoc] using
    guarded_signed_pairs_cubic (weight i) L (direction i 0)
      (guardedOrdinate z (direction i)) (guardedOrdinate z (direction i)) hL

/-- Cubic polarization reconstructs the physical mixed moment from
four directional cubic evaluations for an arbitrary pair of guarded
residual readouts. -/
theorem guarded_physical_mixed_polarization (z : Fin 13 → ℝ) (v : Fin 15 → ℝ) :
    let x := v 0
    let y := guardedOrdinate z v
    24 * (x * y ^ 2) =
      (x + y + y) ^ 3 - (x + y - y) ^ 3 -
        (x - y + y) ^ 3 - (-x + y + y) ^ 3 := by
  simpa only [pow_two, mul_assoc] using
    guarded_cubic_polarization (v 0) (guardedOrdinate z v) (guardedOrdinate z v)

/-- In the physical upper-coordinate and ordinate readouts, the four
polarized directions consume no covariance between distinct base
directions. Their contribution uses only the three matched products. -/
theorem guarded_physical_polarization_covariance
    (z : Fin 13 → ℝ) (u v w : Fin 15 → ℝ) :
    let a := u 0
    let b := v 0
    let c := w 0
    let x := guardedOrdinate z u
    let y := guardedOrdinate z v
    let t := guardedOrdinate z w
    (a + b + c) * (x + y + t) + (a + b - c) * (x + y - t) +
      (a - b + c) * (x - y + t) + (-a + b + c) * (-x + y + t) =
      4 * (a * x + b * y + c * t) := by
  exact guarded_four_direction_covariance (u 0) (v 0) (w 0)
    (guardedOrdinate z u) (guardedOrdinate z v) (guardedOrdinate z w)

end QuantumAlgorithmResearchTests.NsdeWienerGuardedThirdMomentCubatureRegression
