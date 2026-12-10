module

import Lean.Elab.Tactic.Omega

/-!

# Parity arithmetic at the intermediate QAOA mixer angle π/8
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QaoaPi8

/-- The complete-graph cut of weight `w` on `2 * N` vertices has constant
phase within each parity class at the first cost angle. -/
theorem cut_mod_four (N w u : Nat) (h : w + u = 2 * N) :
    (w * u) % 4 = if w % 2 = 0 then 0 else (2 * N - 1) % 4 := by
  rw [Nat.mul_mod]
  have hw : w % 4 < 4 := Nat.mod_lt _ (by decide)
  have hu : u % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases (show w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 by omega)
    with hw4 | hw4 | hw4 | hw4 <;>
    rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega)
      with hu4 | hu4 | hu4 | hu4 <;>
    rw [hw4, hu4] <;> split <;> omega

/-- Exponent of the relative cat phase in units of `π/4`.
The pre-mixer factor contributes `2 + 4*N` and the mixer contributes
`2*N - 2*w`, where `w` counts odd negative-edge incidences. -/
def relativeExponent (N w : Int) : Int := 2 + 6 * N - 2 * w

/-- An even weight makes the relative phase real at odd half-size and purely
imaginary at even half-size. -/
theorem relative_exponent_mod_four (N w : Int) (hw : w % 2 = 0) :
    relativeExponent N w % 4 = if N % 2 = 0 then 2 else 0 := by
  unfold relativeExponent
  split <;> omega

/-- The sign of the real relative phase at odd half-size. -/
theorem relative_exponent_odd (k q : Int) :
    relativeExponent (2 * k + 1) (2 * q) % 8 = (4 * (k + q)) % 8 := by
  unfold relativeExponent
  omega

/-- The unnormalised weight of a parity at real relative phase `r`.
Both inputs are signs. Replacing the parity by its opposite annihilates the
cross product, the pointwise cancellation behind the odd-distance zero. -/
theorem opposite_parity_weight_zero (r p : Int)
    (hr : r = 1 ∨ r = -1) (hp : p = 1 ∨ p = -1) :
    (1 + r * p) * (1 + r * (-p)) = 0 := by
  rcases hr with rfl | rfl <;> rcases hp with rfl | rfl <;> decide

end QaoaPi8
