module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Spectral coercivity for a two-channel occupation frequency

The off-diagonal is halved because each mixed occupation is a single
Fourier coordinate of the real symmetric Gram matrix.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The two ordered spectral frequencies of the symmetric matrix
with diagonal entries `a`, `c` and mixed entry `b / 2`. -/
@[expose]
public noncomputable def occupationFrequencyPair (a b c : ℝ) : ℝ × ℝ :=
  let gap := Real.sqrt ((a - c) ^ 2 + b ^ 2)
  ((a + c + gap) / 2, (a + c - gap) / 2)

/-- The spectral frequencies solve the characteristic equation with
the off-diagonal contribution for a single mixed occupation. -/
public theorem occupation_frequency_characteristic (a b c : ℝ) :
    let f := occupationFrequencyPair a b c
    (f.1 - a) * (f.1 - c) = (b / 2) ^ 2 ∧
      (f.2 - a) * (f.2 - c) = (b / 2) ^ 2 := by
  let gap := Real.sqrt ((a - c) ^ 2 + b ^ 2)
  have hgap : gap ^ 2 = (a - c) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change (((a + c + gap) / 2 - a) * ((a + c + gap) / 2 - c) = (b / 2) ^ 2) ∧
    (((a + c - gap) / 2 - a) * ((a + c - gap) / 2 - c) = (b / 2) ^ 2)
  constructor
  · calc
      _ = (gap ^ 2 - (a - c) ^ 2) / 4 := by ring
      _ = _ := by rw [hgap]; ring
  · calc
      _ = (gap ^ 2 - (a - c) ^ 2) / 4 := by ring
      _ = _ := by rw [hgap]; ring

/-- The squared spectral radius controls the squared Euclidean length
of the three independent Fourier coordinates. Thus every high-frequency
direction leaves a large scalar frequency after the channel rotation. -/
public theorem occupation_frequency_max_eigen_sq (a b c : ℝ) :
    let f := occupationFrequencyPair a b c
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 4 * max (f.1 ^ 2) (f.2 ^ 2) := by
  let f := occupationFrequencyPair a b c
  let gap := Real.sqrt ((a - c) ^ 2 + b ^ 2)
  have hgap : gap ^ 2 = (a - c) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have htrace : f.1 ^ 2 + f.2 ^ 2 = a ^ 2 + c ^ 2 + b ^ 2 / 2 := by
    change ((a + c + gap) / 2) ^ 2 + ((a + c - gap) / 2) ^ 2 = _
    calc
      _ = ((a + c) ^ 2 + gap ^ 2) / 2 := by ring
      _ = _ := by rw [hgap]; ring
  have hp : f.1 ^ 2 ≤ max (f.1 ^ 2) (f.2 ^ 2) := le_max_left _ _
  have hm : f.2 ^ 2 ≤ max (f.1 ^ 2) (f.2 ^ 2) := le_max_right _ _
  calc
    _ ≤ 2 * (f.1 ^ 2 + f.2 ^ 2) := by nlinarith only [htrace, sq_nonneg a, sq_nonneg c]
    _ ≤ _ := by linarith only [hp, hm]

end QuantumAlgorithmResearch.NsdeWiener
