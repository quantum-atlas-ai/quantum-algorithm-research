import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridDataSize
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalDataSize
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PellGridTable PellGateParameters PellRationalSelection Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize PellGridDataSize

-- Arithmetic bounds refer to actual reduced fields, even when a fraction
-- cancels completely or an inverse's input is zero.
example {b : ℕ} {x : ℚ} (h : x.num.natAbs ≤ 2 ^ b ∧ x.den ≤ 2 ^ b) :
    x⁻¹.num.natAbs ≤ 2 ^ b ∧ x⁻¹.den ≤ 2 ^ b := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.inv h
example {b c : ℕ} {x y : ℚ}
    (hx : x.num.natAbs ≤ 2 ^ b ∧ x.den ≤ 2 ^ b)
    (hy : y.num.natAbs ≤ 2 ^ c ∧ y.den ≤ 2 ^ c) :
    (x + y).num.natAbs ≤ 2 ^ (b + c + 1) ∧ (x + y).den ≤ 2 ^ (b + c + 1) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.add hx hy

example (d : ℕ) :
    (piRatApprox d).num.natAbs ≤ 2 ^ (18 * (d + 3) ^ 2 + 2 * (d + 3) + 7) ∧
    (piRatApprox d).den ≤ 2 ^ (18 * (d + 3) ^ 2 + 2 * (d + 3) + 7) := pi_bound d

-- Full literal table consumer. This q-only budget visibly uses addition,
-- multiplication and fixed powers, with no hidden precision-exponential term.
example (k : ℕ) (i : Triple k) (u v : Fin 2) :
    let q := denominator k
    let C := 36000 * q ^ 2
    let B := 1024 * ((4 * (18 * (C + 3) ^ 2 + 2 * (C + 3) + 7 + 3 * q + 3 + C + 1) + 3) * C ^ 3 + 1)
    (certifiedTable k i u v).1.num.natAbs ≤ 2 ^ B ∧
    (certifiedTable k i u v).1.den ≤ 2 ^ B ∧
    (certifiedTable k i u v).2.num.natAbs ≤ 2 ^ B ∧
    (certifiedTable k i u v).2.den ≤ 2 ^ B := by
  intro q C B
  have h := certified_bound k i u v
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

-- The binary-span measure is also on those same actual normalized fields.
example (k : ℕ) (i : Triple k) (u v : Fin 2) :
    1 + Nat.clog 2 ((certifiedTable k i u v).1.num.natAbs + 1) +
      Nat.clog 2 ((certifiedTable k i u v).1.den + 1) ≤ 2 * gridPolynomial (denominator k) + 3 ∧
    1 + Nat.clog 2 ((certifiedTable k i u v).2.num.natAbs + 1) +
      Nat.clog 2 ((certifiedTable k i u v).2.den + 1) ≤ 2 * gridPolynomial (denominator k) + 3 :=
  certified_span k i u v

example : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 0 ((123456789 : ℚ) / 123456789) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 0 ((0 : ℚ)⁻¹) := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound
  decide +kernel
example : (squareLoop ((3 / 5, 4 / 5) : GaussianRat) 2).1 = (-527 / 625, -336 / 625) := by decide +kernel
example : (countedCayleyPhase (1 / 3) 2).1.1.den ≤ 2 ^ 40 ∧
    (countedCayleyPhase (1 / 3) 2).1.2.den ≤ 2 ^ 40 := by decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.binarySpan (piRatApprox 2) > 130 := by decide +kernel
example : phaseData 0 0 2 = (1, 0) := by decide +kernel
