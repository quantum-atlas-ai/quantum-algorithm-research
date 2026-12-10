module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialData
/-! # Executable Gaussian-rational binomial certificates

The finite input is a pair of rationals for each complex coefficient.
All generated certificate entries are rational pairs; only their interpretation
and the subsequent numerical unitary gates are noncomputable.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

noncomputable def rationalBinomialComplex (c : ℚ × ℚ) : ℂ :=
  (c.1 : ℂ) + (c.2 : ℂ) * Complex.I

def rationalBinomialComplexSize (c : ℚ × ℚ) : ℚ := |c.1| + |c.2|
def rationalBinomialComplexSquare (c : ℚ × ℚ) : ℚ := c.1^2 + c.2^2

/-- A homogeneous rational upper enclosure of the true complex norm. -/
def rationalBinomialComplexUpper (c : ℚ × ℚ) (ε : ℚ) : ℚ :=
  let s := rationalBinomialComplexSize c
  let N := rationalBinomialGrid ε
  s * (rationalBinomialSqrtDown (rationalBinomialComplexSquare c / s^2) N + 1/N)

/-- Split the relative allowance between norm enclosure and amplitude rounding. -/
def rationalBinomialComplexSlack (τ : ℚ) : ℚ := τ / (4*(1+τ))

def rationalBinomialComplexScale (d z : ℚ × ℚ) (τ : ℚ) : ℚ :=
  let ε := rationalBinomialComplexSlack τ
  rationalBinomialScale (rationalBinomialComplexUpper d ε) (rationalBinomialComplexUpper z ε) ε

def rationalBinomialComplexAmplitude (d z : ℚ × ℚ) (τ : ℚ) : ℚ :=
  let ε := rationalBinomialComplexSlack τ
  rationalBinomialAmplitude (rationalBinomialComplexUpper d ε) (rationalBinomialComplexUpper z ε) ε

def rationalBinomialComplexInternal (d z : ℚ × ℚ) (τ : ℚ) : ℚ × ℚ :=
  let a := 2 * rationalBinomialComplexScale d z τ * rationalBinomialComplexAmplitude d z τ ^ 2
  (z.1/a, z.2/a)

/-- This rational guard certifies the complex transfer, without a floating norm. -/
def rationalBinomialComplexCheck (d z : ℚ × ℚ) (τ : ℚ) : Bool :=
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  let D := rationalBinomialComplexUpper d (rationalBinomialComplexSlack τ)
  decide (0 < β ∧ 0 ≤ t ∧ 0 ≤ D ∧ rationalBinomialComplexSquare d ≤ D^2 ∧
    rationalBinomialComplexSquare u ≤ 1 ∧ t^2 + D/β ≤ 1 ∧
    2*t^2*u.1 = z.1/β ∧ 2*t^2*u.2 = z.2/β)

noncomputable def rationalBinomialComplexWord {S : Type} [Fintype S] [DecidableEq S]
    (d z : ℚ × ℚ) (τ : ℚ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  reenteredQuadraticWord (S := S) (rationalBinomialComplexAmplitude d z τ : ℝ)
    (rationalBinomialComplex (rationalBinomialComplexInternal d z τ)) D P

end QuantumAlgorithmResearch.MultivarNorm
