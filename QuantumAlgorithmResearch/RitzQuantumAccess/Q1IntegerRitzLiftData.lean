import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameterScanData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolRitzData
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer 4x3 Ritz lift over a shared positive denominator

The continuous parameterized lift `q1RitzLiftBlock t₁ t₂ r₁ r₂` places
`-t₂*r₂/(t₁+t₂)` and `-t₁*r₁/(t₁+t₂)` in the coarse row `(0,0)` and the
identity on the three detail rows `q1DetailIndex j`. Over dyadic integer inputs
`t_i = p_i / 2^q` and `r_i = n_i / 2^q`, `q1IntegerRitzLiftScan` forms the
shared positive denominator `K = 2^q * (p₁ + p₂)` and the twelve integer lift
entries, charging every binary product, negation, and input/output word copy.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

/-- Parameterized coarse-inverse coupling row for arbitrary real `(t₁, t₂, r₁, r₂)`. -/
noncomputable def q1CouplingRow (t₁ t₂ r₁ r₂ : ℝ) : Matrix (Fin 1) (Fin 3) ℂ :=
  let T := t₁ + t₂
  fun _ => ![((t₂ * r₂ / T : ℝ) : ℂ), ((t₁ * r₁ / T : ℝ) : ℂ), 0]

/-- Parameterized 4x3 Ritz lift for arbitrary real `(t₁, t₂, r₁, r₂)`. -/
noncomputable def q1RitzLiftBlock (t₁ t₂ r₁ r₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 3) ℂ := fun i j =>
  if i = (0, 0) then -q1CouplingRow t₁ t₂ r₁ r₂ 0 j
  else if i = q1DetailIndex j then 1 else 0

structure Q1IntegerRitzLiftRun where
  denominator : ℤ
  entries : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ
  charge : ℕ

/-- Executed integer 4x3 Ritz lift over shared denominator `2^q * (p₁ + p₂)`. -/
def q1IntegerRitzLiftScan (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ) : Q1IntegerRitzLiftRun :=
  let inputs := p₁.natAbs.size + p₂.natAbs.size + n₁.natAbs.size + n₂.natAbs.size + 4
  let power := gaussianScanNatPow2 q
  let Q := gaussianScanNatCast power.value
  let P := gaussianScanIntAdd p₁ p₂
  let K := gaussianScanIntMul Q.value P.value
  let pn₂ := gaussianScanIntMul p₂ n₂
  let c₀ := gaussianScanIntNeg pn₂.value
  let pn₁ := gaussianScanIntMul p₁ n₁
  let c₁ := gaussianScanIntNeg pn₁.value
  let entries : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i j =>
    if i = (0, 0) then (![c₀.value, c₁.value, 0] j)
    else if i = q1DetailIndex j then K.value else 0
  let copies := K.value.natAbs.size + 1 +
    ∑ i : Fin 2 × Fin 2, ∑ j : Fin 3, ((entries i j).natAbs.size + 1)
  ⟨K.value, entries, inputs + power.charge + Q.charge + P.charge + K.charge +
    pn₂.charge + c₀.charge + pn₁.charge + c₁.charge + copies⟩

/-- Label-based integer lift at precision `B`. Its charge covers lift assembly
from the resulting scalar words, not their t/r production. An explicitly
shared caller must retain those scalar outputs and call
`q1IntegerRitzLiftScan` with them. -/
def q1AngleRitzLiftScan (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Q1IntegerRitzLiftRun :=
  let q := 2 * N.size + B + 7
  q1IntegerRitzLiftScan
    (q1AngleTNumerator N j q q q q) (q1AngleTNumerator N l q q q q)
    (q1AngleRNumerator N j q q q q q) (q1AngleRNumerator N l q q q q q) q

end QuantumAlgorithmResearch.RitzQuantumAccess
