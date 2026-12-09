import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AliasData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Consumer
/-!
# Dimensionless Ritz data of a signed Q1 alias block

The coupling, lift, and correction are explicit matrices built from the same
scalar formulas as `q1SymbolSchur`. No norm or inverse bound is part of a
structure field. The coarse/detail order is `(00; 01,10,11)`.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The actual coarse inverse times coupling, as a one-row matrix. -/
noncomputable def q1SymbolCoupling (c₁ c₂ : ℝ) : Matrix (Fin 1) (Fin 3) ℂ :=
  let t₁ := 3 * (1 - c₁ ^ 2) / (1 + 2 * c₁ ^ 2)
  let t₂ := 3 * (1 - c₂ ^ 2) / (1 + 2 * c₂ ^ 2)
  let r₁ := 3 * c₁ / Real.sqrt (4 - c₁ ^ 2)
  let r₂ := 3 * c₂ / Real.sqrt (4 - c₂ ^ 2)
  fun _ => ![((t₂ * r₂ / (t₁ + t₂) : ℝ) : ℂ),
    ((t₁ * r₁ / (t₁ + t₂) : ℝ) : ℂ), 0]

/-- The dimensionless Ritz lift, retaining the actual sign of each coupling. -/
noncomputable def q1SymbolRitzLift (c₁ c₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 3) ℂ := fun i j =>
  if i = (0, 0) then -q1SymbolCoupling c₁ c₂ 0 j
  else if i = q1DetailIndex j then 1 else 0

/-- The dimensionless correction using the actual Schur matrix inverse. -/
noncomputable def q1SymbolRitzCorrection (c₁ c₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  q1SymbolRitzLift c₁ c₂ * (q1SymbolSchur c₁ c₂)⁻¹ * (q1SymbolRitzLift c₁ c₂)ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess
