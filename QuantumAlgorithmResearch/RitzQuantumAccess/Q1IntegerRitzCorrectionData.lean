import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzLiftData
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer 4x4 joint Ritz correction block and all-frequency pipeline

Given the 4x3 integer Ritz lift `(K, L)` over shared positive denominator `K`
and the 3x3 finite signed Schur inverse `W` at dyadic scale `2^d`, the unrounded
4x4 joint correction block `J * S_inv * Jᴴ` equals `(1 / (2^d * K^2)) • (L * W * Lᵀ)`.
This module defines the scan-charged 3-term integer dot product `q1IntegerDot3Scan`,
the scaled binary division `q1IntegerScaledDivScan`, the 16-entry 4x4 joint
correction run `q1IntegerRitzCorrectionScan`, the explicit zero-mode branch
`q1IntegerZeroGreenScan`, and the unified all-frequency pipeline
`q1AngleAllRitzCorrectionScan`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

structure Q1IntegerRitzCorrectionRun where
  denominator : ℤ
  entries : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ
  charge : ℕ

/-- Executed 3-element integer dot product charging three binary products and two additions. -/
def q1IntegerDot3Scan (u v : Fin 3 → ℤ) : GaussianScanResult ℤ :=
  let p₀ := gaussianScanIntMul (u 0) (v 0)
  let p₁ := gaussianScanIntMul (u 1) (v 1)
  let p₂ := gaussianScanIntMul (u 2) (v 2)
  let s₀₁ := gaussianScanIntAdd p₀.value p₁.value
  let s := gaussianScanIntAdd s₀₁.value p₂.value
  ⟨s.value, p₀.charge + p₁.charge + p₂.charge + s₀₁.charge + s.charge⟩

/-- Executed scaled signed division `(scale * num) / denAbs` charging multiplication and division. -/
def q1IntegerScaledDivScan (scale num : ℤ) (denAbs : ℕ) : GaussianScanResult ℤ :=
  let prod := gaussianScanIntMul scale num
  let quot := gaussianScanIntDiv prod.value denAbs
  ⟨quot.value, prod.charge + quot.charge⟩

/-- Executed integer 4x4 joint Ritz correction block `(2^b * (L * W * Lᵀ)) / |2^d * K^2|`. -/
def q1IntegerRitzCorrectionScan (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (d b : ℕ) : Q1IntegerRitzCorrectionRun :=
  let inputCopies := K.natAbs.size + 1 +
    (∑ i : Fin 2 × Fin 2, ∑ m : Fin 3, ((L i m).natAbs.size + 1)) +
    (∑ m : Fin 3, ∑ n : Fin 3, ((W m n).natAbs.size + 1))
  let U : Fin 2 × Fin 2 → Fin 3 → GaussianScanResult ℤ :=
    fun i m => q1IntegerDot3Scan (fun k => L i k) (fun k => W k m)
  let M : Fin 2 × Fin 2 → Fin 2 × Fin 2 → GaussianScanResult ℤ :=
    fun i j => q1IntegerDot3Scan (fun m => (U i m).value) (fun m => L j m)
  let powD := gaussianScanNatPow2 d
  let scaleD := gaussianScanNatCast powD.value
  let K2 := gaussianScanIntMul K K
  let den := gaussianScanIntMul scaleD.value K2.value
  let denCopy := den.value.natAbs.size + 1
  let powB := gaussianScanNatPow2 b
  let scaleB := gaussianScanNatCast powB.value
  let divs : Fin 2 × Fin 2 → Fin 2 × Fin 2 → GaussianScanResult ℤ :=
    fun i j => q1IntegerScaledDivScan scaleB.value (M i j).value den.value.natAbs
  let entries : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    fun i j => (divs i j).value
  let outputCopies :=
    ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((entries i j).natAbs.size + 1)
  let chargeU := ∑ i : Fin 2 × Fin 2, ∑ m : Fin 3, (U i m).charge
  let chargeM := ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, (M i j).charge
  let chargeDivs := ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, (divs i j).charge
  ⟨den.value, entries, inputCopies + chargeU + chargeM + powD.charge + scaleD.charge +
    K2.charge + den.charge + denCopy + powB.charge + scaleB.charge + chargeDivs + outputCopies⟩

/-- Executed integer 4x4 zero-mode detail Green block `diag(0, 1/12, 1/12, 1/24)` at scale `2^b`. -/
def q1IntegerZeroGreenScan (b : ℕ) : Q1IntegerRitzCorrectionRun :=
  let powB := gaussianScanNatPow2 b
  let scaleB := gaussianScanNatCast powB.value
  let q12 := gaussianScanIntDiv scaleB.value 12
  let q24 := gaussianScanIntDiv scaleB.value 24
  let entries : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    Matrix.diagonal fun i =>
      if i = (0, 0) then 0 else if i = (1, 1) then q24.value else q12.value
  let copies := 6 + ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((entries i j).natAbs.size + 1)
  ⟨24, entries, powB.charge + scaleB.charge + q12.charge + q24.charge + copies⟩

/-- Legacy label-based composition with its declared scalar-core ledger.
The inverse wrapper does not return its scalar parameters, and the separate
label-to-lift wrapper invokes t/r production again. The explicitly shared
successor in `Q1RetainedRitzPipelineData` retains those parameters and proves
whole-result equality; this definition alone is not an operational sharing
certificate. Cosine/angle/pi production remains outside the ledger. -/
def q1AngleRitzCorrectionScan (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Q1IntegerRitzCorrectionRun :=
  let P := q1AnglePipelineInverseScan N j l B d
  let L := q1AngleRitzLiftScan N j l B
  let C := q1IntegerRitzCorrectionScan L.denominator L.entries P.entries d b
  ⟨C.denominator, C.entries, P.charge + L.charge + C.charge⟩

/-- Complete all-frequency integer 4x4 Ritz correction scan, dispatching `(0, 0)` to `q1IntegerZeroGreenScan`. -/
def q1AngleAllRitzCorrectionScan (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Q1IntegerRitzCorrectionRun :=
  if (j, l) = (0, 0) then q1IntegerZeroGreenScan b
  else q1AngleRitzCorrectionScan N j l B d b

end QuantumAlgorithmResearch.RitzQuantumAccess
