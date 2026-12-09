import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurPerturbationData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhaseData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# Signed-integer to quantum comparison-mean threshold bridge data

For a signed integer `x` at dyadic scale `2^b` in `[-32 * 2^b, 32 * 2^b - 1]`,
shifting by `2^(b + 5) = 32 * 2^b` yields an unsigned integer in `[0, 2^(b + 6) - 1]`.
Loading this `(b + 6)`-bit threshold into `q1ComparisonMeanSteps (b + 6)` produces
the exact diagonal corner amplitude `q1ComparisonValue (b + 6) m = (1 / 32) * (x / 2^b)`.
Applying this bridge to the 16 executed entries of `q1AngleAllRitzCorrectionScan`
connects the integer Schur/Ritz pipeline to the physical G24 quantum circuit corners.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

/-- Scan-charged unsigned threshold shift `(x + 2^(b + 5)).toNat` for width `b + 6`. -/
def q1SignedThresholdNatScan (x : ℤ) (b : ℕ) : GaussianScanResult ℕ :=
  let pow := gaussianScanNatPow2 (b + 5)
  let off := gaussianScanNatCast pow.value
  let s := gaussianScanIntAdd x off.value
  let out := s.value.toNat
  let copyCharge := x.natAbs.size + 1 + out.size + 1
  ⟨out, pow.charge + off.charge + s.charge + copyCharge⟩

/-- `(b + 6)`-bit MSB register encoding of the shifted threshold `(x + 2^(b + 5)).toNat`. -/
noncomputable def q1SignedThresholdReg (x : ℤ) (b : ℕ) : Reg (b + 6) :=
  (bitVecEquiv (b + 6)).symm
    ⟨(q1SignedThresholdNatScan x b).value % 2 ^ (b + 6),
      Nat.mod_lt _ (Nat.two_pow_pos (b + 6))⟩

structure Q1ThresholdMatrixRun where
  thresholds : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℕ
  charge : ℕ

/-- Complete classical scan from frequency labels `(j, l)` to 16 unsigned `(b + 6)`-bit thresholds. -/
def q1AngleThresholdScan (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Q1ThresholdMatrixRun :=
  let C := q1AngleAllRitzCorrectionScan N j l B d b
  let T : Fin 2 × Fin 2 → Fin 2 × Fin 2 → GaussianScanResult ℕ :=
    fun i k => q1SignedThresholdNatScan (C.entries i k) b
  let entries : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℕ :=
    fun i k => (T i k).value
  let shiftCharge := ∑ i : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2, (T i k).charge
  ⟨entries, C.charge + shiftCharge⟩

/-- 4x4 matrix of `(b + 6)`-bit threshold registers for the executed Ritz block at `(j, l)`. -/
noncomputable def q1AngleThresholdRegMatrix (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Reg (b + 6)) :=
  let C := q1AngleAllRitzCorrectionScan N j l B d b
  fun i k => q1SignedThresholdReg (C.entries i k) b

/-- 4x4 matrix of physical G24 quantum comparison-mean corner amplitudes for `(j, l)`. -/
noncomputable def q1AngleComparisonCornerBlock (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let M_corner := (q1ComparisonFrame (b + 6))ᴴ *
    reflectionProgramMatrix (q1ComparisonMeanSteps (b + 6)) *
    q1ComparisonFrame (b + 6)
  let R := q1AngleThresholdRegMatrix N j l B d b
  fun i k => M_corner (R i k) (R i k)

/-- Global `4N² × 4N²` block-diagonal comparison-corner operator in alias coordinates. -/
noncomputable def q1AliasBlockComparisonCorner (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1AngleComparisonCornerBlock N k.1 k.2 B d b

/-- Full `2N × 2N` physical-grid operator induced by the quantum comparison-mean corners. -/
noncomputable def q1PeriodicComparisonCorner2D (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Fin (2 * N) × Fin (2 * N)) (Fin (2 * N) × Fin (2 * N)) ℂ :=
  q1PeriodicAliasTransform2D N *
    ((q1FineEnergyScale N)⁻¹ • q1AliasBlockComparisonCorner N B d b) *
    (q1PeriodicAliasTransform2D N)ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess
