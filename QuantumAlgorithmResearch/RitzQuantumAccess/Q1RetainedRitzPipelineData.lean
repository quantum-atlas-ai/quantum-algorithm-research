import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThresholdData
set_option backward.isDefEq.respectTransparency false
/-!
# Ritz pipeline with explicit sharing of its six scalar outputs

The core below retains t/r/s and
passes those same values to both Schur assembly and Ritz-lift assembly.
Cosine/angle/pi production and label dispatch remain outside this declared
scalar-core ledger. The scan interpretation does not measure host runtime or
the execution of fee instrumentation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

structure Q1RetainedParameterRun where
  t₁ : ℤ
  t₂ : ℤ
  r₁ : ℤ
  r₂ : ℤ
  s₁ : ℤ
  s₂ : ℤ
  charge : ℕ

def q1RetainedParameterScan (z₁ z₂ : ℤ) (q : ℕ) : Q1RetainedParameterRun :=
  let t₁ := q1DyadicTScan z₁ q q
  let t₂ := q1DyadicTScan z₂ q q
  let r₁ := q1DyadicRScan z₁ q q q
  let r₂ := q1DyadicRScan z₂ q q q
  let s₁ := q1DyadicSScan z₁ q q
  let s₂ := q1DyadicSScan z₂ q q
  ⟨t₁.value,t₂.value,r₁.value,r₂.value,s₁.value,s₂.value,
    t₁.charge+t₂.charge+r₁.charge+r₂.charge+s₁.charge+s₂.charge⟩

def q1RetainedRitzCoreScan (z₁ z₂ : ℤ) (q d b : ℕ) : Q1IntegerRitzCorrectionRun :=
  let R := q1RetainedParameterScan z₁ z₂ q
  let M := q1IntegerSchurMatrixScan R.t₁ R.t₂ R.r₁ R.r₂ R.s₁ R.s₂ q
  let I := q1IntegerSchurInverseScan M.denominator M.entries d
  let L := q1IntegerRitzLiftScan R.t₁ R.t₂ R.r₁ R.r₂ q
  let C := q1IntegerRitzCorrectionScan L.denominator L.entries I.entries d b
  ⟨C.denominator,C.entries,R.charge+M.charge+I.charge+L.charge+C.charge⟩

def q1AngleRetainedRitzCorrectionScan (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) : Q1IntegerRitzCorrectionRun :=
  let q := 2*N.size+B+7
  let z₁ := q1AngleCosineNumerator N j q q q
  let z₂ := q1AngleCosineNumerator N l q q q
  q1RetainedRitzCoreScan z₁ z₂ q d b

def q1AngleRetainedAllRitzCorrectionScan (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) : Q1IntegerRitzCorrectionRun :=
  if (j,l)=(0,0) then q1IntegerZeroGreenScan b
  else q1AngleRetainedRitzCorrectionScan N j l B d b

def q1AngleRetainedEntryThresholdScan (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) : Q1SignedThresholdRun :=
  let C := q1AngleRetainedAllRitzCorrectionScan N j l B d b
  let T := q1SignedThresholdScan b (C.entries i k)
  ⟨T.threshold,C.charge+T.charge⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
