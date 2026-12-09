import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Mathlib.Algebra.Field.GeomSum
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The reset/cyclic-shift family for qsample preparation

The register dimension is `n + 3`. The classical shared random mapping resets
to zero with probability `3/4` and advances around the cycle with probability
`1/4`. The matrices below are the stationary-weighted *adjoint* lift of that
mapping, rather than a newly chosen quantum preparation algorithm.
-/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

open scoped BigOperators

def dimension (n : ℕ) : ℕ := n + 3

abbrev State (n : ℕ) := Fin (dimension n)

def zeroIndex (n : ℕ) : State n := ⟨0, by simp [dimension]⟩

def lastIndex (n : ℕ) : State n := ⟨n + 2, by simp [dimension]⟩

/-- Truncated predecessor; used only under a positive-index premise. -/
def lowerIndex (n : ℕ) (j : State n) : State n :=
  ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- The basis index reached before the first wrap, saturated at zero afterwards. -/
def countdownIndex (n m : ℕ) : State n :=
  ⟨n + 2 - m, by dsimp [dimension]; omega⟩

def cyclicSuccessor (n : ℕ) (j : State n) : State n :=
  if h : j.val + 1 < dimension n then ⟨j.val + 1, h⟩ else zeroIndex n

/-- The actual column-stochastic reset/cyclic-shift transition matrix. -/
noncomputable def classicalKernel (n : ℕ) : Matrix (State n) (State n) ℝ :=
  fun i j => (if i = zeroIndex n then 3 / 4 else 0) +
    (if i = cyclicSuccessor n j then 1 / 4 else 0)

/-- The two copies use the same reset/shift choice. -/
noncomputable def couplingKernel (n : ℕ) :
    Matrix (State n × State n) (State n × State n) ℝ :=
  fun p q =>
    (if p = (zeroIndex n, zeroIndex n) then 3 / 4 else 0) +
    (if p = (cyclicSuccessor n q.1, cyclicSuccessor n q.2) then 1 / 4 else 0)

noncomputable section

def partition (n : ℕ) : ℝ := ∑ j : State n, (1 / 4 : ℝ) ^ j.val

def stationary (n : ℕ) (j : State n) : ℝ :=
  (1 / 4 : ℝ) ^ j.val / partition n

def qsampleAmplitude (n : ℕ) (j : State n) : ℂ :=
  (1 / 2 : ℂ) ^ j.val / (Real.sqrt (partition n) : ℂ)

def target (n : ℕ) : Operator (dimension n) :=
  fun i j => qsampleAmplitude n i * star (qsampleAmplitude n j)

/-- The reset Kraus operator, with its unique nonzero column at zero. -/
def resetKraus (n : ℕ) : Operator (dimension n) :=
  fun i j => if j = zeroIndex n then
    (Real.sqrt (3 / 4 : ℝ) : ℂ) * (1 / 2 : ℂ) ^ i.val else 0

/-- The reset branch written directly in the source's stationary-ratio convention. -/
def sourceResetKraus (n : ℕ) : Operator (dimension n) :=
  fun i j => if j = zeroIndex n then
    (Real.sqrt (3 / 4 : ℝ) : ℂ) *
      (Real.sqrt (stationary n i) / Real.sqrt (stationary n (zeroIndex n)) : ℝ)
    else 0

/-- The adjoint lift moves backwards, with the single stationary-weighted wrap. -/
def shiftKraus (n : ℕ) : Operator (dimension n) :=
  fun i j => if j = zeroIndex n then
    (if i = lastIndex n then (1 / 2 : ℂ) ^ dimension n else 0)
    else if i.val + 1 = j.val then 1 else 0

/-- The shift branch written directly in Definition 6 / equation (57). -/
def sourceShiftKraus (n : ℕ) : Operator (dimension n) :=
  fun i j => if j = cyclicSuccessor n i then
    (1 / 2 : ℂ) * (Real.sqrt (stationary n i) / Real.sqrt (stationary n j) : ℝ)
    else 0

def step (n : ℕ) : Operator (dimension n) →ₗ[ℂ] Operator (dimension n) :=
  conjBranch (shiftKraus n) + conjBranch (resetKraus n)

def basisProjector {n : ℕ} (k : State n) : Operator (dimension n) :=
  fun i j => if i = k ∧ j = k then 1 else 0

def quantumIterate (n m : ℕ) (ρ : Operator (dimension n)) : Operator (dimension n) :=
  ((step n : Operator (dimension n) → Operator (dimension n))^[m]) ρ

def classicalSurvival (n m : ℕ) (q : State n × State n) : ℝ :=
  ∑ p : State n × State n, if p.1 ≠ p.2 then (couplingKernel n ^ m) p q else 0

def halfTraceDistance (n : ℕ) (ρ σ : Operator (dimension n)) : ℝ :=
  Matrix.traceNorm (ρ - σ) / 2

end

end QuantumAlgorithmResearch.CouplingQsampleLifting
