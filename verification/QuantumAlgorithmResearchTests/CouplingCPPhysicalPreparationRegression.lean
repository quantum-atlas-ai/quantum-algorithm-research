import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalPreparation
import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalClosure
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Strict consumers of the SAME actual repeat, quantum paths and final error. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPPhysicalPreparation
open QuantumAlgorithmResearch.CouplingCPCharacterization
open FixedAngle General
open scoped BigOperators Classical ComplexOrder

-- No repetitions is identity; exactly one is the original whole step.
example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k : ℕ) :
    compilerRepeatedProgram n q degree hn rows k 0 = .halt true := rfl
example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k : ℕ) :
    compilerRepeatedProgram n q degree hn rows k 1 = compilerGraphStepProgram n q degree hn rows k := rfl

-- All-physical/all-complex composition, no clean state or success premise.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k (m + 1)).map A =
      (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map A) :=
  compilerRepeatedChannel_succ G q degree hn rows hrows hmem hdegree k m A

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hq : n ≤ 2 ^ q) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix.traceNorm (augmentedGraphEncodedOperator G q degree A) = Matrix.traceNorm A :=
  augmentedGraphEncodedOperator_traceNorm G q degree hq A

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) :
    (augmentedGraphEncodedOperator G q degree A).PosSemidef :=
  augmentedGraphEncodedOperator_posSemidef G q degree A hA

-- Exact legal/clean support at every repetition, including final fallback.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree A) =
        augmentedGraphEncodedOperator G q degree (compilerFaultyLogicalIterate G q hn k m A) :=
  compiler_repeated_clean_closure G q degree hn hq rows hrows hmem hdegree k hk m A

-- Actual whole physical powers have a single raw factor2, independently of m.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    Matrix.traceNorm ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map A) ≤
      2 * Matrix.traceNorm A := compilerRepeatedChannel_traceNorm_le_two G q degree hn rows hrows hmem hdegree k m A

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (k m : ℕ) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerRepeatedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) :=
  compiler_repeated_paths n q degree hn rows hdegree hmax k m

-- All final failures remain in the true CPTP map; no postselection argument.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
      ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
        (augmentedGraphEncodedOperator G q degree A) -
        augmentedGraphEncodedOperator G q degree (originalLiftIterate G hn m A)) / 2 ≤
      2 * (m : ℝ) * (((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) ^ k :=
  compiler_repeated_hybrid_error G q degree hn hq rows hrows hmem hdegree k hk m A hA htr

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree m K : ℕ) (hn : 0 < n) (hm : 0 < m) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
      ((compilerRepeatedChannel G (labelBits n) degree hn rows hrows hmem hdegree (labelRetryCount m K) m).map
        (augmentedGraphEncodedOperator G (labelBits n) degree A) -
        augmentedGraphEncodedOperator G (labelBits n) degree (originalLiftIterate G hn m A)) / 2 ≤
      (1 / 2 : ℝ) ^ K / 4 :=
  compiler_repeated_precision_error G degree m K hn hm rows hrows hmem hdegree A hA htr

-- Complete consumer: density, requested physical error and SAME program bill.
-- Python K>=1; the formal count/error expression extends to K=0.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    let q := labelBits n
    let m := compilerMixingSteps n K
    let k := labelRetryCount m K
    IsDensityOperator ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree A)) ∧
    Matrix.traceNorm
      ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
        (augmentedGraphEncodedOperator G q degree A) -
        augmentedGraphEncodedOperator G q degree (sourceTarget (augmentedGraphStationaryLaw G hn))) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
    ∀ ψ t, t ∈ observedTraces 1 (compilerRepeatedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) :=
  compiler_physical_preparation G degree hn rows hrows hmem hdegree hmax K A hA htr

#print axioms compiler_repeated_clean_closure
#print axioms compilerRepeatedChannel_succ
#print axioms compiler_repeated_paths
#print axioms augmentedGraphEncodedOperator_posSemidef
#print axioms compiler_repeated_hybrid_error
#print axioms compiler_repeated_precision_error
#print axioms compiler_physical_qsample_precision
#print axioms compiler_physical_preparation
end Tests.CouplingCPPhysicalPreparation
