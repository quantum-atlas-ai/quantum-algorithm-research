import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ExecutableUPM
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler RationalDirectionIntervals WholeGraphMatchingEnergy
open ExecutableUPM

-- Empty physical registers and empty matchings do not force grid evaluation.
example (ζ ρ : ℚ) (X : Fin 0 → Fin 3 → ℚ) (d : ℕ) (bits : Reg (0 * d)) :
    word X ζ ρ [] d bits = [] := by
  simp [word, unmatched, List.finRange, singleWord, matchingWord]

-- The runtime matching uses a sorted finite edge list, never reference toList.
example {n m : ℕ} (src dst : Fin m → Fin n) :
    canonicalMatching src dst (GeneralGraphStateRounding.emptyGraphMatchingIndex src dst) = [] := by
  simp [canonicalMatching, GeneralGraphStateRounding.emptyGraphMatchingIndex]

-- Literal original full-register target, including singleton source labels.
-- No Codes/Phases, target coordinates or local operator errors are premises.
example {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (M : List (Fin n × Fin n)) (hM : PhysicalGlobalState.IsValidMatching M)
    (hg : ∀ p ∈ M, 0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2))))
    (d : ℕ) (bits : Reg (n * d)) :
    (executeDensity (word X ζ ρ M d bits)).PosSemidef ∧
      Matrix.trace (executeDensity (word X ζ ρ M d bits)) = 1 ∧
      (executeDensity (word X ζ ρ M d bits) -
        outerProduct (ActualPureHybridTarget.upmVector (fun v => exactDirection (X v)) M d bits)).traceNorm ≤
          6 * (n : ℝ) * (ζ : ℝ) :=
  word_density_error X ζ ρ hζ hζ1 hρ hlo M hM hg d bits

-- Reordering edges preserves the existing amplitude, not merely its density.
example {n m : ℕ} (src dst : Fin m → Fin n)
    (j : GeneralGraphStateRounding.GraphMatchingIndex src dst)
    (vb : Fin n → Fin 3 → ℝ) (d : ℕ) (bits : Reg (n * d)) :
    ActualPureHybridTarget.upmVector vb (canonicalMatching src dst j) d bits =
      ActualPureHybridTarget.upmVector vb (GeneralGraphStateRounding.graphMatchingCandidate src dst j) d bits :=
  upmVector_perm vb _ _ (canonicalMatching_perm src dst j) d bits
