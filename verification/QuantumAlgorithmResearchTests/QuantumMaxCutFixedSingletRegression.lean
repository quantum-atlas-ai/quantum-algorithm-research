import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedSingletPreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP FixedGateExecution FixedBasisPreparation
open ActualBasisPreparation FixedSingletPreparation FiniteAlgorithmContract FiniteSamplingEnergy
open ActualAllCoinHybridEnergy ActualSingletonHybridEnergy ActualHybridOuterMixture
open GeneralGraphStateRounding EndToEndQuantumApproximation

-- Actual gate lists, known-source resets and canonical output bytes.
example : (singletWord ![false, false] [(0, 1)]).length = 4 := by decide +kernel
example : (singletWord ![true, true] [(0, 1)]).length = 8 := by decide +kernel
example : (singletWord ![false, true] [(0, 1)]).length = 6 := by decide +kernel
example : (singletWord ![false, false, true] [(0, 1)]).length = 5 := by decide +kernel
example : (singletOutput ![false, false] [(0, 1)]).length = 47 := by decide +kernel
example : decodeWord 2 (singletOutput ![true, true] [(0, 1)]) =
    some (singletWord ![true, true] [(0, 1)]) := by decide +kernel
example : singletWord (fun i : Fin 0 => Fin.elim0 i) [] = [] := by decide +kernel
example {n : ℕ} (bits : Reg n) : singletWord bits [] = basisWord bits := by
  simp [singletWord, matchingWord]

-- Four fixed letters have the exact signed singlet amplitude, with an
-- arbitrary outside wavefunction. No product spectator state is assumed.
example {n : ℕ} (u v : Fin n) (hne : u ≠ v) (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hgu : ∀ x b, g (setOneQubit u x b) = g x)
    (hgv : ∀ x b, g (setOneQubit v x b) = g x) :
    Run 1 (fixedCircuit (pairWord u v hne)) (zeroPair u v g) =
      fun x => canonicalSinglet (x u, x v) * g x := run_pairWord u v hne g hgu hgv

-- Generic valid matchings, including nonperfect and empty matchings, use
-- the same actual source labels and the original all-zero executed word.
example {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    executeState (singletWord bits M) = singletVector M (labelEquiv n bits) ∧
      executeDensity (decodedWord n (singletOutput bits M)) = singletPath M bits :=
  ⟨executeState_singletWord bits M hM, decoded_singletOutput_density bits M hM⟩
example {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    QueryCount (fixedCircuit (singletWord bits M)) = 0 ∧
      GateCount (fixedCircuit (singletWord bits M)) ≤ 4 * n := singletWord_counts bits M hM
example {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    (decoderInput n (singletOutput bits M)).length ≤ (4 * n + 19) * (4 * n) + n + 2 :=
  decoderInput_singletOutput_length bits M hM
example {n : ℕ} (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    fairBitAverageDensity n (fun bits => executeDensity (singletWord bits M)) = globalSingletDensity M :=
  average_executeDensity_singletWord M hM

-- Same complete four-block source, actual false fallback/outer flags,
-- and original singlet specification. Validity, exact execution and all
-- listed quantum/count/size conclusions are derived, not certificates.
example {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = false)
    (ho : (DyadicHybridMixture.mixCounted a
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.1).1 = false) :
    let basis := (pairEquiv (3 * n * b + a + n * d) n bits).2
    let M := graphMatchingCandidate src dst
      (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
        (emptyGraphMatchingIndex src dst))
    executeDensity (decodedWord n (singletOutput basis M)) =
      allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits ∧
      QueryCount (fixedCircuit (singletWord basis M)) = 0 ∧
      GateCount (fixedCircuit (singletWord basis M)) ≤ 4 * n ∧
      (singletOutput basis M).length ≤ (4 * n + 19) * (4 * n) + 1 :=
  actual_match_gate_output src dst hne T rho xi omega N K hN b s Bhat jSolver a d bits hf ho
