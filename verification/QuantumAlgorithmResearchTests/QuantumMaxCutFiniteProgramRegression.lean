import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateEnergyConsumer
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling

private def fourCategory : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 4 :=
  Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights ![0, 1, 2, 1]
    (by intro j; fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])

private theorem decoded_pair {N b : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (bits : Reg b) (j : Fin N)
    (h : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff C b j.val ≤ (bitVecEquiv b bits).val ∧
      (bitVecEquiv b bits).val < Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff C b (j.val + 1)) :
    Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C b bits = (some j, j.val + 1) := by
  have hh := (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_interval C b bits j).2 h
  exact Prod.ext hh ((Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_comparisons C b bits).2 j hh)

-- Repeated CDF endpoints are empty buckets, but the real linear scan still
-- charges visiting them. The first bit is the most significant bit.
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted fourCategory 2 ![false, false] = (some 1, 2) := by
  apply decoded_pair
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights, Finset.sum_filter,
    Fin.sum_univ_succ]
  decide
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted fourCategory 2 ![false, true] = (some 2, 3) := by
  apply decoded_pair
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights, Finset.sum_filter,
    Fin.sum_univ_succ]
  decide
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted fourCategory 2 ![true, false] = (some 2, 3) := by
  apply decoded_pair
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights, Finset.sum_filter,
    Fin.sum_univ_succ]
  decide
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted fourCategory 2 ![true, true] = (some 3, 4) := by
  apply decoded_pair
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights, Finset.sum_filter,
    Fin.sum_univ_succ]
  decide

-- Zero random bits still give one deterministic draw with no retry, even
-- when rounding makes all earlier categories empty.
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted fourCategory 0 (fun i => Fin.elim0 i) = (some 3, 4) := by
  apply decoded_pair
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights, Finset.sum_filter,
    Fin.sum_univ_succ]

example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass fourCategory 2 = 1 / 2 := by
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights, Finset.sum_filter,
    Fin.sum_univ_succ]
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass fourCategory 2 2 = 1 / 2 := by
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.bucketWeight, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, fourCategory, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights,
    Finset.sum_filter, Fin.sum_univ_succ]

-- The cost is inherited from the actual fair-bit program, not attached as an
-- arbitrary declared bound to an independently specified output function.
example {N : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (z : (Option (Fin N) × ℕ) × ℕ) (hz : z ∈ (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleProgram C b).support) :
    z.1.1 ≠ none ∧ z.1.2 ≤ N ∧ z.2 = b := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleProgram_paths C b z hz

example : Fintype.card (LocalGate 0) = 0 := by decide
example : Fintype.card (LocalGate 1) = 7 := by decide
example : Fintype.card (LocalGate 2) = 16 := by decide

example : GateCount (fixedCircuit (n := 2)
    [.inl (.h, 0), .inr ⟨(0, 1), by decide⟩, .inl (.x, 1), .inl (.z, 0)]) = 4 := by
  rw [(fixedCircuit_counts _).2.1]
  rfl

-- Actual fixed-gate semantics, including the all-zero input and the basis
-- relabeling used by the original Hamiltonian.
example : executeState (n := 1) [.inl (.x, 0)] = Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => (1 : Fin 2)) := by
  rw [executeState_eq_relabel_bool]
  simp only [boolCircuit, reflectionCompile, List.map_cons, List.map_nil,
    run_gate, run_nil, toReflectionGate, reflectionGateMatrix, oneQubitMatrix]
  rw [applyGate_wireGate_ket]
  simp only [ZeroStr, PauliX, permMatrix, Matrix.of_apply, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, zero_smul, one_smul, zero_add]
  rw [registerEquiv_ket]
  congr 1
  funext i
  fin_cases i
  rfl

example {S : Type*} {n : ℕ} (program : S → List (LocalGate n)) (s : S) :
    (executeDensity (program s)).PosSemidef ∧ Matrix.trace (executeDensity (program s)) = 1 :=
  executeDensity_physical _

-- Literal original-Hamiltonian consumer: actual executed words supply
-- physicality; coupling and local loss retain their explicit scope.
open MeasureTheory
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding
open EndToEndQuantumApproximation GeneralGraphStateRounding MatchingRelaxationRounding
open FiniteSamplingEnergy FixedGateEnergyConsumer

example
    {n : ℕ} {E Ω : Type*} [DecidableEq E] [Fintype E] [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix (Fin n) (Fin n) ℝ) (x : E → ℝ)
    (h : MatchingRelaxationFeasible src dst C x)
    (b a : ℕ)
    (program : (Fin b → Bool) → (Fin a → Bool) → List (LocalGate n))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ (Fin n)) (seed : Ω → Fin b → Bool)
    (hZ : MeasurePreserving Z μ (threeRowLaw (Fin n)))
    (hseed : MeasurePreserving seed μ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure)
    (good : Set Ω) (hgood : MeasurableSet good)
    (β : ℝ) (hβ : 0 ≤ β) (hprob : μ.real goodᶜ ≤ (37 / 500 : ℝ) * β)
    (ε_out : ℝ) (hε_out : 0 ≤ ε_out)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        ((176 / 15625 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst *
        fairBitAverageDensity a (fun t => executeDensity (program (seed ω) t)))).re) :
    (∀ s t, (executeDensity (program s t)).PosSemidef ∧
      Matrix.trace (executeDensity (program s t)) = 1 ∧
      QueryCount (fixedCircuit (program s t)) = 0 ∧
      GateCount (fixedCircuit (program s t)) = (program s t).length) ∧
    idealRatio * matchingRelaxationObjective w src dst C -
        ((5329 / 62500 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (2 ^ (b + a) : ℝ)⁻¹ *
        ∑ st : (Fin b → Bool) × (Fin a → Bool),
          (Matrix.trace (globalGraphHamiltonian w src dst *
            executeDensity (program st.1 st.2))).re :=
  fixed_words_r05_expected_energy w hw src dst hne hsimple C x h b a program
    μ Z seed hZ hseed good hgood β hβ hprob ε_out hε_out hlocal

open FiniteAlgorithmContract

-- Shape regression only: this does not prove CompleteFiniteAlgorithmClaim.
-- The concrete paid decoder and producer are conclusions, with both machines
-- fixed before their respective universal inputs. No reference state is input.
example : CompleteFiniteAlgorithmClaim ↔
    ((∃ (q c d : ℕ) (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))),
      0 < c ∧ ∀ (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits),
        let budget := c * (n + input.length + 1) ^ d
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (decoderInput n input) (decoderOutput n input) budget budget) ∧
    ∃ (q cB dB cT dT : ℕ)
      (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))),
      0 < cB ∧ 0 < cT ∧
      ∀ G : GraphInput,
        let L := (graphBits G).length
        let B := cB * (L + 1) ^ dB
        let T := cT * (L + 1) ^ dT
        ∃ output : (Fin B → Bool) → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits,
          (∀ seed : Fin B → Bool,
            Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (graphBits G ++ List.ofFn seed) (output seed) T T ∧
            (output seed).length ≤ T ∧
            (decodeWord G.n (output seed)).isSome = true ∧
            (decodedWord G.n (output seed)).length ≤ T) ∧
          ∀ ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ,
            ρ.PosSemidef → Matrix.trace ρ = 1 →
            (61431 / 100000 : ℝ) *
              (Matrix.trace (graphHamiltonian G * ρ)).re ≤
              (2 ^ B : ℝ)⁻¹ * ∑ seed : Fin B → Bool,
                (Matrix.trace (graphHamiltonian G *
                  executeDensity (decodedWord G.n (output seed)))).re) := Iff.rfl

-- Genuine proved semantic consumer: comparison with all reference densities
-- equals comparison with the original PSD Hamiltonian's Euclidean spectral OPT.
example (G : GraphInput) (B : ℕ) (output : (Fin B → Bool) → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (∀ ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      (61431 / 100000 : ℝ) * (Matrix.trace (graphHamiltonian G * ρ)).re ≤
        (2 ^ B : ℝ)⁻¹ * ∑ seed : Fin B → Bool,
          (Matrix.trace (graphHamiltonian G *
            executeDensity (decodedWord G.n (output seed)))).re) ↔
    (61431 / 100000 : ℝ) *
      ‖Matrix.toEuclideanCLM (n := Fin G.n → Fin 2) (𝕜 := ℂ)
        (graphHamiltonian G)‖ ≤
      (2 ^ B : ℝ)⁻¹ * ∑ seed : Fin B → Bool,
        (Matrix.trace (graphHamiltonian G *
          executeDensity (decodedWord G.n (output seed)))).re :=
  finite_output_energy_bound_iff_graphOptimum G B output

-- Every executed parsed word has actual physical semantics. This generic
-- lemma does not discharge successful parsing, the producer, or its ratio.
example (G : GraphInput) (output : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (executeDensity (decodedWord G.n output)).PosSemidef ∧
      Matrix.trace (executeDensity (decodedWord G.n output)) = 1 :=
  executeDensity_physical (decodedWord G.n output)

-- Reject malformed opcodes and wire records; acceptance never falls back to
-- the empty word on a malformed producer tape.
example : decodeRawGate 2 (8, 0, 0) = none := by decide
example : decodeRawGate 2 (7, 1, 1) = none := by decide
example : decodeRawGate 2 (7, 0, 2) = none := by decide
example : decodeRawGate 2 (4, 0, 1) = none := by decide
example : decodeRawGate 0 (5, 0, 0) = none := by decide
example {n : ℕ} (word : List (LocalGate n)) :
    decodeWord n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word) = some word := decodeWord_wordBits word
example {n : ℕ} (word : List (LocalGate n)) :
    decodeWord n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word ++ [false]) = none :=
  decodeWord_rejects_trailing word [false] (by simp)

private def noVertexGraph : GraphInput where
  n := 0
  adj := fun i => Fin.elim0 i
  symmetric := fun i => Fin.elim0 i
  loopless := fun i => Fin.elim0 i

example : graphBits noVertexGraph = [false] := rfl
example : decodeWord 0 (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ([] : List (LocalGate 0))) = some [] :=
  decodeWord_wordBits []

-- Even at zero qubits the physical state space is one-dimensional, while
-- the original graph Hamiltonian, its OPT and every output energy are zero.
private theorem noVertex_hamiltonian : graphHamiltonian noVertexGraph = 0 := by
  classical
  have : IsEmpty noVertexGraph.Edge :=
    ⟨fun e => Fin.elim0 e.val.1⟩
  simp [graphHamiltonian, globalGraphHamiltonian]

example : graphOptimum noVertexGraph = 0 := by
  simp [graphOptimum, noVertex_hamiltonian]
example (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : outputEnergy noVertexGraph bits = 0 := by
  simp [outputEnergy, noVertex_hamiltonian]
