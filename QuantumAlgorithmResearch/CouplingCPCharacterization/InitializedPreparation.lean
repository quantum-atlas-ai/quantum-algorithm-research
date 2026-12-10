import QuantumAlgorithmResearch.CouplingCPCharacterization.VacuumInitialization
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # The paid vacuum prefix feeds the same actual repeated preparation

The physical input is the standard all-zero register, not a supplied legal
logical density. Every initialization gate and every repeated-program path is
charged. Compact-controller classical bit time and storage remain separate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open ContextualSource
open scoped BigOperators Classical ComplexOrder

/-- A proof coordinate for the explicitly prepared known input. -/
def graphVacuumInput {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) : AugmentedConfig G :=
  (graphVacuum G, ⟨0, hn⟩)

/-- The actual paid finite-code prefix, followed by the existing repeat tree. -/
noncomputable def compilerInitializedProgram (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k m : ℕ) : ObservedCircuit (Reg (compilerQubits n q degree)) :=
  labelPrepend (compilerVacuumWord n) (compilerRepeatedProgram n q degree hn rows k m)

theorem compilerInitializedProgram_wellFormed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    observedWellFormed (compilerInitializedProgram n q degree hn rows k m) :=
  labelPrepend_wellFormed _ _ (compilerVacuumWord_legal n q degree)
    (compilerRepeatedProgram_wellFormed G q degree hn rows hrows hmem hdegree k m)

/-- Whole CPTP output of exactly that initialized physical program. -/
noncomputable def compilerInitializedChannel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  (observedInstrument 1 (by simp)
    (relabelObserved (bitVecEquiv _) (compilerInitializedProgram n q degree hn rows k m))
    (relabelObserved_wellFormed _ _
      (compilerInitializedProgram_wellFormed G q degree hn rows hrows hmem hdegree k m))).forget

private theorem single_density {I : Type*} [Fintype I] [DecidableEq I] (x : I) :
    (Matrix.single x x (1 : ℂ)).PosSemidef ∧ Matrix.trace (Matrix.single x x (1 : ℂ)) = 1 := by
  have he : Matrix.single x x (1 : ℂ) = Matrix.vecMulVec (Qatlib.Foundations.PureStateMath.Ket x) (fun i => star (Qatlib.Foundations.PureStateMath.Ket x i)) := by
    ext a b
    by_cases ha : a = x
    · subst a
      by_cases hb : b = x
      · subst b
        simp [Matrix.single, Matrix.vecMulVec_apply, Qatlib.Foundations.PureStateMath.Ket]
      · simp [Matrix.single, Matrix.vecMulVec_apply, Qatlib.Foundations.PureStateMath.Ket, hb, Ne.symm hb]
    · by_cases hb : b = x
      · subst b
        simp [Matrix.single, Matrix.vecMulVec_apply, Qatlib.Foundations.PureStateMath.Ket, ha, Ne.symm ha]
      · simp [Matrix.single, Matrix.vecMulVec_apply, Qatlib.Foundations.PureStateMath.Ket, ha, hb, Ne.symm ha, Ne.symm hb]
  constructor
  · rw [he]
    exact Matrix.posSemidef_vecMulVec_self_star (Qatlib.Foundations.PureStateMath.Ket x)
  · exact Matrix.trace_single_eq_same _ _

theorem graphVacuumInput_encoded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) :
    augmentedGraphEncodedOperator G q degree
      (Matrix.single (graphVacuumInput G hn) (graphVacuumInput G hn) 1) =
      labelPair (Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (graphVacuum G).val (fun _ => false)))
        (Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (graphVacuum G).val (fun _ => false))) := by
  have hz : graphSiteLabel q (⟨0, hn⟩ : Fin n) = (fun _ => false) := by
    funext i
    simp [graphSiteLabel]
  rw [labelPair_ket]
  simp [augmentedGraphEncodedOperator, Matrix.single_apply, ite_and, ite_smul,
    graphVacuumInput, hz]

/-- Literal all-zero physical input is transported through the paid prefix.
No input preparation, loader, D_pi or distribution-ratio certificate is assumed. -/
theorem compilerInitializedChannel_zero_input {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    (compilerInitializedChannel G q degree hn rows hrows hmem hdegree k m).map
      (labelPair (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) =
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree
        (Matrix.single (graphVacuumInput G hn) (graphVacuumInput G hn) 1)) := by
  change labelQuantumMap (labelPrepend (compilerVacuumWord n)
    (compilerRepeatedProgram n q degree hn rows k m)) _ = _
  rw [labelQuantumMap_prepend, labelPair_conjugate, ← finite_phase_word_run,
    compilerVacuumWord_run G q degree, ← graphVacuumInput_encoded G q degree hn]
  rfl

/-- Every quantum path includes n initialization gates, with no extra
measurement/query. This includes all zero-weight repeated histories. -/
theorem compiler_initialized_paths (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (hdegree : ∀ site, (rows site).length ≤ degree)
    (hmax : degree ≤ 6) (k m : ℕ) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerInitializedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ n + m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) := by
  intro ψ t ht
  rw [compilerInitializedProgram, labelPrepend_traces] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hq, hg, hm⟩ := compiler_repeated_paths n q degree hn rows hdegree hmax k m _ u hu
  exact ⟨hq, by simpa only [compilerVacuumWord_length, Nat.add_comm] using Nat.add_le_add_right hg n, hm⟩

/-- The SAME paid-initialization program, from standard zero, produces a
physical density within requested half-trace distance of the original qsample,
with its complete quantum-path bill. Classical controller fees are not included. -/
theorem compiler_initialized_preparation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ) :
    let q := labelBits n
    let m := compilerMixingSteps n K
    let k := labelRetryCount m K
    let T := compilerInitializedChannel G q degree hn rows hrows hmem hdegree k m
    let Z := labelPair (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))
    IsDensityOperator (T.map Z) ∧
    Matrix.traceNorm (T.map Z - augmentedGraphEncodedOperator G q degree
      (General.sourceTarget (augmentedGraphStationaryLaw G hn))) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
    ∀ ψ t, t ∈ observedTraces 1 (compilerInitializedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ n + m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) := by
  dsimp only
  rw [compilerInitializedChannel_zero_input G (labelBits n) degree hn rows hrows hmem hdegree]
  have hd := single_density (graphVacuumInput G hn)
  have hp := compiler_physical_preparation G degree hn rows hrows hmem hdegree hmax K
    (Matrix.single (graphVacuumInput G hn) (graphVacuumInput G hn) 1) hd.1 hd.2
  exact ⟨hp.1, hp.2.1, compiler_initialized_paths n (labelBits n) degree hn rows hdegree hmax _ _⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
