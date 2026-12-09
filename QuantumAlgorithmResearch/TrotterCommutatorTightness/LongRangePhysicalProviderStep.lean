import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeCanonicalProvider
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLocalExponentials
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeSources

/-! Local finite-input provider contracts lifted to the actual physical source
labels. Only visited labels require accuracy; pair control/order is unchanged.
No finite alphabet implementation for an arbitrary U(4) is assumed constructed. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev PhysicalLabel (V : Type) := V ⊕ (V × V)

variable {V : Type} [Fintype V] [DecidableEq V]

def physicalLabelGenerator
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    PhysicalLabel V → Matrix (V → Fin 2) (V → Fin 2) ℂ
  | .inl v => (onsiteHamiltonianSource v (A v)).2
  | .inr e => (pairHamiltonianSource e.1 e.2 (B e)).2

def physicalProviderWord
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (q : ℚ) : List (Matrix (V → Fin 2) (V → Fin 2) ℂ) :=
  match lab with
  | .inl v => (canonicalLocalWord (one v) q).map (embedOneQubit v)
  | .inr e => (canonicalLocalWord (pair e) q).map (embedTwoQubit e.1 e.2)

/-- The paid provider obligation concerns positive rational time on a local
matrix only. Negative time and exact zero are supplied by the dispatcher. -/
def PhysicalProviderContract
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ) : Prop :=
  match lab with
  | .inl v => (A v).IsHermitian ∧
      (∀ q : ℚ, 0 < q → ∀ U ∈ one v q, U ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ q : ℚ, 0 < q →
        ‖(one v q).prod-NormedSpace.exp ((q : ℝ) • ((-Complex.I) • A v))‖ ≤ eta)
  | .inr e => e.1 ≠ e.2 ∧ (B e).IsHermitian ∧
      (∀ q : ℚ, 0 < q → ∀ U ∈ pair e q, U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) ∧
      (∀ q : ℚ, 0 < q →
        ‖(pair e q).prod-NormedSpace.exp ((q : ℝ) • ((-Complex.I) • B e))‖ ≤ eta)

private theorem one_word_prod (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    (word.map (embedOneQubit v)).prod=embedOneQubit v word.prod := by
  induction word with
  | nil => exact (embedOneQubit_one v).symm
  | cons U word ih =>
    simp only [List.map_cons,List.prod_cons,ih,embedOneQubit_mul_same]

private theorem two_word_prod (u v : V) (huv : u ≠ v)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    (word.map (embedTwoQubit u v)).prod=embedTwoQubit u v word.prod := by
  induction word with
  | nil => exact (TriangleSpectralBound.embedTwoQubit_one u v).symm
  | cons U word ih =>
    simp only [List.map_cons,List.prod_cons,ih,embedTwoQubit_mul_same u v huv]

private theorem local_negI_skew {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
  rw [Matrix.conjTranspose_smul,hH.eq]
  simp

theorem physicalProviderWord_zero
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) : physicalProviderWord one pair lab 0=[] := by
  cases lab <;> simp only [physicalProviderWord,canonicalLocalWord_zero,List.map_nil]

theorem physicalProviderWord_length
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (q : ℚ) :
    (physicalProviderWord one pair lab q).length = if q=0 then 0 else
      match lab with
      | .inl v => (one v |q|).length
      | .inr e => (pair e |q|).length := by
  cases lab <;> simp only [physicalProviderWord,List.length_map,canonicalLocalWord_length]

theorem physicalProviderWord_unitary
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    (physicalProviderWord one pair lab q).prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  cases lab with
  | inl v =>
    rcases h with ⟨_,hunit,_⟩
    change ((canonicalLocalWord (one v) q).map (embedOneQubit v)).prod ∈ _
    rw [one_word_prod]
    exact LocalMacroCompiler.embedOneQubit_unitary v _ (canonicalLocalWord_unitary _ hunit q)
  | inr e =>
    rcases h with ⟨hne,_,hunit,_⟩
    change ((canonicalLocalWord (pair e) q).map (embedTwoQubit e.1 e.2)).prod ∈ _
    rw [two_word_prod e.1 e.2 hne]
    exact embedTwoQubit_unitary e.1 e.2 hne _ (canonicalLocalWord_unitary _ hunit q)

/-- Full operator error is preserved exactly by the physical embedding; no
global error budget or exponential-embedding equality is a caller premise. -/
theorem physicalProviderWord_error
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ) (heta : 0 ≤ eta)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    ‖(physicalProviderWord one pair lab q).prod-
      NormedSpace.exp ((q : ℝ) • physicalLabelGenerator A B lab)‖ ≤ eta := by
  cases lab with
  | inl v =>
    rcases h with ⟨hA,_,herr⟩
    have he := canonicalLocalWord_error (one v) ((-Complex.I) • A v)
      (local_negI_skew _ hA) eta heta herr q
    change ‖((canonicalLocalWord (one v) q).map (embedOneQubit v)).prod-
      NormedSpace.exp ((q : ℝ) • ((-Complex.I) • embedOneQubit v (A v)))‖ ≤ eta
    rw [one_word_prod,← LocalMacroCompiler.embedOneQubit_smul,
      ← embedOneQubit_exp_time,LocalMacroCompiler.embedOneQubit_norm_error]
    exact he
  | inr e =>
    rcases h with ⟨hne,hB,_,herr⟩
    have he := canonicalLocalWord_error (pair e) ((-Complex.I) • B e)
      (local_negI_skew _ hB) eta heta herr q
    change ‖((canonicalLocalWord (pair e) q).map (embedTwoQubit e.1 e.2)).prod-
      NormedSpace.exp ((q : ℝ) • ((-Complex.I) • embedTwoQubit e.1 e.2 (B e)))‖ ≤ eta
    rw [two_word_prod e.1 e.2 hne,← TriangleSpectralBound.embedTwoQubit_smul,
      ← embedTwoQubit_exp_time e.1 e.2 hne,embedTwoQubit_norm_error e.1 e.2 hne]
    exact he

theorem physicalProviderWord_spec
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ) (heta : 0 ≤ eta)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    (physicalProviderWord one pair lab q).prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      ‖(physicalProviderWord one pair lab q).prod-
        NormedSpace.exp ((q : ℝ) • physicalLabelGenerator A B lab)‖ ≤ eta :=
  ⟨physicalProviderWord_unitary A B one pair lab eta h q,
    physicalProviderWord_error A B one pair lab eta heta h q⟩

/-- Source labels project to the actual onsite-then-offset-major pair list,
without permutation, value quotienting, or deletion of zero matrices. -/
theorem physicalLabelGenerator_latticeSourceSeq (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (latticeSourceSeq d L R).map (physicalLabelGenerator A B)=
      (actualLatticeSources d L R A B).map Prod.snd := by
  simp only [latticeSourceSeq,actualLatticeSources,combinedHamiltonianSources,pairLedgerSources,
    List.map_append,List.map_map,Function.comp_def,physicalLabelGenerator,pairSeqLedger_edges]

#print axioms PhysicalLabel
#print axioms physicalLabelGenerator
#print axioms physicalProviderWord
#print axioms PhysicalProviderContract
#print axioms physicalProviderWord_zero
#print axioms physicalProviderWord_length
#print axioms physicalProviderWord_unitary
#print axioms physicalProviderWord_error
#print axioms physicalProviderWord_spec
#print axioms physicalLabelGenerator_latticeSourceSeq
end TrotterLongRangeResearch
