import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEmbeddingNorm
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSuzukiStages

/-! Actual anti-Hermitian source generators from arbitrary local Hermitian
Hamiltonian matrices, with physical support and exact norm conversion. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

def onsiteHamiltonianSource (v : V) (A : Matrix (Fin 2) (Fin 2) ℂ) : LocalSource V :=
  ({v}, (-Complex.I) • embedOneQubit v A)

def pairHamiltonianSource (u v : V)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : LocalSource V :=
  ({u, v}, (-Complex.I) • embedTwoQubit u v A)

private theorem pair_embedding_conjTranspose (u v : V)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (embedTwoQubit u v A)ᴴ = embedTwoQubit u v Aᴴ := by
  ext x y
  change star (if ∀ w : V, w ≠ u → w ≠ v → y w=x w then
      A (y u,y v) (x u,x v) else 0) =
    (if ∀ w : V, w ≠ u → w ≠ v → x w=y w then
      star (A (y u,y v) (x u,x v)) else 0)
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · have hrest' : ∀ w : V, w ≠ u → w ≠ v → y w = x w :=
      fun w hwu hwv => (hrest w hwu hwv).symm
    rw [if_pos hrest, if_pos hrest']
  · have hrest' : ¬ ∀ w : V, w ≠ u → w ≠ v → y w = x w :=
      fun h => hrest (fun w hwu hwv => (h w hwu hwv).symm)
    rw [if_neg hrest, if_neg hrest', star_zero]

omit [Fintype V] [DecidableEq V] in
private theorem negI_smul_skew (H : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hH : Hᴴ = H) : ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
  rw [Matrix.conjTranspose_smul, hH]
  simp

theorem onsiteHamiltonianSource_spec (v : V) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) :
    let z := onsiteHamiltonianSource v A
    TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 ∧ ‖z.2‖ = ‖A‖ := by
  dsimp only [onsiteHamiltonianSource]
  refine ⟨tensorSupported_smul (tensorSupported_embedOneQubit v (by simp) A) _,
    by simp, negI_smul_skew _ (embedOneQubit_isHermitian v hA).eq, ?_⟩
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hz : embedOneQubit v (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext x y
    simp [embedOneQubit]
  simpa only [hz, sub_zero] using LocalMacroCompiler.embedOneQubit_norm_error v A 0

theorem pairHamiltonianSource_spec (u v : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : A.IsHermitian) :
    let z := pairHamiltonianSource u v A
    TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 ∧ ‖z.2‖ = ‖A‖ := by
  dsimp only [pairHamiltonianSource]
  refine ⟨tensorSupported_smul (tensorSupported_embedTwoQubit u v huv A) _,
    by simp [huv], negI_smul_skew _ ?_, ?_⟩
  · rw [pair_embedding_conjTranspose, hA.eq]
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul, embedTwoQubit_norm u v huv]

#print axioms onsiteHamiltonianSource
#print axioms pairHamiltonianSource
#print axioms onsiteHamiltonianSource_spec
#print axioms pairHamiltonianSource_spec
end TrotterLongRangeResearch
