import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeHamiltonianSources
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialStability

/-! Exact exponentiation and unitary lifting for the actual one/two-wire
embeddings. Provider error is measured before lifting, in full operator norm. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

private def oneEmbeddingHom (v : V) :
    Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (V → Fin 2) (V → Fin 2) ℂ where
  toFun := embedOneQubit v
  map_zero' := by ext x y; simp [embedOneQubit]
  map_one' := embedOneQubit_one v
  map_add' A B := by
    ext x y
    simp only [embedOneQubit,Matrix.add_apply]
    split_ifs <;> simp
  map_mul' A B := (embedOneQubit_mul_same v A B).symm

private def twoEmbeddingHom (u v : V) (huv : u ≠ v) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →+* Matrix (V → Fin 2) (V → Fin 2) ℂ where
  toFun := embedTwoQubit u v
  map_zero' := by ext x y; simp [embedTwoQubit]
  map_one' := TriangleSpectralBound.embedTwoQubit_one u v
  map_add' A B := by
    ext x y
    simp only [embedTwoQubit,Matrix.add_apply]
    split_ifs <;> simp
  map_mul' A B := by
    rw [embedTwoQubit_eq_tensor u v huv,embedTwoQubit_eq_tensor u v huv,
      embedTwoQubit_eq_tensor u v huv,← relabelGate_mul,tensorGate_mul,mul_one]

private theorem oneEmbeddingHom_continuous (v : V) : Continuous (oneEmbeddingHom v) := by
  apply Isometry.continuous
  apply isometry_iff_dist_eq.mpr
  intro A B
  simpa only [dist_eq_norm,oneEmbeddingHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
    using embedOneQubit_norm_error v A B

private theorem twoEmbeddingHom_continuous (u v : V) (huv : u ≠ v) :
    Continuous (twoEmbeddingHom u v huv) := by
  apply Isometry.continuous
  apply isometry_iff_dist_eq.mpr
  intro A B
  simpa only [dist_eq_norm,twoEmbeddingHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
    using embedTwoQubit_norm_error u v huv A B

theorem embedTwoQubit_mul_same (u v : V) (huv : u ≠ v)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v A * embedTwoQubit u v B = embedTwoQubit u v (A*B) :=
  ((twoEmbeddingHom u v huv).map_mul A B).symm

private theorem one_real_smul (v : V) (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit v (t • X) = t • embedOneQubit v X := by
  ext x y
  simp only [embedOneQubit,Matrix.smul_apply]
  split_ifs <;> simp

private theorem two_real_smul (u v : V) (t : ℝ)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v (t • X) = t • embedTwoQubit u v X := by
  ext x y
  simp only [embedTwoQubit,Matrix.smul_apply]
  split_ifs <;> simp

theorem embedOneQubit_exp_time (v : V) (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    embedOneQubit v (NormedSpace.exp (t • X)) = NormedSpace.exp (t • embedOneQubit v X) := by
  letI : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (Matrix (V → Fin 2) (V → Fin 2) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (oneEmbeddingHom v) (oneEmbeddingHom_continuous v) (t • X)
  change embedOneQubit v (NormedSpace.exp (t • X)) = NormedSpace.exp (embedOneQubit v (t • X)) at h
  simpa only [one_real_smul] using h

theorem embedTwoQubit_exp_time (u v : V) (huv : u ≠ v)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℝ) :
    embedTwoQubit u v (NormedSpace.exp (t • X)) = NormedSpace.exp (t • embedTwoQubit u v X) := by
  letI : NormedAlgebra ℚ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (Matrix (V → Fin 2) (V → Fin 2) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (twoEmbeddingHom u v huv) (twoEmbeddingHom_continuous u v huv) (t • X)
  change embedTwoQubit u v (NormedSpace.exp (t • X)) = NormedSpace.exp (embedTwoQubit u v (t • X)) at h
  simpa only [two_real_smul] using h

theorem embedTwoQubit_unitary (u v : V) (huv : u ≠ v)
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v U ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [embedTwoQubit_eq_tensor u v huv,relabelGate_mem_unitaryGroup]
  exact tensorGate_unitary hU (Submonoid.one_mem _)

#print axioms embedOneQubit_exp_time
#print axioms embedTwoQubit_mul_same
#print axioms embedTwoQubit_exp_time
#print axioms embedTwoQubit_unitary
end TrotterLongRangeResearch
