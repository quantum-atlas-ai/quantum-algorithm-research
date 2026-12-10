import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePhysicalProviderStep
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecayCertificate

/-! The retained physical labels inherit their generator norm bound from the
original onsite and decaying pair matrices, including zero coefficients. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem rationalDecay_le_one (base a b : ℕ) (hbase : 1 ≤ base) :
    rationalDecay base a b ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hbase
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg a))
      (Nat.cast_nonneg b)

theorem physicalLabelGenerator_lattice_norm
    (d L R a b : ℕ) (hR : R ≤ L-1) (c : ℝ) (hc : 0 ≤ c)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ c)
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R) :
    ‖physicalLabelGenerator A B lab‖ ≤ c := by
  cases lab with
  | inl v =>
    exact ((onsiteHamiltonianSource_spec v (A v) (hA v)).2.2.2).le.trans (hAnorm v)
  | inr e =>
    have he := (latticeSourceSeq_pair R e.1 e.2).mp hlab
    have hfull : e ∈ pairSeq d L (L-1) :=
      (mem_pairSeq (L-1) e.1 e.2).mpr ⟨he.1,he.2.trans hR⟩
    have hne : e.1 ≠ e.2 := by
      intro h
      have heq : e = (e.1,e.1) := Prod.ext rfl h.symm
      rw [heq] at hfull
      exact pairSeq_no_self d L (L-1) e.1 hfull
    change ‖(pairHamiltonianSource e.1 e.2 (B e)).2‖ ≤ c
    rw [(pairHamiltonianSource_spec e.1 e.2 hne (B e) (hB e hfull)).2.2.2]
    exact (hBnorm e hfull).trans ((mul_le_mul_of_nonneg_left
      (rationalDecay_le_one _ a b (by omega)) hc).trans_eq (mul_one c))

#print axioms rationalDecay_le_one
#print axioms physicalLabelGenerator_lattice_norm
end TrotterLongRangeResearch
