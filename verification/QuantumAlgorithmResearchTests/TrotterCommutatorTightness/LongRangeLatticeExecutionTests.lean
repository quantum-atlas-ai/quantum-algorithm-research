import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCertifiedLatticeSimulation
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.LongRangeLatticeSourceTests
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal physical full-target consumers of the finite rational selector,
actual displacement-major source word and nonzero spatial truncation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeLatticeExecutionTests
open Matrix TrotterLongRangeResearch TrotterLongRangeSourceTests
open scoped Classical BigOperators Matrix.Norms.L2Operator

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)

theorem computed_half_integer_weights :
    certifiedDecayUpper 2 3 2 4 = (3/8 : ℚ) ∧
      certifiedDecayUpper 3 3 2 4 = (1/4 : ℚ) := by
  have htwo : decayFloorNumerator 2 3 2 4 = 5 := by
    unfold decayFloorNumerator
    apply Nat.nthRoot_eq_of_le_of_lt <;> norm_num
  have hthree : decayFloorNumerator 3 3 2 4 = 3 := by
    unfold decayFloorNumerator
    apply Nat.nthRoot_eq_of_le_of_lt <;> norm_num
  norm_num [certifiedDecayUpper,decayUpperNumerator,htwo,hthree]

theorem computed_profiles :
    latticeRetainedProfile 1 1 (fun m => (certifiedDecayUpper (m+1) 3 2 4 : ℝ)) = 3/4 ∧
      latticeTailProfile 1 3 1 (fun m => (certifiedDecayUpper (m+1) 3 2 4 : ℝ)) = 1/2 := by
  norm_num [latticeRetainedProfile,latticeTailProfile,latticeShellCapacity,
    computed_half_integer_weights.1,computed_half_integer_weights.2]

/-- Three actual qubits, nonintegral decay, true local Hermitian matrices and
a nontrivial R=1 cutoff. The omitted distance-two pair remains in the target. -/
theorem literal_truncated_execution
    (A : LatticeSite 1 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite 1 3 × LatticeSite 1 3) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq 1 3 2, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ 1)
    (hBnorm : ∀ e ∈ pairSeq 1 3 2,
      ‖B e‖ ≤ rationalDecay (latticeDist e.1 e.2+1) 3 2)
    (r : ℕ) (t : ℝ) (hr : 0 < r) :
    let word := recursiveSuzukiWord ((actualLatticeSources 1 3 1 A B).map Prod.snd) 0 t r
    word.prod ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧ word.length = 10*r ∧
      ‖word.prod-NormedSpace.exp (t • ((actualLatticeSources 1 3 2 A B).map Prod.snd).sum)‖ ≤
        (3/4 : ℝ)*|t|+(1617/16 : ℝ)*|t|^3/(r : ℝ)^2 := by
  have h := certified_lattice_full_target 1 3 1 3 2 4 (by decide) (by decide) 1
    (by norm_num) A B hA hB hAnorm (by simpa only [one_mul] using! hBnorm) 0 r t hr
  norm_num [computed_profiles.1,computed_profiles.2,literal_nearest_pair_count] at h
  try dsimp only
  refine ⟨h.1,by simpa only [Nat.mul_comm] using! h.2.1,?_⟩
  convert h.2.2 using 1
  ring

/-- Zero time still pays all original positions while the exact full error is zero. -/
theorem literal_paid_zero_time
    (A : LatticeSite 1 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite 1 3 × LatticeSite 1 3) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq 1 3 2, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ 1)
    (hBnorm : ∀ e ∈ pairSeq 1 3 2,
      ‖B e‖ ≤ rationalDecay (latticeDist e.1 e.2+1) 3 2)
    (r : ℕ) (hr : 0 < r) :
    let word := recursiveSuzukiWord ((actualLatticeSources 1 3 1 A B).map Prod.snd) 0 0 r
    word.length = 10*r ∧ word.prod = 1 := by
  have h := literal_truncated_execution A B hA hB hAnorm hBnorm r 0 hr
  refine ⟨h.2.1,?_⟩
  have he := h.2.2
  simp only [zero_smul,NormedSpace.exp_zero,abs_zero,zero_pow (by decide : 3 ≠ 0),
    mul_zero,zero_div,add_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

#print axioms computed_half_integer_weights
#print axioms computed_profiles
#print axioms literal_truncated_execution
#print axioms literal_paid_zero_time
end TrotterLongRangeLatticeExecutionTests
