import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeExecution
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeSources
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecaySelector

/-! The explicit displacement-major finite lattice generator consumes a
finite rational envelope and the actual Suzuki execution theorem. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The geometric profile is computed from finite integers and rationals;
callers supply only the physical local norm/Hermitian data, not shell budgets. -/
theorem certified_lattice_suzuki_execution
    (d L R a b w : ℕ) (hb : 0 < b) (c : ℝ) (hc : 0 ≤ c)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L R, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ c)
    (hBnorm : ∀ e ∈ pairSeq d L R,
      ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    let base := actualLatticeSources d L R A B
    let S := latticeRetainedProfile d R (fun m => (certifiedDecayUpper (m+1) a b w : ℝ))
    let p := 2*(k+1)
    let word := recursiveSuzukiWord (base.map Prod.snd) k t r
    word.prod ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      word.length = r*(2*(L^d+(pairSeq d L R).length)*5^k) ∧
      ‖word.prod-NormedSpace.exp (t • (base.map Prod.snd).sum)‖ ≤
        2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*c*(1+S/2)*
          (c*(1+S))^p*|t|^(p+1)/(r : ℝ)^p := by
  have h := lattice_physical_suzuki_execution (cubeSeq d L) (pairSeqLedger d L R)
    A B R a b c (fun m => (certifiedDecayUpper (m+1) a b w : ℝ))
    (cubeSeq_nodup d L) hc
    (fun m => by
      change 0 ≤ (certifiedDecayUpper (m+1) a b w : ℝ)
      exact_mod_cast certifiedDecayUpper_nonneg (m+1) a b w)
    (fun m _ => certifiedDecayUpper_sound (m+1) a b w (Nat.succ_pos m) hb)
    hA hB (fun v _ => hAnorm v) hBnorm
    (by
      intro e he
      exact ((mem_pairSeq R e.1 e.2).mp he).2) k r t hr
  have he : (pairSeqLedger d L R).edges = pairSeq d L R := rfl
  simpa only [cubeSeq_length,he] using! h

#print axioms certified_lattice_suzuki_execution
end TrotterLongRangeResearch
