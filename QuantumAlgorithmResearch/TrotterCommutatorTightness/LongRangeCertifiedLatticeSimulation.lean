import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCertifiedLatticeExecution
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeTruncation

/-! Full finite Hamiltonian simulation by the actual retained source word.
Only additive generator sums use the cutoff permutation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Different cutoff enumerations are compared only under commutative addition,
never under the noncommutative execution product. -/
theorem actualLatticeSources_cutoff_sum (d L R : ℕ) (hR : R ≤ L-1)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((actualLatticeSources d L R A B).map Prod.snd).sum =
      ((combinedHamiltonianSources (cubeSeq d L)
        (latticeCutoffLedger (pairSeqLedger d L (L-1)) R) A B).map Prod.snd).sum := by
  have hp := (pairSeq_cutoff_perm (d := d) (L := L) (L-1) R hR).map
    (fun e => (pairHamiltonianSource e.1 e.2 (B e)).2)
  have hsum := hp.sum_eq
  simp only [actualLatticeSources,combinedHamiltonianSources,pairLedgerSources,
    List.map_append,List.sum_append,List.map_map,Function.comp_def]
  exact congrArg (fun q =>
    ((cubeSeq d L).map (fun v => (onsiteHamiltonianSource v (A v)).2)).sum+q) hsum

/-- A finite rational profile and the actual geometric source lists give the
full-target truncation plus formula error at every real time. -/
theorem certified_lattice_full_target
    (d L R a b w : ℕ) (hR : R ≤ L-1) (hb : 0 < b) (c : ℝ) (hc : 0 ≤ c)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ c)
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    let weight := fun m => (certifiedDecayUpper (m+1) a b w : ℝ)
    let S := latticeRetainedProfile d R weight
    let U := latticeTailProfile d L R weight
    let p := 2*(k+1)
    let base := actualLatticeSources d L R A B
    let full := actualLatticeSources d L (L-1) A B
    let word := recursiveSuzukiWord (base.map Prod.snd) k t r
    word.prod ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      word.length = r*(2*(L^d+(pairSeq d L R).length)*5^k) ∧
      ‖word.prod-NormedSpace.exp (t • (full.map Prod.snd).sum)‖ ≤
        |t| *((L^d : ℕ)*c*U/2)+
        2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*c*(1+S/2)*
          (c*(1+S))^p*|t|^(p+1)/(r : ℝ)^p := by
  have hsub (e) (he : e ∈ pairSeq d L R) : e ∈ pairSeq d L (L-1) := by
    have hm := (mem_pairSeq R e.1 e.2).mp he
    exact (mem_pairSeq (L-1) e.1 e.2).mpr ⟨hm.1,hm.2.trans hR⟩
  have hf := certified_lattice_suzuki_execution d L R a b w hb c hc A B
    hA (fun e he => hB e (hsub e he)) hAnorm (fun e he => hBnorm e (hsub e he)) k r t hr
  have ht := lattice_truncation_exp_bound (cubeSeq d L) (pairSeqLedger d L (L-1)) A B
    R a b c (fun m => (certifiedDecayUpper (m+1) a b w : ℝ)) hc
    (fun m => by
      change 0 ≤ (certifiedDecayUpper (m+1) a b w : ℝ)
      exact_mod_cast certifiedDecayUpper_nonneg (m+1) a b w)
    (fun m _ => certifiedDecayUpper_sound (m+1) a b w (Nat.succ_pos m) hb)
    hA hB hBnorm t
  rw [← actualLatticeSources_cutoff_sum d L R hR A B] at ht
  rw [norm_sub_rev] at ht
  change ‖NormedSpace.exp (t • ((actualLatticeSources d L R A B).map Prod.snd).sum)-
    NormedSpace.exp (t • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ _ at ht
  dsimp only
  refine ⟨hf.1,hf.2.1,?_⟩
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (recursiveSuzukiWord ((actualLatticeSources d L R A B).map Prod.snd) k t r).prod
    (NormedSpace.exp (t • ((actualLatticeSources d L R A B).map Prod.snd).sum))
    (NormedSpace.exp (t • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum))
  exact htriangle.trans (by simpa only [add_comm] using add_le_add hf.2.2 ht)

#print axioms actualLatticeSources_cutoff_sum
#print axioms certified_lattice_full_target
end TrotterLongRangeResearch
