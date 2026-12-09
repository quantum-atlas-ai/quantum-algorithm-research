import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCertifiedLatticeSimulation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCutoffSelector
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeSegmentSelector
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeCounts

/-! Rational accuracy-driven cutoff and segment selection consume the actual
full-target theorem and the closed charge of the same retained source word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def latticeRetainedProfileRat (d R a b w : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 R,
    (latticeShellCapacity d m : ℚ)*certifiedDecayUpper (m+1) a b w

theorem latticeRetainedProfileRat_cast (d R a b w : ℕ) :
    (latticeRetainedProfileRat d R a b w : ℝ) =
      latticeRetainedProfile d R (fun m => (certifiedDecayUpper (m+1) a b w : ℝ)) := by
  simp only [latticeRetainedProfileRat,latticeRetainedProfile,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]

def latticeFormulaNumeratorRat (d L R a b w k : ℕ) (c t : ℚ) : ℚ :=
  let p := 2*(k+1)
  let S := latticeRetainedProfileRat d R a b w
  2^p*(p.factorial : ℚ)*(7/3 : ℚ)^(k*(p+1))*(L^d : ℕ)*c*(1+S/2)*
    (c*(1+S))^p*|t|^(p+1)

theorem latticeFormulaNumeratorRat_cast (d L R a b w k : ℕ) (c t : ℚ) :
    (latticeFormulaNumeratorRat d L R a b w k c t : ℝ) =
      let p := 2*(k+1)
      let S := latticeRetainedProfile d R (fun m => (certifiedDecayUpper (m+1) a b w : ℝ))
      2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*(c : ℝ)*(1+S/2)*
        ((c : ℝ)*(1+S))^p*|(t : ℝ)|^(p+1) := by
  dsimp only [latticeFormulaNumeratorRat]
  push_cast
  rw [latticeRetainedProfileRat_cast]

def selectedLatticeSegments (d L R a b w k : ℕ) (c t delta : ℚ) : ℕ :=
  leastPositivePowerThreshold (3*latticeFormulaNumeratorRat d L R a b w k c t/delta) (2*(k+1))

/-- Finite rational inputs determine R and r; no formula-error or shell-budget
premise is supplied by the caller. Every original position is still charged. -/
theorem selected_lattice_simulation
    (d L a b w k : ℕ) (hb : 0 < b) (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b) :
    let R := selectedLatticeCutoff d L a b w c t delta
    let r := selectedLatticeSegments d L R a b w k c t delta
    let base := actualLatticeSources d L R A B
    let full := actualLatticeSources d L (L-1) A B
    let word := recursiveSuzukiWord (base.map Prod.snd) k (t : ℝ) r
    0 < r ∧ R ≤ L-1 ∧ word.prod ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      word.length = r*((L^d+(L*(2*R+1)-R*(R+1))^d)*5^k) ∧
      ‖word.prod-NormedSpace.exp ((t : ℝ) • (full.map Prod.snd).sum)‖ ≤ 2*(delta : ℝ)/3 := by
  let R := selectedLatticeCutoff d L a b w c t delta
  let r := selectedLatticeSegments d L R a b w k c t delta
  let p := 2*(k+1)
  have hr : 0 < r := leastPositivePowerThreshold_pos _ _
  have hR : R ≤ L-1 := selectedLatticeCutoff_bound d L a b w c t delta
  have hf := certified_lattice_full_target d L R a b w hR hb (c : ℝ)
    (by exact_mod_cast hc) A B hA hB hAnorm hBnorm k r (t : ℝ) hr
  have htRat := selectedLatticeCutoff_safe d L a b w c t delta hd
  have ht : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => (certifiedDecayUpper (m+1) a b w : ℝ))/2) ≤
        (delta : ℝ)/3 := by
    rw [← latticeTailProfileRat_cast]
    exact_mod_cast htRat
  have hq := selected_formula_budget (latticeFormulaNumeratorRat d L R a b w k c t) delta hd p
    (by dsimp [p]; omega)
  have hformula : (latticeFormulaNumeratorRat d L R a b w k c t : ℝ)/(r : ℝ)^p ≤
      (delta : ℝ)/3 := by exact_mod_cast hq
  rw [latticeFormulaNumeratorRat_cast] at hformula
  dsimp only
  refine ⟨hr,hR,hf.1,actual_lattice_word_length_closed d L R hR A B k r (t : ℝ),?_⟩
  linarith only [hf.2.2,ht,hformula]

#print axioms latticeRetainedProfileRat
#print axioms latticeRetainedProfileRat_cast
#print axioms latticeFormulaNumeratorRat
#print axioms latticeFormulaNumeratorRat_cast
#print axioms selectedLatticeSegments
#print axioms selected_lattice_simulation
end TrotterLongRangeResearch
