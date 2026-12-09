import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeTruncation
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecaySelector
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Bounded rational cutoff selection. Its final candidate has exact zero
finite tail, so no infinite-volume convergence premise is needed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace TrotterLongRangeResearch
open scoped BigOperators

def firstSafeUpTo (safe : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | D+1 => let old := firstSafeUpTo safe D
      if safe old then old else D+1

theorem firstSafeUpTo_spec (safe : ℕ → Bool) (D : ℕ) :
    firstSafeUpTo safe D ≤ D ∧
      ((∃ r ≤ D, safe r = true) → safe (firstSafeUpTo safe D) = true) ∧
      ∀ r ≤ D, safe r = true → firstSafeUpTo safe D ≤ r := by
  induction D with
  | zero =>
    refine ⟨by simp [firstSafeUpTo],?_,?_⟩
    · rintro ⟨r,hr,hs⟩
      have he : r = 0 := by omega
      simpa only [firstSafeUpTo,← he] using hs
    · intro r _ _
      exact Nat.zero_le r
  | succ D ih =>
    rw [firstSafeUpTo]
    split_ifs with hold
    · refine ⟨ih.1.trans (Nat.le_succ D),fun _ => hold,?_⟩
      intro r hr hs
      by_cases hrD : r ≤ D
      · exact ih.2.2 r hrD hs
      · omega
    · refine ⟨le_refl _,?_,?_⟩
      · rintro ⟨r,hr,hs⟩
        by_cases hrD : r ≤ D
        · exact False.elim (hold (ih.2.1 ⟨r,hrD,hs⟩))
        · have he : r = D+1 := by omega
          simpa only [he] using hs
      · intro r hr hs
        by_cases hrD : r ≤ D
        · exact False.elim (hold (ih.2.1 ⟨r,hrD,hs⟩))
        · omega

def latticeTailProfileRat (d L R a b w : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc (R+1) (L-1),
    (latticeShellCapacity d m : ℚ)*certifiedDecayUpper (m+1) a b w

theorem latticeTailProfileRat_cast (d L R a b w : ℕ) :
    (latticeTailProfileRat d L R a b w : ℝ) =
      latticeTailProfile d L R (fun m => (certifiedDecayUpper (m+1) a b w : ℝ)) := by
  simp only [latticeTailProfileRat,latticeTailProfile,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]

def selectedLatticeCutoff (d L a b w : ℕ) (c t delta : ℚ) : ℕ :=
  firstSafeUpTo (fun R => decide
    (|t| *((L^d : ℕ)*c*latticeTailProfileRat d L R a b w/2) ≤ delta/3)) (L-1)

theorem selectedLatticeCutoff_bound (d L a b w : ℕ) (c t delta : ℚ) :
    selectedLatticeCutoff d L a b w c t delta ≤ L-1 :=
  (firstSafeUpTo_spec _ _).1

theorem selectedLatticeCutoff_safe (d L a b w : ℕ) (c t delta : ℚ) (hd : 0 < delta) :
    |t| *((L^d : ℕ)*c*latticeTailProfileRat d L
      (selectedLatticeCutoff d L a b w c t delta) a b w/2) ≤ delta/3 := by
  have hlast : latticeTailProfileRat d L (L-1) a b w = 0 := by
    simp only [latticeTailProfileRat, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self (L-1)),
      Finset.sum_empty]
  have hs : (fun R => decide
      (|t| *((L^d : ℕ)*c*latticeTailProfileRat d L R a b w/2) ≤ delta/3)) (L-1) = true := by
    simp only [hlast,mul_zero,zero_div]
    exact decide_eq_true (by positivity)
  have hx := (firstSafeUpTo_spec (fun R => decide
    (|t| *((L^d : ℕ)*c*latticeTailProfileRat d L R a b w/2) ≤ delta/3)) (L-1)).2.1
      ⟨L-1,le_refl _,hs⟩
  simpa only [selectedLatticeCutoff] using of_decide_eq_true hx

theorem selectedLatticeCutoff_minimal (d L a b w R : ℕ) (c t delta : ℚ)
    (hR : R ≤ L-1)
    (hsafe : |t| *((L^d : ℕ)*c*latticeTailProfileRat d L R a b w/2) ≤ delta/3) :
    selectedLatticeCutoff d L a b w c t delta ≤ R :=
  (firstSafeUpTo_spec _ (L-1)).2.2 R hR (decide_eq_true hsafe)

#print axioms firstSafeUpTo
#print axioms firstSafeUpTo_spec
#print axioms latticeTailProfileRat
#print axioms latticeTailProfileRat_cast
#print axioms selectedLatticeCutoff
#print axioms selectedLatticeCutoff_bound
#print axioms selectedLatticeCutoff_safe
#print axioms selectedLatticeCutoff_minimal
end TrotterLongRangeResearch
