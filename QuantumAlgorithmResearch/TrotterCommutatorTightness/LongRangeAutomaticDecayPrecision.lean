import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedLatticeSimulation
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeRequestPrecision
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Integer-selected decay precision controls both retained mass and the
finite discarded tail. No real-power value is queried by the algorithm. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open scoped Classical BigOperators

def automaticDecayBits (d L : ℕ) (c t delta : ℚ) : ℕ :=
  let C := (2*(L-1)+1)^d-1
  max (ceilLog2AtLeastOne ((C+1 : ℕ) : ℚ))
    (ceilLog2AtLeastOne (max 1 (3*|t| *(L^d : ℕ)*c*(C : ℚ)/delta)))

private theorem shell_capacity_sum (d D : ℕ) :
    (∑ m ∈ Finset.Icc 1 D, latticeShellCapacity d m) = (2*D+1)^d-1 := by
  induction D with
  | zero => simp [latticeShellCapacity]
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    have hp : 1 ≤ (2*D+1)^d := Nat.one_le_pow _ _ (by omega)
    have hq : (2*D+1)^d ≤ (2*(D+1)+1)^d := by gcongr; omega
    have he : 2*(D+1)-1=2*D+1 := by omega
    simp only [latticeShellCapacity,he]
    omega

private theorem window_capacity_le (d D lo hi : ℕ) (hlo : 1 ≤ lo) (hhi : hi ≤ D) :
    (∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)) ≤
      (((2*D+1)^d-1 : ℕ) : ℝ) := by
  have hs : Finset.Icc lo hi ⊆ Finset.Icc 1 D := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨hlo.trans (Finset.mem_Icc.mp hm).1,
      (Finset.mem_Icc.mp hm).2.trans hhi⟩
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 D, (latticeShellCapacity d m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast shell_capacity_sum d D

private theorem window_excess_le (d D lo hi a b w : ℕ)
    (hb : 0 < b) (hlo : 1 ≤ lo) (hhi : hi ≤ D) :
    (∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)*
      ((certifiedDecayUpper (m+1) a b w : ℝ)-rationalDecay (m+1) a b)) ≤
      (((2*D+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^w := by
  calc
    _ ≤ ∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)*(1/(2 : ℝ)^w) := by
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := certifiedDecayUpper_excess (m+1) a b w (by omega) hb
      rw [Real.rpow_neg (by norm_num),Real.rpow_natCast] at h
      simpa only [one_div] using h
    _ = (∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ))*(1/(2 : ℝ)^w) := by
      rw [Finset.sum_mul]
    _ ≤ (((2*D+1)^d-1 : ℕ) : ℝ)*(1/(2 : ℝ)^w) :=
      mul_le_mul_of_nonneg_right (window_capacity_le d D lo hi hlo hhi) (by positivity)
    _ = _ := by ring

private theorem automatic_mass_mesh (d L : ℕ) (c t delta : ℚ) :
    ((((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta) ≤ 1 := by
  let C := (2*(L-1)+1)^d-1
  have hm := ceilLog2AtLeastOne_sound ((C+1 : ℕ) : ℚ)
  have hw : ceilLog2AtLeastOne ((C+1 : ℕ) : ℚ) ≤ automaticDecayBits d L c t delta :=
    le_max_left _ _
  have hpow : (2 : ℚ)^ceilLog2AtLeastOne ((C+1 : ℕ) : ℚ) ≤
      (2 : ℚ)^automaticDecayBits d L c t delta := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hw
  have hC : (C : ℚ) ≤ (2 : ℚ)^automaticDecayBits d L c t delta := by
    exact (show (C : ℚ) ≤ ((C+1 : ℕ) : ℚ) by exact_mod_cast (Nat.le_succ C)).trans (hm.trans hpow)
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [one_mul] using (show (C : ℝ) ≤ (2 : ℝ)^automaticDecayBits d L c t delta
    from by exact_mod_cast hC)

private theorem automatic_tail_mesh (d L : ℕ) (c t delta : ℚ) (hd : 0 < delta) :
    |t| *(L^d : ℕ)*c*(((2*(L-1)+1)^d-1 : ℕ) : ℚ)/
      (2 : ℚ)^automaticDecayBits d L c t delta ≤ delta/3 := by
  let C := (2*(L-1)+1)^d-1
  let x := 3*|t| *(L^d : ℕ)*c*(C : ℚ)/delta
  have ht := (le_max_right (1 : ℚ) x).trans (ceilLog2AtLeastOne_sound (max 1 x))
  have hw : ceilLog2AtLeastOne (max 1 x) ≤ automaticDecayBits d L c t delta :=
    le_max_right _ _
  have hpow : (2 : ℚ)^ceilLog2AtLeastOne (max 1 x) ≤
      (2 : ℚ)^automaticDecayBits d L c t delta := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hw
  have h := (div_le_iff₀ hd).mp (ht.trans hpow)
  apply (div_le_iff₀ (by positivity)).mpr
  dsimp only [x,C] at h
  nlinarith

/-- Every retained radius consumes the same automatically chosen precision. -/
theorem automaticDecayRetained_bounds (d L R a b : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hR : R ≤ L-1) :
    let S := latticeRetainedProfile d R (fun m => rationalDecay (m+1) a b)
    S ≤ (latticeRetainedProfileRat d R a b (automaticDecayBits d L c t delta) : ℝ) ∧
      (latticeRetainedProfileRat d R a b (automaticDecayBits d L c t delta) : ℝ) ≤ S+1 := by
  rw [latticeRetainedProfileRat_cast]
  dsimp only [latticeRetainedProfile]
  constructor
  · apply Finset.sum_le_sum
    intro m _
    exact mul_le_mul_of_nonneg_left
      (certifiedDecayUpper_sound (m+1) a b _ (by omega) hb) (Nat.cast_nonneg _)
  · have h := (window_excess_le d (L-1) 1 R a b (automaticDecayBits d L c t delta)
      hb (le_refl _) hR).trans (automatic_mass_mesh d L c t delta)
    simp only [mul_sub,Finset.sum_sub_distrib] at h
    linarith

/-- Rounding the decay profile spends at most delta/6 of physical tail error. -/
theorem automaticDecayTail_bound (d L R a b : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < delta) (_hR : R ≤ L-1) :
    |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      (latticeTailProfileRat d L R a b (automaticDecayBits d L c t delta) : ℝ)/2) ≤
    |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2)+(delta : ℝ)/6 := by
  have h := window_excess_le d (L-1) (R+1) (L-1) a b
    (automaticDecayBits d L c t delta) hb (by omega) (le_refl _)
  rw [latticeTailProfileRat_cast]
  dsimp only [latticeTailProfile]
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hscale := mul_le_mul_of_nonneg_left h
    (show 0 ≤ |(t : ℝ)| *(L^d : ℕ)*(c : ℝ)/2 by positivity)
  have hmesh : |(t : ℝ)| *(L^d : ℕ)*(c : ℝ)*
      (((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta ≤
        (delta : ℝ)/3 := by
    exact_mod_cast automatic_tail_mesh d L c t delta hd
  have hhalf : (|(t : ℝ)| *(L^d : ℕ)*(c : ℝ)/2)*
      ((((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta) ≤
        (delta : ℝ)/6 := by
    calc
      _ = (|(t : ℝ)| *(L^d : ℕ)*(c : ℝ)*
          (((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta)/2 := by ring
      _ ≤ ((delta : ℝ)/3)/2 := div_le_div_of_nonneg_right hmesh (by norm_num)
      _ = _ := by ring
  have hdiff := hscale.trans hhalf
  rw [mul_sub] at hdiff
  convert (sub_le_iff_le_add.mp hdiff) using 1 <;> ring

/-- An exact-tail radius with the stricter delta/6 budget is accepted by the
implemented delta/3 selector using the automatically computed bits. -/
theorem automaticDecayCutoff_le (d L R a b : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6) :
    selectedLatticeCutoff d L a b (automaticDecayBits d L c t delta) c t delta ≤ R := by
  apply selectedLatticeCutoff_minimal d L a b (automaticDecayBits d L c t delta) R c t delta hR
  have h := automaticDecayTail_bound d L R a b c t delta hb hc hd hR
  have hs : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      (latticeTailProfileRat d L R a b (automaticDecayBits d L c t delta) : ℝ)/2) ≤
        (delta : ℝ)/3 := by linarith
  exact_mod_cast hs

#print axioms automaticDecayBits
#print axioms automaticDecayRetained_bounds
#print axioms automaticDecayTail_bound
#print axioms automaticDecayCutoff_le
end TrotterLongRangeResearch
