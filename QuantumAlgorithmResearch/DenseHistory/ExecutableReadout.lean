import QuantumAlgorithmResearch.DenseHistory.DigitalIsingTable
import QuantumAlgorithmResearch.DenseHistory.LocalIsingModel
import Qatlib.Concepts.ShadowModels.SampleBudget.RationalLinearSelection
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.SampleBudget

/-! Rational field checks, computed sample budgets and native rational median
selection. Probabilities still refer to the actual quantum measurement law.
Primitive bit costs and preparation execution are separate obligations. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def rationalNeighborField (h l r : ℚ) (s : Bool × Bool) : ℚ :=
  h + l * (if s.1 then -1 else 1) + r * (if s.2 then -1 else 1)

def localFieldGap (h l r : ℚ) : ℚ :=
  min (min |h+l+r| |h+l-r|) (min |h-l+r| |h-l-r|)

def checkLocalFieldGap (h l r : ℚ) : Bool := decide (0 < localFieldGap h l r)

theorem rational_neighbor_field_cast (h l r : ℚ) (s : Bool × Bool) :
    (rationalNeighborField h l r s : ℝ) = neighborField (h:ℝ) (l:ℝ) (r:ℝ) s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [rationalNeighborField, neighborField]

theorem local_field_gap_bound (h l r : ℚ) (s : Bool × Bool) :
    localFieldGap h l r ≤ |rationalNeighborField h l r s| := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [localFieldGap, rationalNeighborField, sub_eq_add_neg]

theorem check_local_field_gap_spec (h l r : ℚ) :
    checkLocalFieldGap h l r = true ↔ ∀ s, rationalNeighborField h l r s ≠ 0 := by
  simp only [checkLocalFieldGap, decide_eq_true_eq]
  constructor
  · intro hg s
    exact abs_pos.mp (lt_of_lt_of_le hg (local_field_gap_bound h l r s))
  · intro hn
    have h00 := abs_pos.mpr (hn (false,false))
    have h01 := abs_pos.mpr (hn (false,true))
    have h10 := abs_pos.mpr (hn (true,false))
    have h11 := abs_pos.mpr (hn (true,true))
    simp [rationalNeighborField] at h00 h01 h10 h11
    simpa [localFieldGap, sub_eq_add_neg, lt_min_iff] using
      And.intro (And.intro h00 h01) (And.intro h10 h11)

variable {S : Type*} [Fintype S] [DecidableEq S]

def rationalPauliScore (table : S → GaussianRat) (o : Bool × (Bool × S)) : ℚ :=
  if o.1 then -2 * (table o.2.2).2 * (if o.2.1 then -1 else 1)
  else 2 * (table o.2.2).1 * (if o.2.1 then -1 else 1)

def rationalPauliMean {L : ℕ} (table : S → GaussianRat)
    (ω : Fin L → Bool × (Bool × S)) : ℚ :=
  (∑ i, rationalPauliScore table (ω i)) / (L : ℚ)

def rationalPauliMedian (table : S → GaussianRat) (L r : ℕ)
    (ω : Fin (2*r+1) → Fin L → Bool × (Bool × S)) : ℚ × ℕ :=
  qSelect (List.ofFn (fun j => rationalPauliMean table (ω j))) r

omit [Fintype S] [DecidableEq S] in
theorem rational_pauli_score_cast (table : S → GaussianRat) (o : Bool × (Bool × S)) :
    (rationalPauliScore table o : ℝ) =
      pauliScore (fun s => ((table s).1:ℝ)) (fun s => ((table s).2:ℝ)) o := by
  rcases o with ⟨a,z,s⟩
  cases a <;> cases z <;> simp [rationalPauliScore, pauliScore]

omit [DecidableEq S] in
theorem rational_pauli_median_eq_real (p : FinDist (Bool × (Bool × S)))
    (table : S → GaussianRat) (L r : ℕ)
    (ω : Fin (2*r+1) → Fin L → Bool × (Bool × S)) :
    ((rationalPauliMedian table L r ω).1:ℝ) =
      p.medianOfMeans
        (pauliScore (fun s => ((table s).1:ℝ)) (fun s => ((table s).2:ℝ))) ω := by
  have hs := (rational_selection_median_exact_real_sorted_semantics r
    (fun j => rationalPauliMean table (ω j))).1
  have hm (j : Fin (2*r+1)) :
      (rationalPauliMean table (ω j):ℝ) =
        Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (pauliScore (fun s => ((table s).1:ℝ))
          (fun s => ((table s).2:ℝ))) (ω j) := by
    simp only [rationalPauliMean, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
      rational_pauli_score_cast, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg]
  let xs := List.ofFn (fun j => Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg
    (pauliScore (fun s => ((table s).1:ℝ)) (fun s => ((table s).2:ℝ))) (ω j))
  have he : (insertionSortCounted xs).1 = xs.mergeSort (· ≤ ·) := by
    exact ((insertionSortCounted_perm xs).trans (List.mergeSort_perm xs (· ≤ ·)).symm).eq_of_sortedLE
      (insertionSortCounted_sorted xs) (List.sortedLE_mergeSort (l:=xs))
  simp only [sortedBlockMedian, hm] at hs
  change ((rationalPauliMedian table L r ω).1:ℝ) = (insertionSortCounted xs).1.getD r 0 at hs
  rw [he] at hs
  simpa only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.medianOfMeans, show (2*r+1)/2 = r from by omega] using hs

omit [Fintype S] [DecidableEq S] in
theorem rational_pauli_median_comparisons (table : S → GaussianRat) (L r : ℕ)
    (ω : Fin (2*r+1) → Fin L → Bool × (Bool × S)) :
    (rationalPauliMedian table L r ω).2 ≤ 10000*(2*r+1) :=
  (rational_selection_median_exact_real_sorted_semantics r
    (fun j => rationalPauliMean table (ω j))).2

def readoutGroupSize (Δ τ ε : ℚ) : ℕ :=
  max 1 (Nat.ceil (32*(1/Δ+2*τ)^2/ε^2))

def readoutMedianRadius (η : ℚ) : ℕ := 4*phaseScale (1/η)

def readoutGroupCount (η : ℚ) : ℕ := 2*readoutMedianRadius η+1

theorem readout_group_size_valid (T Δ τ ε : ℚ) (hΔ : 0 < Δ)
    (hτ : 0 ≤ τ) (hε : 0 < ε) :
    0 < readoutGroupSize Δ τ ε ∧
    8*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2 ≤
      (readoutGroupSize Δ τ ε:ℝ)*((ε:ℝ)/2)^2 := by
  have hceil : (32*(1/Δ+2*τ)^2/ε^2 : ℚ) ≤ (readoutGroupSize Δ τ ε:ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil _)))
  have hc : (32*(1/(Δ:ℝ)+2*(τ:ℝ))^2/(ε:ℝ)^2) ≤ (readoutGroupSize Δ τ ε:ℝ) := by
    exact_mod_cast hceil
  have hΔr : 0 < (Δ:ℝ) := by exact_mod_cast hΔ
  have hτr : 0 ≤ (τ:ℝ) := by exact_mod_cast hτ
  have hεr : 0 < (ε:ℝ) := by exact_mod_cast hε
  have hmul := (div_le_iff₀ (pow_pos hεr 2)).mp hc
  have hmin := min_le_right |(T:ℝ)| (1/(Δ:ℝ))
  have hmin0 : 0 ≤ min |(T:ℝ)| (1/(Δ:ℝ)) := le_min (abs_nonneg _) (by positivity)
  have hsquare : (min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2 ≤ (1/(Δ:ℝ)+2*(τ:ℝ))^2 := by
    nlinarith
  constructor
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  · nlinarith

theorem readout_group_count_valid (η : ℚ) (hη : 0 < η) :
    0 < readoutGroupCount η ∧
    (3:ℝ)^(readoutGroupCount η/2)/(2:ℝ)^(readoutGroupCount η) ≤ (η:ℝ) := by
  let k := phaseScale (1/η)
  have hscale := phase_scale_valid (1/η)
  rw [abs_of_pos (by positivity)] at hscale
  have hηr : 0 < (η:ℝ) := by exact_mod_cast hη
  have hbudget : (1:ℝ)/(2:ℝ)^k ≤ (η:ℝ) := by
    have hr : (1:ℝ)/(η:ℝ) ≤ (2:ℝ)^k/2 := by
      have hc := (Rat.cast_le (K:=ℝ)).mpr hscale
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, k] using hc
    have hmul := (div_le_iff₀ hηr).mp hr
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hpow : ((3:ℝ)^4/(2:ℝ)^8)^k ≤ ((1:ℝ)/2)^k :=
    pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hn : readoutGroupCount η = 8*k+1 := by simp [readoutGroupCount, readoutMedianRadius,k]; omega
  constructor
  · rw [hn]; omega
  · rw [hn, show (8*k+1)/2 = 4*k from by omega]
    have he : (3:ℝ)^(4*k)/(2:ℝ)^(8*k+1) =
        (((3:ℝ)^4/(2:ℝ)^8)^k)/2 := by
      simp only [pow_add, pow_mul, pow_one, div_pow, div_div]
    rw [he]
    have he2 : ((1:ℝ)/2)^k = 1/(2:ℝ)^k := by simp
    rw [he2] at hpow
    have hp0 : 0 ≤ ((3:ℝ)^4/(2:ℝ)^8)^k := by positivity
    linarith

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Computed group size, odd group count and native rational selection replace
the external sample budget and real median arithmetic. -/
theorem computed_ising_readout_error (base : S × E → ℝ) (field : S → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (T Δ τ ε η : ℚ) (δ : ℝ) (hΔ : 0 < Δ) (hτ : 0 < τ) (hε : 0 < ε) (hη : 0 < η)
    (hgap : ∀ s, Δ ≤ |field s|) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool × (Bool × S) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s => automaticIsingCoeff (field s) T Δ τ)
              (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω).1:ℝ) -
            isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ (η:ℝ) := by
  obtain ⟨hL,hsamples⟩ := readout_group_size_valid T Δ τ ε hΔ hτ.le hε
  obtain ⟨hM,hfailure⟩ := readout_group_count_valid η hη
  have hεr : 0 < (ε:ℝ)/2 := by exact_mod_cast (div_pos hε (by norm_num : (0:ℚ)<2))
  have hp := automatic_ising_prepared_integral_median_error base field ψ φ hψ hφ
    T Δ τ ((ε:ℝ)/2) δ (readoutGroupSize Δ τ ε) (readoutGroupCount η)
    hΔ hτ hgap hL hM hεr hδ hfidelity hsamples
  have hn (ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ τ ε) → Bool × (Bool × S)) :=
    rational_pauli_median_eq_real (localPauliLaw φ hφ)
      (fun s => automaticIsingCoeff (field s) T Δ τ)
      (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω
  simp_rw [hn]
  exact hp.trans hfailure

/-- Checking the four explicitly supplied local rational fields obtains the
gap used by the actual table and sample selection; no hgap is supplied. -/
theorem checked_local_ising_readout_error (base : (Bool × Bool) × E → ℝ)
    (h l r T τ ε η : ℚ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × ((Bool × Bool) × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) (δ : ℝ)
    (hcheck : checkLocalFieldGap h l r = true) (hτ : 0 < τ) (hε : 0 < ε) (hη : 0 < η)
    (hδ : 0 ≤ δ) (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize (localFieldGap h l r) τ ε) →
          Bool × (Bool × (Bool × Bool)) =>
        (ε:ℝ)/2+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(localFieldGap h l r:ℝ))+2*(τ:ℝ))*δ <
          |((rationalPauliMedian (fun s => automaticIsingCoeff (rationalNeighborField h l r s)
                T (localFieldGap h l r) τ)
              (readoutGroupSize (localFieldGap h l r) τ ε) (readoutMedianRadius η) ω).1:ℝ) -
            isingIntegral base (fun j => neighborField (h:ℝ) (l:ℝ) (r:ℝ) j.1) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ (η:ℝ) := by
  have hΔ : 0 < localFieldGap h l r := of_decide_eq_true hcheck
  simpa only [rational_neighbor_field_cast] using
    computed_ising_readout_error base (rationalNeighborField h l r) ψ φ hψ hφ
      T (localFieldGap h l r) τ ε η δ hΔ hτ hε hη
      (local_field_gap_bound h l r) hδ hfidelity

end QuantumAlgorithmResearch.DenseHistory
