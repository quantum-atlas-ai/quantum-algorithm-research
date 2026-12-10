module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.KoopmanPopulationThreshold
public import Mathlib.Analysis.Complex.Trigonometric
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MGG.DFT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Finite inverse Fourier readout and the geometric-series phase-estimation bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseEstimation

open Real MGGFourier
open scoped BigOperators

noncomputable section

/-- The controlled phase in turns. -/
def phasor (θ : ℝ) : ℂ := Complex.exp (Complex.I * (2*π*θ : ℝ))

/-- Grid amplitude after uniform preparation, controlled powers and inverse
    Fourier readout, in terms of the difference from the indicated bin. -/
def amplitude (M : ℕ) (δ : ℝ) : ℂ :=
  (∑ j ∈ Finset.range M, phasor δ ^ j) / (M : ℂ)

/-- The probability of one particular Fourier bin. -/
def probability (M : ℕ) (δ : ℝ) : ℝ := ‖amplitude M δ‖^2

/-- A phase point on the circle has modulus one. -/
theorem phasor_norm (δ : ℝ) : ‖phasor δ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Integer turns preserve the original finite Fourier amplitude. -/
theorem phasor_add_one (δ : ℝ) : phasor (δ+1) = phasor δ := by
  unfold phasor
  push_cast
  rw [show Complex.I*(2*(π : ℂ)*((δ : ℂ)+1)) =
      Complex.I*(2*(π : ℂ)*(δ : ℂ)) + 2*(π : ℂ)*Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Opposite reflection phases have conjugate phasors. -/
theorem phasor_neg (δ : ℝ) : phasor (-δ) = starRingEnd ℂ (phasor δ) := by
  unfold phasor
  rw [← Complex.exp_conj]
  push_cast
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

/-- Reflecting the phase offset leaves the bin probability unchanged. -/
theorem probability_neg (M : ℕ) (δ : ℝ) :
    probability M (-δ) = probability M δ := by
  have hh : amplitude M (-δ) = starRingEnd ℂ (amplitude M δ) := by
    unfold amplitude
    simp only [phasor_neg, map_div₀, map_sum, map_pow, map_natCast]
  rw [probability, hh, Complex.norm_conj, probability]

/-- The negative reflection phase supplies the same mass to the measured
    conjugate bin, including wraparound of the register origin. -/
theorem mirrored_bin {M r : ℕ} (hM : 0 < M) (hr : r ≤ M) (θ : ℝ) :
    probability M (-θ-((M-r : ℕ) : ℝ)/M) = probability M (θ-(r : ℝ)/M) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have he : -θ-((M-r : ℕ) : ℝ)/M = -(θ-(r : ℝ)/M)-1 := by
    rw [Nat.cast_sub hr]
    field_simp
    ring
  rw [he, ← probability_neg M (θ-(r : ℝ)/M)]
  have hh := phasor_add_one (-(θ-(r : ℝ)/M)-1)
  rw [sub_add_cancel] at hh
  unfold probability amplitude
  simp only [← hh]

/-- Fold phase offsets within one turn onto the principal half-turn. -/
def wrap (δ : ℝ) : ℝ := if 1/2 < δ then δ-1 else if δ < -(1/2) then δ+1 else δ

/-- Recentring a bin within the half-turn uses exactly the same phasor. -/
theorem phasor_wrap (δ : ℝ) : phasor (wrap δ) = phasor δ := by
  unfold wrap
  split
  · have h := phasor_add_one (δ-1)
    rw [sub_add_cancel] at h
    exact h.symm
  · split
    · exact phasor_add_one δ
    · rfl

/-- The denominator of the geometric sum is at least four times the folded distance. -/
theorem denominator_lower {δ : ℝ} (hδ : |δ| ≤ 1/2) :
    4*|δ| ≤ ‖phasor δ - 1‖ := by
  unfold phasor
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*π*δ/2 = π*δ by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hπ : 0 ≤ π*|δ| := by positivity
  have hπ' : π*|δ| ≤ π/2 := by nlinarith only [mul_le_mul_of_nonneg_left hδ pi_pos.le]
  have hh := mul_le_sin hπ hπ'
  have hx : (2/π)*(π*|δ|) = 2*|δ| := by field_simp
  rw [hx] at hh
  have hb : π*|δ| ≤ π := hπ'.trans (by linarith [pi_pos])
  have habs : sin (π*|δ|) = |sin (π*δ)| := by
    rcases le_total 0 δ with h | h
    · have hs : 0 ≤ sin (π*δ) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by simpa only [abs_of_nonneg h] using hb)
      rw [abs_of_nonneg h, abs_of_nonneg hs]
    · have hs : 0 ≤ sin (π*|δ|) := sin_nonneg_of_nonneg_of_le_pi hπ hb
      rw [abs_of_nonpos h, mul_neg, sin_neg] at hs ⊢
      exact (abs_of_nonpos (by linarith)).symm
  rw [habs] at hh
  linarith only [hh]

/-- The actual geometric numerator has modulus at most two, which bounds
    each measured bin away from the true phase. -/
theorem probability_le {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : 0 < |δ|) (hδ' : |δ| ≤ 1/2) :
    probability M δ ≤ 1/(4*((M : ℝ)*|δ|)^2) := by
  let G := ∑ j ∈ Finset.range M, phasor δ ^ j
  let z := phasor δ
  have hh : G*(z-1) = z^M-1 := geom_sum_mul z M
  have hnorm : ‖G‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, hh]
    have ht := norm_sub_le (z^M) 1
    simpa [norm_pow, z, phasor_norm, one_add_one_eq_two] using ht
  have hd := denominator_lower hδ'
  have hb := mul_le_mul_of_nonneg_left hd (norm_nonneg G)
  have hc : ‖G‖ ≤ 1/(2*|δ|) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hnorm,hb]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hbound : ‖amplitude M δ‖ ≤ (1/(2*|δ|))/(M : ℝ) := by
    unfold amplitude
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hc hM'.le
  unfold probability
  calc
    _ ≤ ((1/(2*|δ|))/(M : ℝ))^2 := pow_le_pow_left₀ (norm_nonneg _) hbound _
    _ = _ := by field_simp; ring

/-- Folding the offset leaves the probability exactly unchanged. -/
theorem probability_wrap (M : ℕ) (δ : ℝ) :
    probability M (wrap δ) = probability M δ := by simp [probability, amplitude, phasor_wrap]

/-- The scalar inverse-square comparison used when grouping left and right bins. -/
theorem reciprocal_sq_le_telescope (j : ℝ) (hj : 2 ≤ j) :
    1/(4*(j-1)^2) ≤ (1/(j-2+1)-1/j)/2 := by
  have h0 : 0 < j-1 := by linarith
  have h1 : 0 < j := by linarith
  calc
    _ ≤ 1/(2*((j-1)*j)) := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith only [mul_nonneg (show 0 ≤ j-2 by linarith) h0.le])
    _ = _ := by
      rw [show j-2+1 = j-1 by ring]
      field_simp
      ring

/-- On the unit interval of wrapped displacement, the principal distance
    is the minimum of the two arc lengths. -/
theorem abs_wrap {δ : ℝ} (hδ : |δ| ≤ 1) :
    |wrap δ| = min |δ| (1-|δ|) := by
  have h := abs_le.mp hδ
  unfold wrap
  by_cases hh : 1/2 < δ
  · rw [ite_eq_left hh, abs_of_nonneg (by linarith : 0 ≤ δ),
      abs_of_nonpos (by linarith : δ-1 ≤ 0), min_eq_right (by linarith)]
    ring
  · rw [ite_eq_right hh]
    by_cases hl : δ < -(1/2)
    · rw [ite_eq_left hl, abs_of_nonpos (by linarith : δ ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ δ+1), min_eq_right (by linarith)]
      ring
    · rw [ite_eq_right hl, min_eq_left]
      have he : |δ| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith

/-- The lower and upper bounds of the folded displacement in bin units. -/
theorem distance_index {M r : ℕ} (hM : 0 < M) (hr : r < M) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let d := (M : ℝ) * |wrap ((a-r)/M)|
    let i := min r (M-r)
    (i : ℝ)-1 ≤ d ∧ d ≤ (i : ℝ)+1 ∧ |wrap ((a-r)/M)| ≤ 1/2 := by
  dsimp only
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr' : (r : ℝ) < M := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hA : |a-(r : ℝ)| ≤ M := by
    apply abs_le.mpr
    constructor <;> linarith
  have hd : |a-(r : ℝ)|/(M : ℝ) ≤ 1 := (div_le_iff₀ hM').2 (by simpa using hA)
  rw [← abs_of_pos hM', ← abs_div] at hd
  rw [abs_wrap hd, mul_min_of_nonneg _ _ hM'.le]
  have hmul : (M : ℝ)*|(a-r)/M| = |a-(r : ℝ)| := by
    rw [abs_div, abs_of_pos hM']
    field_simp
  rw [mul_sub, mul_one, hmul]
  have hi : (↑(min r (M-r)) : ℝ) = min (r : ℝ) ((M : ℝ)-r) := by
    rw [Nat.cast_min, Nat.cast_sub hr.le]
  rw [hi]
  have h₀ : (r : ℝ)-1 ≤ |a-r| :=
    (by linarith : (r : ℝ)-1 ≤ -(a-r)).trans (neg_le_abs _)
  have h₁ : |a-(r : ℝ)| ≤ r+1 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hl₀ : min (r : ℝ) ((M : ℝ)-r)-1 ≤ (r : ℝ)-1 :=
    sub_le_sub_right (min_le_left _ _) _
  have hl₁ : min (r : ℝ) ((M : ℝ)-r)-1 ≤ (M : ℝ)-r-1 :=
    sub_le_sub_right (min_le_right _ _) _
  have hh : min |a-(r : ℝ)| ((M : ℝ)-|a-r|) ≤ min (r : ℝ) ((M : ℝ)-r)+1 := by
    rw [← min_add_add_right]
    apply min_le_min h₁
    linarith
  have hp : min |(a-(r : ℝ))/M| (1-|(a-r)/M|) ≤ 1/2 := by
    rcases le_total |(a-(r : ℝ))/M| (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  exact ⟨le_min (hl₀.trans h₀) (hl₁.trans (by linarith)), hh, hp⟩

/-- One side of the bad-bin tail is bounded by a telescoping rational sequence. -/
def majorant (j : ℕ) : ℝ :=
  if 33 ≤ j then (1/((j : ℝ)-1)-1/(j : ℝ))/2 else 0

/-- All terms of the tail comparison are nonnegative. -/
theorem majorant_nonneg (j : ℕ) : 0 ≤ majorant j := by
  unfold majorant
  split
  next hj =>
    have hj' : (33 : ℝ) ≤ j := by exact_mod_cast hj
    apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  next => rfl

/-- The two finite sides are each at most a sixty-fourth of the total mass. -/
theorem majorant_sum (M : ℕ) :
    (∑ j ∈ Finset.range (M+1), majorant j) =
      if 33 ≤ M then (1/32 - 1/(M : ℝ))/2 else 0 := by
  induction M with
  | zero => simp [majorant]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : 33 ≤ M
    · have h' : 33 ≤ M+1 := by omega
      simp only [majorant, ite_eq_left h, ite_eq_left h', Nat.cast_succ, add_sub_cancel_right]
      ring
    · by_cases h' : 33 ≤ M+1
      · have hm : M = 32 := by omega
        subst M
        norm_num [majorant]
      · simp only [majorant, ite_eq_right h, ite_eq_right h', zero_add]

/-- Each genuinely bad bin is bounded by the majorant at its actual folded index. -/
theorem bad_probability {M r : ℕ} (hM : 0 < M) (hr : r < M) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hbad : 34 ≤ (M : ℝ)*|wrap ((a-r)/M)|) :
    probability M ((a-r)/M) ≤ majorant (min r (M-r)) := by
  obtain ⟨hl,hu,hhalf⟩ := distance_index hM hr ha ha'
  let j := min r (M-r)
  have hj : (33 : ℝ) ≤ j := by linarith
  have hjN : 33 ≤ j := by exact_mod_cast hj
  have hj' : 0 < (j : ℝ)-1 := by linarith
  have hd : 0 < |wrap ((a-r)/M)| := by
    by_contra hh
    have hz : |wrap ((a-r)/M)| = 0 := le_antisymm (le_of_not_gt hh) (abs_nonneg _)
    rw [hz, mul_zero] at hbad
    norm_num at hbad
  rw [← probability_wrap]
  refine (probability_le hM hd hhalf).trans ?_
  rw [majorant, ite_eq_left hjN]
  have hl' : ((j : ℝ)-1)^2 ≤ ((M : ℝ)*|wrap ((a-r)/M)|)^2 :=
    pow_le_pow_left₀ hj'.le hl 2
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 4))).trans ?_
  simpa only [show (j : ℝ)-2+1 = (j : ℝ)-1 by ring] using
    (reciprocal_sq_le_telescope (j : ℝ) (by linarith))

/-- The two sides of the centered measurement grid carry at most one
    thirty-second total probability outside thirty-four bins of folded error. -/
theorem centered_tail {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ r ∈ (Finset.range M).filter (fun r : ℕ =>
      34 ≤ (M : ℝ)*|wrap ((a-r)/M)|), probability M ((a-r)/M)) ≤ 1/32 := by
  classical
  let bad := (Finset.range M).filter (fun r : ℕ => 34 ≤ (M : ℝ)*|wrap ((a-r)/M)|)
  let p := fun r : ℕ => probability M ((a-r)/M)
  let idx := fun r : ℕ => min r (M-r)
  let L := bad.filter (fun r : ℕ => 2*r ≤ M)
  let R := bad.filter (fun r : ℕ => ¬ 2*r ≤ M)
  have hbad r (hr : r ∈ bad) : p r ≤ majorant (idx r) := by
    obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hr
    exact bad_probability hM (Finset.mem_range.mp h₀) ha ha' h₁
  have hsum : (∑ j ∈ Finset.range (M+1), majorant j) ≤ 1/32/2 := by
    rw [majorant_sum]
    split
    · have h : 0 ≤ 1/(M : ℝ) := by positivity
      linarith
    · norm_num
  have cover (T : Finset ℕ) : T ⊆ bad →
      Set.InjOn idx (↑T : Set ℕ) → (∑ r ∈ T, p r) ≤ 1/32/2 := by
    intro hT hInj
    have himage : T.image idx ⊆ Finset.range (M+1) := by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      have hrM := Finset.mem_range.mp (Finset.mem_filter.mp (hT hr)).1
      exact Finset.mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (by omega))
    calc
      _ ≤ ∑ r ∈ T, majorant (idx r) := Finset.sum_le_sum fun r hr => hbad r (hT hr)
      _ = ∑ t ∈ T.image idx, majorant t := (Finset.sum_image hInj).symm
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg himage
        (fun j _ _ => majorant_nonneg j)).trans hsum
  have hL : Set.InjOn idx (↑L : Set ℕ) := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [idx] at he
    rw [min_eq_left (by omega : i ≤ M-i), min_eq_left (by omega : j ≤ M-j)] at he
    exact he
  have hR : Set.InjOn idx (↑R : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨hiB,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjB,hj'⟩ := Finset.mem_filter.mp hj
    have hiM := Finset.mem_range.mp (Finset.mem_filter.mp hiB).1
    have hjM := Finset.mem_range.mp (Finset.mem_filter.mp hjB).1
    dsimp only [idx] at he
    rw [min_eq_right (by omega : M-i ≤ i), min_eq_right (by omega : M-j ≤ j)] at he
    omega
  have hs := add_le_add (cover L (Finset.filter_subset _ _) hL)
    (cover R (Finset.filter_subset _ _) hR)
  change (∑ r ∈ bad, p r) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun r => 2*r ≤ M)]
  linarith only [hs]

/-- The finite-DFT amplitude of the controlled phase state equals the geometric
    series for each actual grid bin. -/
theorem amplitude_dft {M : ℕ} (hM : 0 < M) (θ : ℝ) (a : Fin M) :
    amplitude M (θ-(a.val : ℝ)/M) =
      dft1d M (fun v => phasor θ ^ v.val) a / M := by
  classical
  unfold amplitude dft1d
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  dsimp only [phasor, ω]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Parseval normalizes exactly the probabilities of the actual measured bins. -/
theorem probability_total {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    (∑ a : Fin M, probability M (θ-(a.val : ℝ)/M)) = 1 := by
  let c : Fin M → ℂ := fun v => phasor θ ^ v.val
  have h := parseval_1d_complex M hM.ne' c
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  change (∑ a : Fin M, probability M (θ-(a.val : ℝ)/M)) = _
  have hs : ∀ v, ‖c v‖ ^ 2 = 1 := by simp [c, norm_pow, phasor_norm]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs] at h
  have hnorm := congrArg Complex.re h
  simp [Complex.re_sum, Complex.mul_re] at hnorm
  have hnR : (∑ v, ‖dft1d M c v‖^2) = (M : ℝ)*(M : ℝ) := by
    rw [← hnorm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [probability, amplitude_dft hM θ, norm_div, Complex.norm_natCast, div_pow]
  change (∑ v : Fin M, ‖dft1d M c v‖ ^ 2 / (M : ℝ)^2) = 1
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hnR]
  field_simp

/-- For the centered coordinates used in the proof of the tail bound, the
    identical normalizing Parseval calculation applies to the measured bins. -/
theorem centered_total {M : ℕ} (hM : 0 < M) (a : ℝ) :
    (∑ r : Fin M, probability M ((a-r.val)/M)) = 1 := by
  have hh (r : Fin M) : (a-(r.val : ℝ))/M = a/M-(r.val : ℝ)/M := sub_div _ _ _
  simpa only [hh] using probability_total hM (a/M)

/-- Reporting the absolute phase on the principal circle cannot enlarge the
    measured circular bin error. -/
theorem folded_readout_le {θ t : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (ht : 0 ≤ t) (_ht' : t ≤ 3/2) (hδ : |θ-t| ≤ 1) :
    |(|wrap t|)-θ| ≤ |wrap (θ-t)| := by
  have hdel := abs_le.mp hδ
  unfold wrap
  by_cases ht₀ : 1/2 < t
  · rw [ite_eq_left ht₀, ite_eq_right (by linarith : ¬ 1/2 < θ-t)]
    by_cases ht₁ : t ≤ 1
    · rw [abs_of_nonpos (sub_nonpos.mpr ht₁)]
      by_cases hd : θ-t < -(1/2)
      · rw [ite_eq_left hd, abs_of_nonneg (by linarith : 0 ≤ θ-t+1)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hd, abs_of_nonpos (by linarith : θ-t ≤ 0)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ t-1),
        ite_eq_left (by linarith : θ-t < -(1/2))]
      rw [show t-1-θ = -(θ-t+1) by ring, abs_neg]
  · rw [ite_eq_right ht₀, ite_eq_right (by linarith : ¬ t < -(1/2)), abs_of_nonneg ht,
      ite_eq_right (by linarith : ¬ 1/2 < θ-t),
      ite_eq_right (by linarith : ¬ θ-t < -(1/2)), abs_sub_comm]

/-- Only the publicly measured register determines the reported phase in radians. -/
def publicEstimate (M : ℕ) (r : Fin M) : ℝ := 2*π*|wrap ((r.val : ℝ)/M)|

/-- Re-index bins by their distance from the lower integer adjacent to the
    true phase. This permutation is used only to prove the measurement law. -/
def binRotation {M : ℕ} (origin : ℕ) : Equiv.Perm (Fin M) :=
  Equiv.ofBijective
    (fun r => ⟨(r.val+origin)%M, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)
    (Finite.injective_iff_bijective.mp (by
      intro r s h
      have he : Nat.ModEq M (r.val+origin) (s.val+origin) := congrArg Fin.val h
      have hh := Nat.ModEq.add_right_cancel' origin he
      rw [Nat.ModEq, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at hh
      exact Fin.ext hh))

/-- The public report is unchanged by subtracting the one whole turn used by
    the finite register in its rotated representation. -/
theorem folded_report_sub_one {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 3/2) :
    |wrap (t-1)| = |wrap t| := by
  unfold wrap
  rw [ite_eq_right (by linarith : ¬ 1/2 < t-1), ite_eq_right (by linarith : ¬ t-1 < -(1/2)),
    ite_eq_left (by linarith : 1/2 < t)]

/-- The exact Fourier readout has a uniform failure probability at most
    one thirty-second at tolerance τ/16, using a public register size. -/
theorem grid_phase_tail {M : ℕ} (hM : 0 < M) (θ τ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (_hτ : 0 < τ) (hsize : 34 * (32*π) ≤ τ * (M : ℝ)) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin M =>
      ¬ |publicEstimate M r - 2*π*θ| ≤ τ/16),
      probability M (θ-(r.val : ℝ)/M)) ≤ 1/32 := by
  classical
  let origin := ⌊(M : ℝ)*θ⌋₊
  let a := (M : ℝ)*θ-origin
  let R := binRotation (M := M) origin
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlow : (origin : ℝ) ≤ (M : ℝ)*θ := Nat.floor_le (by positivity)
  have hhigh : (M : ℝ)*θ < origin+1 := Nat.lt_floor_add_one _
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hOrigin : (origin : ℝ) / M ≤ 1/2 :=
    (div_le_iff₀ hM').2 (by nlinarith only [hlow, mul_le_mul_of_nonneg_left hθ' hM'.le])
  have hre : ∀ r : Fin M,
      probability M (θ-((R r).val : ℝ)/M) = probability M ((a-r.val)/M) ∧
      |publicEstimate M (R r)-2*π*θ| ≤ 2*π*|wrap ((a-r.val)/M)| := by
    intro r
    let t := ((r.val : ℝ)+origin)/M
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hr : (r.val : ℝ) < M := by exact_mod_cast r.isLt
    have ht' : t ≤ 3/2 := by
      unfold t
      apply (div_le_iff₀ hM').2
      have hor := (div_le_iff₀ hM').1 hOrigin
      linarith
    have he : θ-t = (a-r.val)/M := by
      unfold t a
      field_simp
      ring
    have hδ : |θ-t| ≤ 1 := by
      rw [he,abs_div,abs_of_pos hM']
      apply (div_le_iff₀ hM').2
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      simp only [one_mul]
      exact abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ r.val by positivity]⟩
    have herr := folded_readout_le hθ hθ' ht ht' hδ
    have hi : (R r).val = (r.val+origin)%M := rfl
    have hex : ((R r).val : ℝ)/M = t ∨
        (1 ≤ t ∧ ((R r).val : ℝ)/M = t-1) := by
      rw [hi]
      by_cases h : r.val+origin < M
      · left
        rw [Nat.mod_eq_of_lt h, Nat.cast_add]
      · right
        have hh : M ≤ r.val+origin := by omega
        have hhr : (M : ℝ) ≤ (r.val : ℝ)+origin := by exact_mod_cast hh
        have hor : (origin : ℝ) ≤ M/2 := by
          have hh' := (div_le_iff₀ hM').1 hOrigin
          linarith
        have hm : r.val+origin-M < M := by
          have hlt : (↑(r.val+origin) : ℝ) < ↑(M+M) := by push_cast; linarith
          have hNat : r.val+origin < M+M := by exact_mod_cast hlt
          omega
        refine ⟨(le_div_iff₀ hM').2 (by simpa using hhr), ?_⟩
        rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt hm, Nat.cast_sub hh, Nat.cast_add]
        dsimp [t]
        field_simp
    have hphase : |wrap (((R r).val : ℝ)/M)| = |wrap t| := by
      rcases hex with he' | ⟨ht₀,he'⟩
      · rw [he']
      · rw [he', folded_report_sub_one ht₀ ht']
    constructor
    · rcases hex with he' | ⟨_,he'⟩
      · rw [he', he]
      · rw [he', show θ-(t-1) = (θ-t)+1 by ring, he]
        simp [probability, amplitude, phasor_add_one]
    · unfold publicEstimate
      rw [hphase, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π), ← he]
      exact mul_le_mul_of_nonneg_left herr (by positivity)
  let p : Fin M → ℝ := fun r => probability M ((a-r.val)/M)
  have hequiv : (∑ r ∈ Finset.univ.filter (fun r : Fin M =>
      ¬ |publicEstimate M r - 2*π*θ| ≤ τ/16), probability M (θ-(r.val : ℝ)/M)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin M =>
      ¬ |publicEstimate M (R r) - 2*π*θ| ≤ τ/16), p r := by
    simp only [Finset.sum_filter]
    have he := Equiv.sum_comp R (fun r =>
      if ¬ |publicEstimate M r - 2*π*θ| ≤ τ/16 then probability M (θ-(r.val : ℝ)/M) else 0)
    have hp := fun r => (hre r).1
    simpa only [hp] using he.symm
  rw [hequiv]
  have hsubset : Finset.univ.filter (fun r : Fin M =>
      ¬ |publicEstimate M (R r) - 2*π*θ| ≤ τ/16) ⊆
      Finset.univ.filter (fun r : Fin M => 34 ≤ (M : ℝ)*|wrap ((a-r.val)/M)|) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have herr := (hre r).2
    have hn := lt_of_not_ge hr.2
    have h₀ := mul_lt_mul_of_pos_left (hn.trans_le herr) hM'
    have hpi : 0 < 2*π := by positivity
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hpi
    nlinarith only [hsize,h₀,hh]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun r _ _ => sq_nonneg _)).trans ?_
  have ht := centered_tail hM ha ha'
  rw [Finset.sum_filter] at ht ⊢
  change (∑ r : Fin M, if 34 ≤ (M : ℝ)*|wrap ((a-r.val)/M)| then
      probability M ((a-r.val)/M) else 0) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => if 34 ≤ (M : ℝ)*|wrap ((a-r)/M)| then
    probability M ((a-r)/M) else 0) M]
  exact ht

end

/-- A reflection uses a conjugate pair of device blocks, with both calls
    explicitly listed; public operations do not count as device calls. -/
inductive Instruction
  | prepare
  | deviceForward
  | deviceInverse
  | projectPhase
  | inverseFourier
  | measure
  deriving DecidableEq

/-- Expanded controlled powers, so the phase bits themselves determine all device calls. -/
def powers : ℕ → List Instruction
  | 0 => []
  | b+1 => powers b ++ (List.replicate (2^b : ℕ)
      [Instruction.deviceForward,.projectPhase,.deviceInverse,.projectPhase]).flatten

/-- Readout adds only preparation, the inverse Fourier operator and measurement. -/
def program (bits : ℕ) : List Instruction :=
  [.prepare] ++ powers bits ++ [.inverseFourier,.measure]

/-- Both forward and inverse calls are fully charged for the chosen grid. -/
theorem program_calls (bits : ℕ) :
    (program bits).count .deviceForward + 1 = 2^bits ∧
    (program bits).count .deviceInverse + 1 = 2^bits := by
  have h (b : ℕ) : (powers b).count .deviceForward + 1 = 2^b ∧
      (powers b).count .deviceInverse + 1 = 2^b := by
    induction b with
    | zero => decide
    | succ b ih =>
      have hrep (n : ℕ) :
          let L := (List.replicate n
            [Instruction.deviceForward,.projectPhase,.deviceInverse,.projectPhase]).flatten
          L.count .deviceForward = n ∧ L.count .deviceInverse = n := by
        induction n with
        | zero => decide
        | succ n ih' =>
          simp only [List.replicate_succ, List.flatten_cons, List.count_append]
          obtain ⟨h₀,h₁⟩ := ih'
          simp [h₀,h₁, Nat.add_comm]
      obtain ⟨ha,hb⟩ := hrep (2^b)
      have ⟨hc,hd⟩ := ih
      simp only [powers, List.count_append, ha, hb, pow_succ]
      omega
  simpa [program, List.count_append] using h bits

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseEstimation
