module

public import QuantumAlgorithmResearch.QlsParallelDepth.NativeSparse
import Mathlib.NumberTheory.Harmonic.Bounds

/-!

Public fixed iteration counts guarantee the rational output error at
a requested precision. No search for an exact real floor is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.NativePlan

open NativeWeights NativeFilter NativeTicket

/-- Common integral bound for every sinc argument. -/
def argumentBound (u J : ℕ) : ℕ := 2 * (u * J) + 1

/-- A public Taylor half-length and pi precision sufficient for all
retained modes at the requested aggregate weight precision. -/
def stages (u J precision : ℕ) : ℕ :=
  2 * argumentBound u J ^ 2 + precision + J +
    Nat.clog 2 (CoarseTicket.supportCount u J * (J + 2)) + 4

/-- Known polynomial-size ticket register with one rounding allowance
per retained mode. -/
def bits (u J precision : ℕ) : ℕ := CoarseTicket.ticketWidth u J precision

private theorem box_decay (gap : ℚ) (_hg0 : 0 ≤ gap) (hg1 : gap ≤ 1) (s : ℕ) :
    (boxLoss gap s : ℝ) ≤ 8 * ((2 : ℝ) ^ s)⁻¹ := by
  have hg1' : (gap : ℝ) ≤ 1 := by exact_mod_cast hg1
  unfold boxLoss piInterval
  push_cast
  let e : ℝ := ((2 : ℝ)⁻¹) ^ s
  have he : 0 ≤ e := by unfold e; positivity
  have hev : ((2 : ℝ)⁻¹) ^ (s + 2) = e / 4 := by
    rw [pow_add]
    rw [show ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 by norm_num]
    change e * (1 / 4) = e / 4
    ring
  rw [hev]
  have h : (gap : ℝ) * e ≤ e := mul_le_of_le_one_left he hg1'
  rw [← inv_pow]
  change (gap : ℝ) * ((Qatlib.Concepts.AmplitudeCore.PreparedReadout.piRatApprox s : ℝ) + e / 4 -
    ((Qatlib.Concepts.AmplitudeCore.PreparedReadout.piRatApprox s : ℝ) - e / 4)) / 8 ≤ 8 * e
  nlinarith only [h, he]

private theorem exponent_le {u m J k : ℕ} (hu : 0 < u) (hk : k ≤ u * J) :
    FilterLcu.bellExponent u m k ≤ J := by
  have ht := Nat.div_mul_le_self (k - 1) (u * m)
  have he : u * FilterLcu.bellExponent u m k ≤ u * J := by
    unfold FilterLcu.bellExponent
    rw [← Nat.mul_assoc, Nat.mul_comm (u * m)]
    exact ht.trans ((Nat.sub_le _ _).trans hk)
  by_contra! hn
  exact (not_lt_of_ge he) (Nat.mul_lt_mul_of_pos_left hn hu)

private theorem bounds (gap : ℚ) (hg0 : 0 ≤ gap) (hg1 : gap ≤ 1) (u J : ℕ) (hu : 0 < u)
    (k : ℕ) (hk : k ≤ u * J) :
    |(boxArgument gap k : ℝ)| ≤ argumentBound u J ∧
      ∀ j, |(windowArgument u k j : ℝ)| ≤ argumentBound u J := by
  have hg0' : 0 ≤ (gap : ℝ) := by exact_mod_cast hg0
  have hg1' : (gap : ℝ) ≤ 1 := by exact_mod_cast hg1
  have hk' : (k : ℝ) ≤ u * J := by exact_mod_cast hk
  constructor
  · unfold boxArgument argumentBound
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hx := mul_le_of_le_one_left (Nat.cast_nonneg k) hg1'
    linarith
  · intro j
    unfold windowArgument argumentBound
    push_cast
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
    have hp : (1 : ℝ) ≤ (u : ℝ) * ((j : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hu' hj
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (show 0 ≤ 2 * (k : ℝ) by positivity) hp).trans (by linarith)

private theorem natAbs_frequency (u J : ℕ) (i : Fin (CoarseTicket.supportCount u J)) :
    (frequency u J i).natAbs ≤ u * J := by
  have h := Finset.mem_Icc.mp (frequencyEquiv u J i).property
  change -((u * J : ℕ) : ℤ) ≤ frequency u J i ∧ frequency u J i ≤ (u * J : ℕ) at h
  omega

/-- The public choices meet every Taylor cutoff and certify the
aggregate mass error of the actual rational branch weights. -/
theorem certified (gap : ℚ) (hg0 : 0 ≤ gap) (hg1 : gap ≤ 1)
    (u m J precision : ℕ) (hu : 0 < u) :
    let s := stages u J precision
    (∀ i : Fin (CoarseTicket.supportCount u J),
      EnoughTerms gap (2 * s) u J (frequency u J i).natAbs) ∧
      (loss gap s (2 * s) u m J : ℝ) ≤ ((2 : ℝ) ^ precision)⁻¹ := by
  let s := stages u J precision
  let B := argumentBound u J
  let d : ℝ := 8 * ((2 : ℝ) ^ s)⁻¹
  let N := CoarseTicket.supportCount u J
  let r := Nat.clog 2 (N * (J + 2))
  have hd : 0 ≤ d := by unfold d; positivity
  have hB : 1 ≤ B := by unfold B argumentBound; omega
  have hs : 2 * B ^ 2 ≤ s := by unfold s stages B; omega
  have hdelta (k : ℕ) (hk : k ≤ u * J) :=
    bounds gap hg0 hg1 u J hu k hk
  have hFor (k : ℕ) (hk : k ≤ u * J) :
      EnoughTerms gap (2 * s) u J k ∧
      (factorLoss (boxArgument gap k) (2 * s) : ℝ) ≤ d ∧
      ∀ j, (factorLoss (windowArgument u k j) (2 * s) : ℝ) ≤ d := by
    obtain ⟨hbox, hwin⟩ := hdelta k hk
    have hbx := factorLoss_decay (boxArgument gap k) B s hB hs hbox
    have hw j := factorLoss_decay (windowArgument u k j) B s hB hs (hwin j)
    exact ⟨⟨hbx.1, fun j _ => (hw j).1⟩, hbx.2, fun j => (hw j).2⟩
  dsimp only
  refine ⟨fun i => (hFor _ (natAbs_frequency u J i)).1, ?_⟩
  rw [loss_eq]
  have hS (f : ℕ → ℚ) (hf : ∀ j, (f j : ℝ) ≤ d) (n : ℕ) :
      (NativeWeights.sum f n : ℝ) ≤ (n : ℝ) * d := by
    induction n with
    | zero => simp [NativeWeights.sum]
    | succ n ih =>
      rw [NativeWeights.sum, Rat.cast_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hf _)
  have hW (k : ℕ) (hk : k ≤ u * J) :
      (weightLoss gap s (2 * s) u m J k : ℝ) ≤ ((J : ℝ) + 2) * d * (2 : ℝ) ^ J := by
    obtain ⟨_, hbx, hwin⟩ := hFor k hk
    have hsum : (boxLoss gap s : ℝ) + (factorLoss (boxArgument gap k) (2 * s) : ℝ) +
        (NativeWeights.sum (fun j => factorLoss (windowArgument u k j) (2 * s)) J : ℝ) ≤
          ((J : ℝ) + 2) * d := by
      have h0 := box_decay gap hg0 hg1 s
      change (boxLoss gap s : ℝ) ≤ d at h0
      linarith only [h0, hbx, hS _ hwin J]
    unfold weightLoss
    push_cast
    exact mul_le_mul hsum (pow_le_pow_right₀ (by norm_num) (exponent_le hu hk)) (by positivity)
      (by unfold d; positivity)
  calc
    _ ≤ ∑ _ : Fin N, ((J : ℝ) + 2) * d * (2 : ℝ) ^ J :=
      Finset.sum_le_sum fun i _ => hW _ (natAbs_frequency u J i)
    _ = (N : ℝ) * (((J : ℝ) + 2) * d * (2 : ℝ) ^ J) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ r * (d * (2 : ℝ) ^ J) := by
      have hp : (N : ℝ) * ((J : ℝ) + 2) ≤ (2 : ℝ) ^ r := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N * (J + 2))
      calc
        _ = ((N : ℝ) * ((J : ℝ) + 2)) * d * (2 : ℝ) ^ J := by ring
        _ ≤ (2 : ℝ) ^ r * d * (2 : ℝ) ^ J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hd) (by positivity)
        _ = _ := mul_assoc _ _ _
    _ ≤ _ := by
      have hk : r + 3 + J + precision ≤ s := by
        unfold s stages r N
        omega
      unfold d
      rw [show ((2 : ℝ) ^ precision)⁻¹ = 1 / (2 : ℝ) ^ precision from (one_div _).symm]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ precision)).2
      have he : (2 : ℝ) ^ r * (8 * ((2 : ℝ) ^ s)⁻¹ * 2 ^ J) * 2 ^ precision =
          (2 : ℝ) ^ (r + 3 + J + precision) / (2 : ℝ) ^ s := by
        rw [pow_add, pow_add, pow_add]
        norm_num
        ring
      rw [he]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)).2
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)

/-- Choose a public smooth-window rate by flooring a rational harmonic
sum above a strict safety margin for the support radius. -/
def rate (gap : ℚ) (J : ℕ) : ℕ :=
  (Rat.floor (8 * harmonic J / gap)).toNat + 1

/-- The positive native rate gives the required support, with no exact
real ceiling in the emitted schedule. -/
theorem rate_support (gap : ℚ) (hg : 0 < gap) (J : ℕ) :
    0 < rate gap J ∧ PeriodicFilter.radius (rate gap J) J ≤ (gap : ℝ) / (2 * Real.pi) / 2 := by
  have hpos : 0 < rate gap J := Nat.succ_pos _
  have hpos' : (0 : ℝ) < rate gap J := by exact_mod_cast hpos
  have hg' : (0 : ℝ) < gap := by exact_mod_cast hg
  let x : ℚ := 8 * harmonic J / gap
  have hx : (x : ℝ) < (rate gap J : ℝ) := by
    have h := Int.lt_floor_add_one x
    have hc : (x : ℝ) < ((Rat.floor x : ℤ) : ℝ) + 1 := by exact_mod_cast h
    have hN : (Rat.floor x : ℤ) ≤ (Rat.floor x).toNat := Int.self_le_toNat _
    have hC : ((Rat.floor x : ℤ) : ℝ) ≤ ((Rat.floor x).toNat : ℝ) := by exact_mod_cast hN
    exact hc.trans_le (by
      change _ ≤ (((Rat.floor x).toNat + 1 : ℕ) : ℝ)
      push_cast
      linarith)
  have hx' : 8 * (harmonic J : ℝ) ≤ (rate gap J : ℝ) * (gap : ℝ) := by
    apply (div_le_iff₀ hg').1
    unfold x at hx
    push_cast at hx
    exact hx.le
  refine ⟨hpos, ?_⟩
  rw [FilterParameters.radius_eq_harmonic]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).2
  have hl : (2 / (Real.pi * (rate gap J : ℝ)) * (harmonic J : ℝ) * 2) *
      (2 * Real.pi) = 8 * (harmonic J : ℝ) / (rate gap J : ℝ) := by
    field_simp [Real.pi_ne_zero, hpos'.ne']
    ring
  rw [hl]
  exact (div_le_iff₀ hpos').2 (hx'.trans_eq (mul_comm _ _))

/-- Emit the executable interval guard words for the same native
success block and fixed public precision. -/
def decoder (gap : ℚ) (m J precision : ℕ) :=
  let u := rate gap J
  let s := stages u J precision
  let b := bits u J precision
  TicketDecoder.decoderWords b (NativeTicket.counts b (NativeFilter.weightAt gap s (2 * s) u m J))

/-- Guard work is bounded by the number of retained labels times the
ticket width, with no dependence on the size of the walk space. -/
theorem decoder_work (gap : ℚ) (m J precision : ℕ) :
    let u := rate gap J
    let b := bits u J precision
    ((decoder gap m J precision).map (fun e => e.2.length)).sum ≤
      CoarseTicket.supportCount u J * (68 * (b + 1) + 2) := by
  unfold decoder
  apply (TicketDecoder.decoder_work _ _).trans_eq
  rw [NativeTicket.counts, List.length_ofFn]

/-- Native rate rounding adds at most one beyond the logarithmic
harmonic rate, uniformly over the public gap. -/
theorem rate_le (gap : ℚ) (hg : 0 < gap) (J : ℕ) :
    (rate gap J : ℝ) ≤ 1 + 8 * (1 + Real.log J) / (gap : ℝ) := by
  let x : ℚ := 8 * harmonic J / gap
  have hx : (0 : ℚ) ≤ x := by
    have hh : 0 ≤ harmonic J := by
      unfold harmonic
      exact Finset.sum_nonneg fun _ _ => by positivity
    unfold x
    positivity
  have hf : 0 ≤ Rat.floor x := Int.floor_nonneg.mpr hx
  have hnat : ((Rat.floor x).toNat : ℤ) = Rat.floor x := Int.toNat_of_nonneg hf
  have hy : ((Rat.floor x).toNat : ℝ) ≤ (x : ℝ) := by
    have hh : ((Rat.floor x : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
    rw [← Int.cast_natCast, hnat]
    exact hh
  have hbound : (x : ℝ) ≤ 8 * (1 + Real.log J) / (gap : ℝ) := by
    unfold x
    push_cast
    have hg' : 0 < (gap : ℝ) := by exact_mod_cast hg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) (by norm_num)) hg'.le
  change (((Rat.floor x).toNat + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

end QuantumAlgorithmResearch.QlsParallelDepth.NativePlan
