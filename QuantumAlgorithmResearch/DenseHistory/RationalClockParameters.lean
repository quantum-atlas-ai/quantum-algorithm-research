import QuantumAlgorithmResearch.DenseHistory.RationalClockAccuracy
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring
set_option backward.isDefEq.respectTransparency false
/-! Bounded, executable rational parameter selection for the finite clock.
Search bounds are logarithmic; every search has a proved valid endpoint.
All arithmetic and coefficient production are explicit finite computations. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

/-- A dyadic exponent above the natural ceiling of a rational request. -/
def dyadicBits (x : ℚ) : ℕ := Nat.clog 2 ⌈x⌉₊

/-- A finite search with a valid default endpoint; it evaluates at most bound+1 predicates. -/
def boundedChoice (P : ℕ → Prop) [DecidablePred P] (bound : ℕ) : ℕ :=
  (List.range (bound+1)).foldr (fun k rest => if P k then k else rest) bound

theorem boundedChoice_valid (P : ℕ → Prop) [DecidablePred P] (bound : ℕ) (h : P bound) :
    P (boundedChoice P bound) := by
  unfold boundedChoice
  generalize List.range (bound+1) = xs
  induction xs with
  | nil => exact h
  | cons k xs ih =>
    simp only [List.foldr_cons]
    split_ifs with hk
    · exact hk
    · exact ih

theorem boundedChoice_le (P : ℕ → Prop) [DecidablePred P] (bound : ℕ) :
    boundedChoice P bound ≤ bound := by
  have hf (xs : List ℕ) (hx : ∀ k ∈ xs, k ≤ bound) :
      xs.foldr (fun k rest => if P k then k else rest) bound ≤ bound := by
    induction xs with
    | nil => exact le_refl _
    | cons k xs ih =>
      simp only [List.foldr_cons]
      split_ifs
      · exact hx k (by simp)
      · exact ih (fun j hj => hx j (by simp [hj]))
  exact hf _ (fun k hk => by have := List.mem_range.mp hk; omega)

theorem dyadicBits_bound (x : ℚ) : x ≤ (2:ℚ)^(dyadicBits x) := by
  calc
    _ ≤ (⌈x⌉₊:ℚ) := Nat.le_ceil x
    _ ≤ _ := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) ⌈x⌉₊

private theorem nat_le_two_pow (m : ℕ) : (m:ℚ) ≤ (2:ℚ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    have hp : (1:ℚ) ≤ (2:ℚ)^m := one_le_pow₀ (by norm_num)
    linarith

/-- A logarithmic endpoint suffices for the combined full-line and normalizer tails. -/
def massSearchBound (T ε Δ : ℚ) : ℕ := max 1 (dyadicBits (288*(T+4/Δ)/ε))

def massBudget (T ε Δ : ℚ) (m : ℕ) : Prop :=
  1 ≤ m ∧ 18*(T+4*m/Δ)/(4:ℚ)^m ≤ ε/16

instance (T ε Δ : ℚ) : DecidablePred (massBudget T ε Δ) := fun m => by
  unfold massBudget
  infer_instance

theorem massSearchBound_valid (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    massBudget T ε Δ (massSearchBound T ε Δ) := by
  let m := massSearchBound T ε Δ
  have hm : 1 ≤ m := le_max_left _ _
  have hb : 288*(T+4/Δ)/ε ≤ (2:ℚ)^m :=
    (dyadicBits_bound _).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have hp : (0:ℚ) < (2:ℚ)^m := by positivity
  have hp1 : (1:ℚ) ≤ (2:ℚ)^m := one_le_pow₀ (by norm_num)
  have hm2 := nat_le_two_pow m
  have hnum : T+4*m/Δ ≤ (2:ℚ)^m*(T+4/Δ) := by
    have hT' := mul_le_mul_of_nonneg_right hp1 hT
    have hm' := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ 4/Δ by positivity)
    calc
      _ = T+(m:ℚ)*(4/Δ) := by ring
      _ ≤ (2:ℚ)^m*T+(2:ℚ)^m*(4/Δ) := add_le_add (by simpa using hT') hm'
      _ = _ := by ring
  have hpow : (4:ℚ)^m = ((2:ℚ)^m)^2 := by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  refine ⟨hm, ?_⟩
  change 18*(T+4*m/Δ)/(4:ℚ)^m ≤ _
  calc
    _ ≤ 18*((2:ℚ)^m*(T+4/Δ))/(4:ℚ)^m := by gcongr
    _ = 18*(T+4/Δ)/(2:ℚ)^m := by rw [hpow]; field_simp
    _ ≤ ε/16 := by
      apply (div_le_iff₀ hp).mpr
      have h := (div_le_iff₀ hε).mp hb
      nlinarith

private theorem rationalSincRemainder_nonneg (d : ℕ) : 0 ≤ rationalSincRemainder d := by
  unfold rationalSincRemainder
  positivity

private theorem rationalSincRemainder_step (d : ℕ) :
    rationalSincRemainder (d+1) =
      4*rationalSincRemainder d/((2*d+4:ℚ)*(2*d+5:ℚ)) := by
  unfold rationalSincRemainder
  rw [show 2*(d+1)+2 = (2*d+2)+2 by omega,
    show 2*(d+1)+3 = (2*d+3)+1+1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, pow_add]
  push_cast
  field_simp
  ring

theorem rationalSincRemainder_geometric (d : ℕ) :
    rationalSincRemainder d ≤ 1/(2:ℚ)^d := by
  induction d with
  | zero => norm_num [rationalSincRemainder]
  | succ d ih =>
    have hd : (0:ℚ) ≤ d := Nat.cast_nonneg _
    have hden : (0:ℚ) < (2*d+4)*(2*d+5) := by positivity
    have hstep : rationalSincRemainder (d+1) ≤ rationalSincRemainder d/2 := by
      rw [rationalSincRemainder_step]
      apply (div_le_iff₀ hden).mpr
      have h := mul_le_mul_of_nonneg_left (show (8:ℚ) ≤ (2*d+4)*(2*d+5) by nlinarith)
        (rationalSincRemainder_nonneg d)
      nlinarith
    calc
      _ ≤ rationalSincRemainder d/2 := hstep
      _ ≤ (1/(2:ℚ)^d)/2 := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- An odd logarithmic endpoint for the combined normalizer and weight error. -/
def degreeSearchBound (m : ℕ) (W ε : ℚ) : ℕ := 2*dyadicBits (384*(m:ℚ)^2*W/ε)+1

def degreeBudget (m : ℕ) (W ε : ℚ) (d : ℕ) : Prop :=
  Odd d ∧ 24*(m:ℚ)^2*W*rationalSincRemainder d ≤ ε/16

instance (m : ℕ) (W ε : ℚ) : DecidablePred (degreeBudget m W ε) := fun d => by
  unfold degreeBudget
  infer_instance

theorem degreeSearchBound_valid (m : ℕ) (W ε : ℚ) (hW : 0 ≤ W) (hε : 0 < ε) :
    degreeBudget m W ε (degreeSearchBound m W ε) := by
  let k := dyadicBits (384*(m:ℚ)^2*W/ε)
  have hk : 384*(m:ℚ)^2*W/ε ≤ (2:ℚ)^k := dyadicBits_bound _
  have hr : rationalSincRemainder (2*k+1) ≤ 1/(2:ℚ)^k := by
    apply (rationalSincRemainder_geometric _).trans
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨⟨k, rfl⟩, ?_⟩
  change 24*(m:ℚ)^2*W*rationalSincRemainder (2*k+1) ≤ _
  calc
    _ ≤ 24*(m:ℚ)^2*W*(1/(2:ℚ)^k) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (24*(m:ℚ)^2*W)/(2:ℚ)^k := by ring
    _ ≤ ε/16 := by
      apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^k)).mpr
      have h := (div_le_iff₀ hε).mp hk
      nlinarith

structure RationalClockPlan where
  m : ℕ
  d : ℕ
  bits : ℕ
  deriving DecidableEq, Repr

/-- A finite rational computation of all scalar approximation parameters. -/
def clockParameters (T ε Δ α : ℚ) : RationalClockPlan :=
  let m := boundedChoice (massBudget T ε Δ) (massSearchBound T ε Δ)
  let S := 4*m/Δ
  let d := boundedChoice (degreeBudget m (T+2*S) ε) (degreeSearchBound m (T+2*S) ε)
  let bits := dyadicBits (16*rationalNormalizer m d*(T+2*S)*(m+1+2*α*S)/ε)
  ⟨m,d,bits⟩

/-- Runtime guard for the finite rational input domain. -/
def clockParameters? (T ε Δ α : ℚ) : Option RationalClockPlan :=
  if 0 ≤ T ∧ 0 < ε ∧ 0 < Δ ∧ 0 ≤ α then some (clockParameters T ε Δ α) else none

theorem clockParameters?_valid (T ε Δ α : ℚ) (hT : 0 ≤ T) (hε : 0 < ε)
    (hΔ : 0 < Δ) (hα : 0 ≤ α) :
    clockParameters? T ε Δ α = some (clockParameters T ε Δ α) := by
  simp only [clockParameters?, hT, hε, hΔ, hα, and_self, ite_true]

/-- Terminating searches and the dyadic clock meet all three concrete scalar budgets. -/
theorem clockParameters_spec (T ε Δ α : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    let p := clockParameters T ε Δ α
    let S := 4*p.m/Δ
    1 ≤ p.m ∧ Odd p.d ∧ 0 < (2:ℕ)^p.bits ∧
      18*(T+S)/(4:ℚ)^p.m ≤ ε/16 ∧
      24*(p.m:ℚ)^2*(T+2*S)*rationalSincRemainder p.d ≤ ε/16 ∧
      rationalNormalizer p.m p.d*(T+2*S)*(p.m+1+2*α*S)/(2:ℚ)^p.bits ≤ ε/16 ∧
      p.m ≤ massSearchBound T ε Δ ∧ p.d ≤ degreeSearchBound p.m (T+2*S) ε := by
  let m := boundedChoice (massBudget T ε Δ) (massSearchBound T ε Δ)
  let S : ℚ := 4*m/Δ
  let d := boundedChoice (degreeBudget m (T+2*S) ε) (degreeSearchBound m (T+2*S) ε)
  let b := dyadicBits (16*rationalNormalizer m d*(T+2*S)*(m+1+2*α*S)/ε)
  have hm : massBudget T ε Δ m := boundedChoice_valid _ _ (massSearchBound_valid T ε Δ hT hε hΔ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hd : degreeBudget m (T+2*S) ε d :=
    boundedChoice_valid _ _ (degreeSearchBound_valid m (T+2*S) ε (by positivity) hε)
  change 1 ≤ m ∧ Odd d ∧ 0 < (2:ℕ)^b ∧
      18*(T+S)/(4:ℚ)^m ≤ ε/16 ∧
      24*(m:ℚ)^2*(T+2*S)*rationalSincRemainder d ≤ ε/16 ∧
      rationalNormalizer m d*(T+2*S)*(m+1+2*α*S)/(2:ℚ)^b ≤ ε/16 ∧
      m ≤ massSearchBound T ε Δ ∧ d ≤ degreeSearchBound m (T+2*S) ε
  refine ⟨hm.1, hd.1, by positivity, hm.2, hd.2, ?_, boundedChoice_le _ _, boundedChoice_le _ _⟩
  have hb := dyadicBits_bound (16*rationalNormalizer m d*(T+2*S)*(m+1+2*α*S)/ε)
  change _ ≤ (2:ℚ)^b at hb
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^b)).mpr
  have h := (div_le_iff₀ hε).mp hb
  nlinarith

/-- The actual returned parameters, interpreted in ℝ, meet the scalar error allocation. -/
theorem generated_error_bound (T ε Δ α : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    let p := clockParameters T ε Δ α
    let S : ℝ := (4*p.m:ℝ)/Δ
    18*((T:ℝ)+S)/(4:ℝ)^p.m+
      (rationalNormalizer p.m p.d:ℝ)*((T:ℝ)+2*S)*(p.m+1+2*(α:ℝ)*S)/(2:ℝ)^p.bits+
      24*(p.m:ℝ)^2*((T:ℝ)+2*S)*((2:ℝ)^(2*p.d+2)/(Nat.factorial (2*p.d+3):ℝ)) ≤ 3*(ε:ℝ)/16 := by
  let p := clockParameters T ε Δ α
  have hs := clockParameters_spec T ε Δ α hT hε hΔ
  change 1 ≤ p.m ∧ _ at hs
  have h : 18*(T+4*p.m/Δ)/(4:ℚ)^p.m+
      rationalNormalizer p.m p.d*(T+2*(4*p.m/Δ))*(p.m+1+2*α*(4*p.m/Δ))/(2:ℚ)^p.bits+
      24*(p.m:ℚ)^2*(T+2*(4*p.m/Δ))*rationalSincRemainder p.d ≤ 3*ε/16 := by
    linarith [hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1]
  unfold rationalSincRemainder at h
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  exact hR

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
