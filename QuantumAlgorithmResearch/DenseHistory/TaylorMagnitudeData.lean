import QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
set_option backward.isDefEq.respectTransparency false
/-!
Pure finite rational-input magnitude data. The constructor reads L,U,tau in
Rat and a natural bit precision b. Its output is Q=2^b and
p=((L*abs(tau)).num.toNat*Q)/(L*abs(tau)).den, using Nat.div only.
U is used in the decidable admissibility check and its correctness conditions;
the one-sided value itself depends only on L,tau,b.

The core proof is Euclidean division on the actual stored numerator and
denominator. Alpha appears only in the real semantic enclosure theorem,
never in the constructor. There is no Real.floor, free alpha approximation
oracle, or caller-supplied output correctness law.

Enclosure acquisition, relative tightness and its time/space costs remain
separate input obligations. Quantum implementation consumers must explicitly
connect this packet to their actual circuit and error allocation.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeData

structure Packet where
  p : ℕ
  Q : ℕ
  deriving DecidableEq, Repr

def denominator (b : ℕ) : ℕ := 2^b

def sample (L τ : ℚ) : ℚ := L*abs τ

/-- Actual natural division of finite rational numerator data; total even on
negative input, whose correctness is not asserted by the nonnegative theorem. -/
def quotientNumerator (s : ℚ) (Q : ℕ) : ℕ := (s.num.toNat*Q)/s.den

def produce (L _U τ : ℚ) (b : ℕ) : Packet :=
  let s := sample L τ
  let Q := denominator b
  ⟨quotientNumerator s Q,Q⟩

/-- This is a check of supplied finite data, not of an inaccessible real alpha. -/
def inputOK (L U τ : ℚ) : Bool :=
  decide (0≤L ∧ L≤U ∧ U*abs τ≤1/2)

theorem inputOK_iff (L U τ : ℚ) :
    inputOK L U τ=true ↔ 0≤L ∧ L≤U ∧ U*abs τ≤1/2 := by
  simp only [inputOK,decide_eq_true_eq]

theorem produce_denominator (L U τ : ℚ) (b : ℕ) : (produce L U τ b).Q=2^b := rfl

theorem denominator_pos (b : ℕ) : 0<denominator b := pow_pos (by decide) b

theorem produce_denominator_pos (L U τ : ℚ) (b : ℕ) : 0<(produce L U τ b).Q :=
  denominator_pos b

theorem upper_value_independent (L U U' τ : ℚ) (b : ℕ) :
    produce L U τ b=produce L U' τ b := rfl

/-- Exact Nat quotient bracket on any nonnegative finite rational s.
Neither a rational floor implementation nor a real-number floor is used. -/
theorem quotient_bracket (s : ℚ) (hs : 0≤s) (Q : ℕ) (hQ : 0<Q) :
    (quotientNumerator s Q:ℚ)/Q ≤ s ∧
      s ≤ (quotientNumerator s Q:ℚ)/Q + 1/(Q:ℚ) := by
  let A := s.num.toNat
  let D := s.den
  let p := (A*Q)/D
  have hD : 0<D := s.den_pos
  have hn0 : 0≤s.num := Rat.num_nonneg.mpr hs
  have hn : (s.num.toNat:ℤ)=s.num := Int.toNat_of_nonneg hn0
  have hnq : (s.num.toNat:ℚ)=(s.num:ℚ) := by exact_mod_cast hn
  have hrep : s=(A:ℚ)/(D:ℚ) := by
    dsimp only [A,D]
    rw [hnq]
    exact s.num_div_den.symm
  have hlo : p*D≤A*Q := Nat.div_mul_le_self (A*Q) D
  have hmod := Nat.mod_lt (A*Q) hD
  have he : (A*Q)%D+D*p=A*Q := Nat.mod_add_div (A*Q) D
  have hhi : A*Q<(p+1)*D := by nlinarith
  have hQq : (0:ℚ)<Q := by exact_mod_cast hQ
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hloq : (p:ℚ)*(D:ℚ)≤(A:ℚ)*(Q:ℚ) := by exact_mod_cast hlo
  have hhiq : (A:ℚ)*(Q:ℚ)<((p:ℚ)+1)*(D:ℚ) := by exact_mod_cast hhi
  change (p:ℚ)/Q≤s ∧ s≤(p:ℚ)/Q+1/(Q:ℚ)
  constructor
  · rw [hrep]
    exact (div_le_div_iff₀ hQq hDq).mpr hloq
  · apply le_of_lt
    rw [hrep,← add_div]
    exact (div_lt_div_iff₀ hDq hQq).mpr hhiq

theorem quotient_gap (s : ℚ) (hs : 0≤s) (Q : ℕ) (hQ : 0<Q) :
    0≤s-(quotientNumerator s Q:ℚ)/Q ∧
      s-(quotientNumerator s Q:ℚ)/Q≤1/(Q:ℚ) := by
  have h := quotient_bracket s hs Q hQ
  constructor <;> linarith

theorem sample_nonneg (L τ : ℚ) (hL : 0≤L) : 0≤sample L τ :=
  mul_nonneg hL (abs_nonneg τ)

/-- One-sided dyadic approximation of the actual finite lower endpoint. -/
theorem produce_bracket (L U τ : ℚ) (b : ℕ) (hL : 0≤L) :
    (0:ℚ)≤((produce L U τ b).p:ℚ)/(produce L U τ b).Q ∧
      ((produce L U τ b).p:ℚ)/(produce L U τ b).Q≤sample L τ ∧
      sample L τ-((produce L U τ b).p:ℚ)/(produce L U τ b).Q≤1/(2:ℚ)^b := by
  have hb := quotient_bracket (sample L τ) (sample_nonneg L τ hL)
    (denominator b) (denominator_pos b)
  have hg := quotient_gap (sample L τ) (sample_nonneg L τ hL)
    (denominator b) (denominator_pos b)
  refine ⟨by positivity,hb.1,?_⟩
  simpa only [produce,denominator,Nat.cast_pow,Nat.cast_ofNat] using hg.2

/-- Admissibility is proved about the returned natural p,Q. U supplies the
finite cap; no rounding upward at the half threshold can occur. -/
theorem produce_admissible (L U τ : ℚ) (b : ℕ)
    (hL : 0≤L) (hLU : L≤U) (hcap : U*abs τ≤1/2) :
    0<(produce L U τ b).Q ∧ 2*(produce L U τ b).p≤(produce L U τ b).Q := by
  have hQ := produce_denominator_pos L U τ b
  have hQq : (0:ℚ)<(produce L U τ b).Q := by exact_mod_cast hQ
  have hρ : ((produce L U τ b).p:ℚ)/(produce L U τ b).Q≤1/2 :=
    (produce_bracket L U τ b hL).2.1.trans
      ((mul_le_mul_of_nonneg_right hLU (abs_nonneg τ)).trans hcap)
  have hm := (div_le_iff₀ hQq).mp hρ
  have htwice : (2:ℚ)*(produce L U τ b).p≤(produce L U τ b).Q := by linarith
  exact ⟨hQ,by exact_mod_cast htwice⟩

theorem checked_admissible (L U τ : ℚ) (b : ℕ) (hcheck : inputOK L U τ=true) :
    0<(produce L U τ b).Q ∧ 2*(produce L U τ b).p≤(produce L U τ b).Q := by
  obtain ⟨hL,hLU,hcap⟩ := (inputOK_iff L U τ).mp hcheck
  exact produce_admissible L U τ b hL hLU hcap

/-- Real semantic adapter for a supplied certified enclosure of the actual
normalization. Alpha is absent from produce; obtaining this enclosure is not free.
Strict alpha positivity is not needed by this arithmetic theorem itself. -/
theorem produce_enclosure_spec (L U τ : ℚ) (b : ℕ) (α : ℝ)
    (hL : 0≤L) (hlo : (L:ℝ)≤α) (hhi : α≤(U:ℝ)) (hcap : U*abs τ≤1/2) :
    0<(produce L U τ b).Q ∧
      2*(produce L U τ b).p≤(produce L U τ b).Q ∧
      0≤((produce L U τ b).p:ℝ)/(produce L U τ b).Q ∧
      ((produce L U τ b).p:ℝ)/(produce L U τ b).Q≤α*abs (τ:ℝ) ∧
      abs (((produce L U τ b).p:ℝ)/(produce L U τ b).Q-α*abs (τ:ℝ)) ≤
        ((U:ℝ)-(L:ℝ))*abs (τ:ℝ)+1/(2:ℝ)^b := by
  have hLU : L≤U := by exact_mod_cast hlo.trans hhi
  have hadm := produce_admissible L U τ b hL hLU hcap
  have hrat := produce_bracket L U τ b hL
  dsimp only [sample] at hrat
  have hlower : ((produce L U τ b).p:ℝ)/(produce L U τ b).Q≤(L:ℝ)*abs (τ:ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).2 hrat.2.1
    push_cast at hc
    exact hc
  have hgap : (L:ℝ)*abs (τ:ℝ)-((produce L U τ b).p:ℝ)/(produce L U τ b).Q≤
      1/(2:ℝ)^b := by
    have hc := (Rat.cast_le (K := ℝ)).2 hrat.2.2
    push_cast at hc
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using hc
  have htarget := hlower.trans (mul_le_mul_of_nonneg_right hlo (abs_nonneg (τ:ℝ)))
  refine ⟨hadm.1,hadm.2,by positivity,htarget,?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr htarget)]
  have hw := mul_le_mul_of_nonneg_right (sub_le_sub_right hhi (L:ℝ)) (abs_nonneg (τ:ℝ))
  nlinarith

/-- The returned data can be passed directly to the actual finite Taylor table. -/
def taylorPacket (L U τ : ℚ) (b K : ℕ) : TaylorLengthWeights.LengthPacket :=
  let d := produce L U τ b
  TaylorLengthWeights.produce d.p d.Q K

theorem taylorPacket_spec (L U τ : ℚ) (b K : ℕ)
    (hcheck : inputOK L U τ=true) :
    (taylorPacket L U τ b K).weights.length=K+3 ∧
      (taylorPacket L U τ b K).weights.sum=(taylorPacket L U τ b K).denominator ∧
      0<(taylorPacket L U τ b K).weights.sum := by
  have hd := checked_admissible L U τ b hcheck
  have hr := (TaylorLengthWeights.ratio_range _ _ hd.1 hd.2).2
  have hs := TaylorLengthWeights.produce_sum_eq_denominator
    (produce L U τ b).p (produce L U τ b).Q K hd.1 hr
  have hp := TaylorLengthWeights.denominator_pos
    (produce L U τ b).p (produce L U τ b).Q K hd.1
  refine ⟨TaylorLengthWeights.produce_length _ _ K,hs,?_⟩
  exact hs.symm ▸ hp

/-- Zero time gives an actual zero numerator for every finite endpoint packet. -/
theorem zero_time (L U : ℚ) (b : ℕ) :
    (produce L U 0 b).p=0 ∧ (produce L U 0 b).Q=2^b := by
  simp [produce,sample,quotientNumerator,denominator]

theorem precision_zero_denominator (L U τ : ℚ) : (produce L U τ 0).Q=1 := rfl

/-- At precision zero the sole admissible natural numerator is zero; the
one-sided error statement remains valid without a fake positive precision. -/
theorem precision_zero_numerator (L U τ : ℚ) (hcheck : inputOK L U τ=true) :
    (produce L U τ 0).p=0 := by
  have h := (checked_admissible L U τ 0 hcheck).2
  rw [precision_zero_denominator] at h
  omega

end QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeData
