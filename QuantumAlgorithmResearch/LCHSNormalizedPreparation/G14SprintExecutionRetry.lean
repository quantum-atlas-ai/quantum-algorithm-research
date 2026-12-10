module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionState
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionWord
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Measured capped execution of a resettable word sampler -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators ComplexOrder

/-- One of the equally likely records produced by `bits` independent fair bits. -/
abbrev CoinRecord (bits : ℕ) := Fin (2 ^ bits)

/-- The mass of one exact fair-bit record, including mass one at width zero. -/
def coinWeight (bits : ℕ) : ℝ := (2 ^ bits : ℝ)⁻¹

/-- All fair-bit records have nonnegative mass. -/
theorem coinWeight_nonneg (bits : ℕ) : 0 ≤ coinWeight bits := by
  unfold coinWeight
  positivity

/-- Summing the masses of the actual finite bit records gives one. -/
theorem coinWeight_total (bits : ℕ) : (∑ _j : CoinRecord bits, coinWeight bits) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, coinWeight]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
variable {q bits : ℕ}

/-- The post-word state on the specified flag/data partition. The source is physically zero. -/
def shotState (layout : A × I ≃ Reg q) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (j : CoinRecord bits) : QState (A × I) :=
  relabelState layout.symm (executeWord (dataOracle layout U) (words j) (Ket (ZeroStr q)))

/-- Every sampled physical word preserves the total mass for an arbitrary legal oracle. -/
theorem shotState_normalized (layout : A × I ≃ Reg q) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (j : CoinRecord bits)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hwords : ∀ j op, op ∈ words j → opcodeLegal op) :
    Normalized (shotState layout U words j) :=
  normalized_relabelState layout.symm
    (executeWord_normalized _ (dataOracle_unitary layout U hU) _ (hwords j) (normalized_ket _))

/-- Select the coherent accepted data rail of the actual post-word state. -/
def shotAccepted (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (j : CoinRecord bits) : QState I :=
  flagVector flag (shotState layout U words j)

/-- The weight of the recorded rejected basis outcome after a flag measurement. -/
def rejectedWeight (flag : A) (ψ : QState (A × I)) (z : A × I) : ℝ :=
  if z.1 = flag then 0 else BornProb ψ z

omit [DecidableEq I] in
/-- The accepted flag and all fine rejection outcomes exhaust the same Born distribution. -/
theorem measured_partition (flag : A) (ψ : QState (A × I)) (h : Normalized ψ) :
    acceptedMass (flagVector flag ψ) + ∑ z, rejectedWeight flag ψ z = 1 := by
  rw [acceptedMass_flagVector]
  simp only [MeasureProb, flagEvent, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [← bornProb_sum_eq_one h]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1 = flag <;> simp [rejectedWeight, hz]

omit [Fintype A] [Fintype I] [DecidableEq I] in
/-- A rejected fine outcome leaves a basis state whose paid recovery precedes the next word. -/
theorem recovered_next_shot (layout : A × I ≃ Reg q) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (j : CoinRecord bits) (z : A × I) :
    relabelState layout.symm
        (executeWord (dataOracle layout U)
          (recoveryWord (List.finRange q) (layout z) ++ words j) (Ket (layout z))) =
      shotState layout U words j := by
  rw [executeWord_append, recoveryWord_zero]
  rfl

/-- The single-shot success probability is the fair average of actual accepted Born masses. -/
def shotSuccessMass (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) : ℝ :=
  ∑ j, coinWeight bits * acceptedMass (shotAccepted layout flag U words j)

/-- Average only the branches whose measured flag rejected. -/
def shotRejectMass (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) : ℝ :=
  ∑ j, coinWeight bits * ∑ z, rejectedWeight flag (shotState layout U words j) z

/-- Accumulate unnormalized accepted states before conditioning or averaging over retries. -/
def shotOperator (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) : Matrix I I ℂ :=
  ∑ j, (coinWeight bits : ℂ) • outerProduct (shotAccepted layout flag U words j)

omit [Fintype A] [Fintype I] [DecidableEq I] in
/-- Every fine reject branch has nonnegative Born weight. -/
theorem rejectedWeight_nonneg (flag : A) (ψ : QState (A × I)) (z : A × I) :
    0 ≤ rejectedWeight flag ψ z := by
  unfold rejectedWeight
  split <;> first | exact le_rfl | exact bornProb_nonneg _ _

omit [DecidableEq I] in
/-- An actual rejected trial has nonnegative probability. -/
theorem shotRejectMass_nonneg (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) : 0 ≤ shotRejectMass layout flag U words :=
  Finset.sum_nonneg fun j _ => mul_nonneg (coinWeight_nonneg bits)
    (Finset.sum_nonneg fun z _ => rejectedWeight_nonneg flag (shotState layout U words j) z)

/-- One shot has total probability one, including its fair-bit choices. -/
theorem shotMass_total (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hwords : ∀ j op, op ∈ words j → opcodeLegal op) :
    shotSuccessMass layout flag U words + shotRejectMass layout flag U words = 1 := by
  rw [shotSuccessMass, shotRejectMass, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, shotAccepted, fun j => measured_partition flag (shotState layout U words j)
    (shotState_normalized layout U words j hU hwords), mul_one]
  exact coinWeight_total bits

omit [Fintype A] [DecidableEq I] in
/-- The actual accepted subdensity is positive semidefinite and has trace equal to success mass. -/
theorem shotOperator_trace (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) :
    (shotOperator layout flag U words).PosSemidef ∧
      Matrix.trace (shotOperator layout flag U words) = (shotSuccessMass layout flag U words : ℂ) := by
  constructor
  · apply Matrix.posSemidef_sum
    intro j _
    exact Matrix.PosSemidef.smul (outerProduct_posSemidef _)
      (RCLike.ofReal_nonneg.mpr (coinWeight_nonneg bits))
  · simp only [shotOperator, shotSuccessMass, Matrix.trace_sum, Matrix.trace_smul,
      trace_outerProduct_eq_acceptedMass, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Marginals of a measured capped run, with the accepted operator left unnormalized. -/
structure RetryOutput (I : Type*) where
  accepted : Matrix I I ℂ
  success : ℝ
  failure : ℝ

/-- A capped run either returns on the current acceptance or enters a fresh recovered shot.
The subordinate run is weighted by the sum of all rejected measurement histories. -/
def cappedRun (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) : ℕ → RetryOutput I
  | 0 => ⟨0, 0, 1⟩
  | cap + 1 =>
    let next := cappedRun layout flag U words cap
    let f := shotRejectMass layout flag U words
    ⟨shotOperator layout flag U words + (f : ℂ) • next.accepted,
      shotSuccessMass layout flag U words + f * next.success, f * next.failure⟩

omit [DecidableEq I] in
/-- A zero cap returns failure without generating a shot or an accepted operator. -/
theorem cappedRun_zero (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) :
    cappedRun layout flag U words 0 = ⟨0, 0, 1⟩ := rfl

omit [DecidableEq I] in
/-- The measured controller fails exactly when every visited shot rejects. -/
theorem cappedRun_failure (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (cap : ℕ) :
    (cappedRun layout flag U words cap).failure = shotRejectMass layout flag U words ^ cap := by
  induction cap with
  | zero => simp [cappedRun]
  | succ cap ih =>
    simpa only [cappedRun, pow_succ'] using
      (congrArg (shotRejectMass layout flag U words * ·) ih)

/-- The same measured run supplies both the finite failure tail and the accepted subdensity. -/
theorem cappedRun_laws (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hwords : ∀ j op, op ∈ words j → opcodeLegal op) (cap : ℕ) :
    let out := cappedRun layout flag U words cap
    out.success + out.failure = 1 ∧ out.accepted.PosSemidef ∧
      Matrix.trace out.accepted = (out.success : ℂ) := by
  induction cap with
  | zero => simp [cappedRun, Matrix.PosSemidef.zero]
  | succ cap ih =>
    dsimp only at ih ⊢
    let f := shotRejectMass layout flag U words
    let p := shotSuccessMass layout flag U words
    let A₀ := shotOperator layout flag U words
    let next := cappedRun layout flag U words cap
    have h₁ : p + f = 1 := shotMass_total layout flag U words hU hwords
    have h₂ : A₀.PosSemidef ∧ Matrix.trace A₀ = (p : ℂ) := shotOperator_trace layout flag U words
    have hf : 0 ≤ (f : ℂ) := RCLike.ofReal_nonneg.mpr (shotRejectMass_nonneg layout flag U words)
    change (p + f * next.success) + f * next.failure = 1 ∧
      (A₀ + (f : ℂ) • next.accepted).PosSemidef ∧
      Matrix.trace (A₀ + (f : ℂ) • next.accepted) = ((p + f * next.success : ℝ) : ℂ)
    refine ⟨?_, h₂.1.add (Matrix.PosSemidef.smul ih.2.1 hf), ?_⟩
    · calc
        p + f * next.success + f * next.failure = p + f * (next.success + next.failure) := by ring
        _ = 1 := by rw [ih.1, mul_one, h₁]
    · rw [Matrix.trace_add, Matrix.trace_smul, h₂.2, ih.2.2, Complex.ofReal_add,
        Complex.ofReal_mul, smul_eq_mul]

/-- The finite compiled-trial rate of one sixteenth suffices for this deterministic cap. -/
theorem cappedRun_success_bound (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hwords : ∀ j op, op ∈ words j → opcodeLegal op)
    (hp : (1 / 16 : ℝ) ≤ shotSuccessMass layout flag U words)
    (precision : ℕ) {ζ : ℝ} (hζ : (1 / 2 : ℝ) ^ precision ≤ ζ) :
    1 - ζ ≤ (cappedRun layout flag U words (16 * precision)).success := by
  have hf := shotRejectMass_nonneg layout flag U words
  have hpf := shotMass_total layout flag U words hU hwords
  have hle : shotRejectMass layout flag U words ≤ (15 / 16 : ℝ) := by linarith
  have hh : shotRejectMass layout flag U words ^ 16 ≤ (1 / 2 : ℝ) :=
    (pow_le_pow_left₀ hf hle _).trans (by norm_num)
  have ht := (cappedRun_laws layout flag U words hU hwords (16 * precision)).1
  have htail : (cappedRun layout flag U words (16 * precision)).failure ≤ ζ := by
    rw [cappedRun_failure, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hf _) hh _).trans hζ
  linarith

/-- The sum of the measured reach probabilities bounds the expected number of visits by sixteen. -/
theorem cappedRun_expected_visits_le (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hwords : ∀ j op, op ∈ words j → opcodeLegal op)
    (hp : (1 / 16 : ℝ) ≤ shotSuccessMass layout flag U words) (cap : ℕ) :
    (∑ k ∈ Finset.range cap, (cappedRun layout flag U words k).failure) ≤ 16 := by
  let f := shotRejectMass layout flag U words
  have hf : 0 ≤ f := shotRejectMass_nonneg layout flag U words
  have htotal := shotMass_total layout flag U words hU hwords
  have hle : f ≤ (15 / 16 : ℝ) := by dsimp only [f]; linarith
  simp_rw [cappedRun_failure]
  change (∑ k ∈ Finset.range cap, f ^ k) ≤ 16
  induction cap with
  | zero => simp
  | succ cap ih =>
    have he : (∑ k ∈ Finset.range (cap + 1), f ^ k) =
        1 + f * ∑ k ∈ Finset.range cap, f ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      rw [Finset.sum_congr rfl (fun k _ => (pow_succ' f k).symm), add_comm]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left ih hf
    linarith

/-- Compute the binary failure precision from the inverse tolerance itself. -/
def rationalFailurePrecision (ζ : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (1 / ζ))

/-- The inverse-tolerance precision suffices for every positive rational failure parameter. -/
theorem rationalFailurePrecision_bound (ζ : ℚ) (hζ : 0 < ζ) :
    (1 / 2 : ℝ) ^ rationalFailurePrecision ζ ≤ (ζ : ℝ) := by
  have hd : Nat.ceil (1 / ζ) ≤ 2 ^ rationalFailurePrecision ζ :=
    Nat.le_pow_clog (by decide) _
  have hq : 1 / ζ ≤ (2 : ℚ) ^ rationalFailurePrecision ζ :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hr : 1 / (ζ : ℝ) ≤ 2 ^ rationalFailurePrecision ζ := by exact_mod_cast hq
  have hp : 0 < (ζ : ℝ) := by exact_mod_cast hζ
  rw [div_pow, one_pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ rationalFailurePrecision ζ)]
  simpa only [mul_comm] using (div_le_iff₀ hp).mp hr

/-- The chosen precision stays within one dyadic step of the reciprocal failure tolerance. -/
theorem rationalFailurePrecision_upper (ζ : ℚ) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    (2 : ℚ) ^ rationalFailurePrecision ζ < 2 / ζ := by
  let b := rationalFailurePrecision ζ
  have hinv : 1 < 1 / ζ := (lt_div_iff₀ hζ).mpr (by simpa using hζ₁)
  have hceil : 1 < Nat.ceil (1 / ζ) := Nat.lt_ceil.mpr hinv
  have hb : 0 < b := Nat.clog_pos (by decide) hceil
  have hpred : (2 : ℕ) ^ b.pred < Nat.ceil (1 / ζ) :=
    Nat.pow_pred_clog_lt_self (by decide) hceil
  have hpredQ : (2 : ℚ) ^ b.pred < 1 / ζ := by
    exact_mod_cast Nat.lt_ceil.mp hpred
  calc
    (2 : ℚ) ^ b = (2 : ℚ) ^ (b.pred + 1) :=
      congrArg (fun n : ℕ => (2 : ℚ) ^ n) (Nat.succ_pred_eq_of_pos hb).symm
    _ = (2 : ℚ) ^ b.pred * 2 := pow_succ _ _
    _ < (1 / ζ) * 2 := mul_lt_mul_of_pos_right hpredQ (by norm_num)
    _ = 2 / ζ := by ring

omit [DecidableEq I] in
/-- The trace norm of a finite matrix sum is bounded by the sum of the trace norms. -/
private theorem traceNorm_finset_sum_le {J : Type*} (s : Finset J)
    (M : J → Matrix I I ℂ) : Matrix.traceNorm (∑ j ∈ s, M j) ≤ ∑ j ∈ s, Matrix.traceNorm (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

omit [Fintype A] [DecidableEq I] in
/-- Averaging the actual returned pure branches preserves their common mass-relative bound. -/
theorem shotOperator_defect (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (ρ : Matrix I I ℂ) (ε : ℝ)
    (h : ∀ j, let v := shotAccepted layout flag U words j
      Matrix.traceNorm (outerProduct v - (acceptedMass v : ℂ) • ρ) ≤ acceptedMass v * ε) :
    Matrix.traceNorm (shotOperator layout flag U words -
      (shotSuccessMass layout flag U words : ℂ) • ρ) ≤ shotSuccessMass layout flag U words * ε := by
  let v := shotAccepted layout flag U words
  let w := coinWeight bits
  have hsum : shotOperator layout flag U words - (shotSuccessMass layout flag U words : ℂ) • ρ =
      ∑ j : CoinRecord bits, (w : ℂ) • (outerProduct (v j) - (acceptedMass (v j) : ℂ) • ρ) := by
    unfold shotOperator shotSuccessMass
    simp only [v, w, Complex.ofReal_sum, Finset.sum_smul, Complex.ofReal_mul, smul_sub,
      Finset.sum_sub_distrib, smul_smul]
  rw [hsum, shotSuccessMass, Finset.sum_mul]
  refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (coinWeight_nonneg bits), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j) (coinWeight_nonneg bits)

omit [DecidableEq I] in
/-- The weighted sum across bounded retries preserves an error bound on the averaged accepted
operator, including when some individually sampled flags have zero or very small Born mass. -/
theorem cappedRun_defect_of_shot (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (ρ : Matrix I I ℂ) (ε : ℝ)
    (h₀ : Matrix.traceNorm (shotOperator layout flag U words -
      (shotSuccessMass layout flag U words : ℂ) • ρ) ≤ shotSuccessMass layout flag U words * ε)
    (cap : ℕ) :
    let out := cappedRun layout flag U words cap
    Matrix.traceNorm (out.accepted - (out.success : ℂ) • ρ) ≤ out.success * ε := by
  let f := shotRejectMass layout flag U words
  let p := shotSuccessMass layout flag U words
  let M := shotOperator layout flag U words
  have hf : 0 ≤ f := shotRejectMass_nonneg layout flag U words
  induction cap with
  | zero => simp [cappedRun, Matrix.traceNorm_zero]
  | succ cap ih =>
    let next := cappedRun layout flag U words cap
    change Matrix.traceNorm (next.accepted - (next.success : ℂ) • ρ) ≤ next.success * ε at ih
    change Matrix.traceNorm (M + (f : ℂ) • next.accepted -
      ((p + f * next.success : ℝ) : ℂ) • ρ) ≤ (p + f * next.success) * ε
    have heq : M + (f : ℂ) • next.accepted - ((p + f * next.success : ℝ) : ℂ) • ρ =
        (M - (p : ℂ) • ρ) + (f : ℂ) • (next.accepted - (next.success : ℂ) • ρ) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, add_smul, smul_sub, smul_smul]
      abel
    rw [heq]
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hf, add_mul, mul_assoc]
    exact add_le_add h₀ (mul_le_mul_of_nonneg_left ih hf)

omit [DecidableEq I] in
/-- Per-branch defects give the same conditional bound on the entire bounded retry. -/
theorem cappedRun_defect (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (ρ : Matrix I I ℂ) (ε : ℝ)
    (h : ∀ j, let v := shotAccepted layout flag U words j
      Matrix.traceNorm (outerProduct v - (acceptedMass v : ℂ) • ρ) ≤ acceptedMass v * ε)
    (cap : ℕ) :
    let out := cappedRun layout flag U words cap
    Matrix.traceNorm (out.accepted - (out.success : ℂ) • ρ) ≤ out.success * ε :=
  cappedRun_defect_of_shot layout flag U words ρ ε (shotOperator_defect layout flag U words ρ ε h) cap

/-- A positive-success physical run returns a density operator with the claimed trace-norm error. -/
theorem cappedRun_conditional (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hwords : ∀ j op, op ∈ words j → opcodeLegal op) (ρ : Matrix I I ℂ) (ε : ℝ)
    (h : ∀ j, let v := shotAccepted layout flag U words j
      Matrix.traceNorm (outerProduct v - (acceptedMass v : ℂ) • ρ) ≤ acceptedMass v * ε)
    (cap : ℕ) (hp : 0 < (cappedRun layout flag U words cap).success) :
    let out := cappedRun layout flag U words cap
    let density := conditionedDensity out.success out.accepted
    density.PosSemidef ∧ Matrix.trace density = 1 ∧ Matrix.traceNorm (density - ρ) ≤ ε := by
  obtain ⟨_, hM, htrace⟩ := cappedRun_laws layout flag U words hU hwords cap
  obtain ⟨hpos, hone⟩ := conditionedDensity_is_density hp hM htrace
  exact ⟨hpos, hone, conditionedDensity_of_relative_defect hp
    (cappedRun_defect layout flag U words ρ ε h cap)⟩

omit [Fintype A] in
/-- A bound on the averaged implemented-vs-ideal raw operator gives both the compiled success
floor and the required mass-relative defect. The trace fixes the ideal success mass. -/
theorem shotOperator_ideal_transport (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (ideal ρ : Matrix I I ℂ) (pIdeal ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hρ : Matrix.traceNorm ρ = 1)
    (hp : (1 / 8 : ℝ) ≤ pIdeal) (hidealTrace : Matrix.trace ideal = (pIdeal : ℂ))
    (hideal : Matrix.traceNorm (ideal - (pIdeal : ℂ) • ρ) ≤ pIdeal * (ε / 2))
    (hword : Matrix.traceNorm (shotOperator layout flag U words - ideal) ≤ ε / 128) :
    let p := shotSuccessMass layout flag U words
    (1 / 16 : ℝ) ≤ p ∧ Matrix.traceNorm (shotOperator layout flag U words - (p : ℂ) • ρ) ≤ p * ε := by
  let M := shotOperator layout flag U words
  let p := shotSuccessMass layout flag U words
  change (1 / 16 : ℝ) ≤ p ∧ Matrix.traceNorm (M - (p : ℂ) • ρ) ≤ p * ε
  have htrace : Matrix.trace M = (p : ℂ) := (shotOperator_trace layout flag U words).2
  have hmass := Matrix.abs_trace_le_traceNorm (M - ideal)
  rw [Matrix.trace_sub, htrace, hidealTrace, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hmass
  have hdelta : |p - pIdeal| ≤ ε / 128 := hmass.trans hword
  have hd₁ := (abs_le.mp hdelta).1
  have hd₂ := (abs_le.mp hdelta).2
  have hfloor : (1 / 16 : ℝ) ≤ p := by linarith
  have hs : Matrix.traceNorm (((pIdeal - p : ℝ) : ℂ) • ρ) ≤ ε / 128 := by
    rw [Matrix.traceNorm_smul, hρ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hdelta
  have heq : M - (p : ℂ) • ρ =
      ((M - ideal) + (ideal - (pIdeal : ℂ) • ρ)) + ((pIdeal - p : ℝ) : ℂ) • ρ := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  refine ⟨hfloor, ?_⟩
  rw [heq]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  refine (add_le_add ((Matrix.traceNorm_add_le _ _).trans (add_le_add hword hideal)) hs).trans ?_
  have hpi : pIdeal * (ε / 2) ≤ (p + ε / 128) * (ε / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb₀ := mul_le_mul_of_nonneg_right hfloor hε₀.le
  have hb₁ := mul_le_mul_of_nonneg_left hε₁ hε₀.le
  nlinarith

/-- At the rational cap, the implemented run has success at least `1 - ζ` and conditional
trace-norm error at most `ε`, from the raw averaged ideal comparison of that very word sampler. -/
theorem cappedRun_from_ideal (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hwords : ∀ j op, op ∈ words j → opcodeLegal op)
    (ideal ρ : Matrix I I ℂ) (pIdeal ε : ℝ) (ζ : ℚ)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hρ : Matrix.traceNorm ρ = 1)
    (hp : (1 / 8 : ℝ) ≤ pIdeal) (hidealTrace : Matrix.trace ideal = (pIdeal : ℂ))
    (hideal : Matrix.traceNorm (ideal - (pIdeal : ℂ) • ρ) ≤ pIdeal * (ε / 2))
    (hword : Matrix.traceNorm (shotOperator layout flag U words - ideal) ≤ ε / 128) :
    let out := cappedRun layout flag U words (16 * rationalFailurePrecision ζ)
    let density := conditionedDensity out.success out.accepted
    1 - (ζ : ℝ) ≤ out.success ∧ density.PosSemidef ∧ Matrix.trace density = 1 ∧
      Matrix.traceNorm (density - ρ) ≤ ε := by
  obtain ⟨hp', herr⟩ := shotOperator_ideal_transport layout flag U words ideal ρ pIdeal ε
    hε₀ hε₁ hρ hp hidealTrace hideal hword
  let cap := 16 * rationalFailurePrecision ζ
  let out := cappedRun layout flag U words cap
  have hs : 1 - (ζ : ℝ) ≤ out.success := cappedRun_success_bound layout flag U words hU hwords
    hp' (rationalFailurePrecision ζ) (rationalFailurePrecision_bound ζ hζ₀)
  have hspos : 0 < out.success := (sub_pos.mpr (by exact_mod_cast hζ₁)).trans_le hs
  obtain ⟨_, hm, ht⟩ := cappedRun_laws layout flag U words hU hwords cap
  obtain ⟨hpos, htr⟩ := conditionedDensity_is_density hspos hm ht
  exact ⟨hs, hpos, htr, conditionedDensity_of_relative_defect hspos
    (cappedRun_defect_of_shot layout flag U words ρ ε herr cap)⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
