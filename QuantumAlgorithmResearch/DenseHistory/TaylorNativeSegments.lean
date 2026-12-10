import QuantumAlgorithmResearch.DenseHistory.TaylorFinitePrecision
set_option backward.isDefEq.respectTransparency false
/-!
An actual finite rational segment-count producer. It takes floor(2*U*|T|)+1
by the existing Nat.div numerator producer, without a real ceil operation.
Only the already proved rational quotient bracket is consumed.

For nonnegative finite U the emitted count is positive and each actual
rational segment time meets U*|tau|<=1/2. Equal finite endpoints L=U make
the width check automatic at every precision. That finite check does not
certify U is the actual physical oracle normalization: a quantum consumer
still needs its own original corner and semantic enclosure assumptions.

This file adds no quantum consumer or bit-time cost theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorNativeSegments

/-- The only division is the existing natural numerator quotient at Q=1. -/
def count (U T : ℚ) : ℕ :=
  TaylorMagnitudeData.quotientNumerator (2*U*abs T) 1+1

def segmentTime (U T : ℚ) : ℚ := T/(count U T:ℚ)

/-- Total positivity also holds for inputs outside the nonnegative-U spec. -/
theorem count_pos (U T : ℚ) : 0<count U T := by
  unfold count
  omega

theorem count_rat_pos (U T : ℚ) : (0:ℚ)<(count U T:ℚ) := by
  exact_mod_cast count_pos U T

/-- The exact emitted count is bounded using the existing quotient bracket.
At an integer threshold the producer deliberately adds the extra segment. -/
theorem count_bounds (U T : ℚ) (hU : 0≤U) :
    2*U*abs T≤(count U T:ℚ) ∧ (count U T:ℚ)≤2*U*abs T+1 := by
  have hs : (0:ℚ)≤2*U*abs T :=
    mul_nonneg (mul_nonneg (by norm_num) hU) (abs_nonneg T)
  have hb := TaylorMagnitudeData.quotient_bracket (2*U*abs T) hs 1 (by decide)
  norm_num only [Nat.cast_one,div_one] at hb
  constructor
  · simpa only [count,Nat.cast_add,Nat.cast_one] using hb.2
  · dsimp only [count]
    push_cast
    linarith [hb.1]

theorem segment_cap (U T : ℚ) (hU : 0≤U) : U*abs (segmentTime U T)≤1/2 := by
  have hc := count_rat_pos U T
  have hlo := (count_bounds U T hU).1
  calc
    U*abs (segmentTime U T)=(U*abs T)/(count U T:ℚ) := by
      rw [segmentTime,abs_div,abs_of_pos hc,mul_div_assoc]
    _ ≤ 1/2 := (div_le_iff₀ hc).mpr (by linarith)

theorem segment_inputOK (U T : ℚ) (hU : 0≤U) :
    TaylorMagnitudeData.inputOK U U (segmentTime U T)=true :=
  (TaylorMagnitudeData.inputOK_iff U U (segmentTime U T)).mpr
    ⟨hU,le_rfl,segment_cap U T hU⟩

theorem equal_widthOK (U T : ℚ) (t : ℕ) :
    TaylorFinitePrecision.widthOK U U (segmentTime U T) t=true := by
  apply (TaylorFinitePrecision.widthOK_iff U U (segmentTime U T) t).mpr
  simp only [sub_self,zero_mul]
  positivity

/-- Every requested natural precision passes the actual finite check on the
actual emitted segment time when the supplied endpoints are equal. -/
theorem segment_finiteCheck (U T : ℚ) (hU : 0≤U) (t : ℕ) :
    TaylorFinitePrecision.finiteCheck U U (segmentTime U T) t=true :=
  (TaylorFinitePrecision.finiteCheck_iff U U (segmentTime U T) t).mpr
    ⟨segment_inputOK U T hU,equal_widthOK U T t⟩

theorem count_zero_time (U : ℚ) : count U 0=1 := by
  simp [count,TaylorMagnitudeData.quotientNumerator]

theorem count_zero_upper (T : ℚ) : count 0 T=1 := by
  simp [count,TaylorMagnitudeData.quotientNumerator]

end QuantumAlgorithmResearch.DenseHistory.TaylorNativeSegments
