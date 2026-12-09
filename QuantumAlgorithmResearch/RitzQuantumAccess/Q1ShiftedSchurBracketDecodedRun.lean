import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketDecoded
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Uncompiled temp candidate. Exact native iteration -> fixed actual native
keep function -> mathematical bracket run. The weight preservation theorem
prevents an implicit change of comparison function between iterations.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

theorem decoded_iterate (w b qe r : ℕ) (x : Reg (inputWidth w b)) :
    decodedBracket w b (Nat.iterate (result w b qe) r x)=
      NoisyBisectionMath.run
        (nativeKeep b qe (originalWeight w b x 0) (originalWeight w b x 1))
        r (decodedBracket w b x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply,ih]
    rw [result_originalWeight w b qe x 0,result_originalWeight w b qe x 1,
      decoded_result_step w b qe x]
    rfl

theorem decoded_loop (w b qe r : ℕ) (x : Reg (inputWidth w b)) :
    decodedBracket w b (loopValue w b qe r x)=
      NoisyBisectionMath.run
        (nativeKeep b qe (originalWeight w b x 0) (originalWeight w b x 1))
        r (decodedBracket w b x) := by
  rw [loopValue_iterate]
  exact decoded_iterate w b qe r x

theorem decoded_initialization (w b : ℕ) (hb : 1≤b) (x : Reg (weightInputWidth w)) :
    decodedBracket w b (initializedFrame w b x)=
      (⟨0,2^(b-1)⟩ : NoisyBisectionMath.Bracket) := by
  apply congrArg₂ NoisyBisectionMath.Bracket.mk
  · exact initialized_lower_value w b x
  · exact initialized_upper_value w b hb x

theorem decoded_search (w b qe r : ℕ) (hb : 1≤b) (x : Reg (weightInputWidth w)) :
    decodedBracket w b (searchValue w b qe r x)=
      NoisyBisectionMath.run
        (nativeKeep b qe (originalWeight w b (initializedFrame w b x) 0)
          (originalWeight w b (initializedFrame w b x) 1))
        r ⟨0,2^(b-1)⟩ := by
  rw [search_value,decoded_iterate,decoded_initialization w b hb x]

/-- Pure geometry: the mathematical update remains inside its old interval,
for ANY branch bit, including actual noisy/nonmonotone native samples. -/
theorem math_step_bounds (keep : ℕ→Bool) (s : NoisyBisectionMath.Bracket)
    (horder : s.lo ≤ s.hi) :
    s.lo ≤ (NoisyBisectionMath.step keep s).lo ∧
      (NoisyBisectionMath.step keep s).hi ≤ s.hi ∧
      (NoisyBisectionMath.step keep s).lo≤(NoisyBisectionMath.step keep s).hi := by
  have hm : s.lo ≤ NoisyBisectionMath.midpoint s ∧ NoisyBisectionMath.midpoint s ≤ s.hi := by
    unfold NoisyBisectionMath.midpoint
    omega
  unfold NoisyBisectionMath.step
  split_ifs <;> simp only <;> omega

theorem math_run_bounds (keep : ℕ→Bool) (r : ℕ) (s : NoisyBisectionMath.Bracket)
    (horder : s.lo ≤ s.hi) :
    s.lo ≤ (NoisyBisectionMath.run keep r s).lo ∧
      (NoisyBisectionMath.run keep r s).hi ≤ s.hi ∧
      (NoisyBisectionMath.run keep r s).lo≤(NoisyBisectionMath.run keep r s).hi := by
  induction r generalizing s with
  | zero => exact ⟨le_rfl,le_rfl,horder⟩
  | succ r ih =>
    have hs := math_step_bounds keep s horder
    have hr := ih (NoisyBisectionMath.step keep s) hs.2.2
    exact ⟨hs.1.trans hr.1,hr.2.1.trans hs.2.1,hr.2.2⟩

/-- Actual decoded search is always an ordered subinterval of [0,2^(b-1)].
No cosine-range, probability or correctly-supplied-comparison premise occurs. -/
theorem search_decoded_bounds (w b qe r : ℕ) (hb : 1≤b) (x : Reg (weightInputWidth w)) :
    let s := decodedBracket w b (searchValue w b qe r x)
    s.lo ≤ s.hi ∧ s.hi ≤ 2^(b-1) := by
  dsimp only
  rw [decoded_search w b qe r hb x]
  have h := math_run_bounds
    (nativeKeep b qe (originalWeight w b (initializedFrame w b x) 0)
      (originalWeight w b (initializedFrame w b x) 1))
    r (⟨0,2^(b-1)⟩ : NoisyBisectionMath.Bracket) (by simp)
  exact ⟨h.2.2,h.2.1⟩

/-- General actual integer width reduction; the only initial-width premise
is a static arithmetic relation among b,r,H, not a produced value promise. -/
theorem search_decoded_width (w b qe r H : ℕ) (hb : 1≤b)
    (hwidth : 2^(b-1)≤2^r*H) (x : Reg (weightInputWidth w)) :
    let s := decodedBracket w b (searchValue w b qe r x)
    s.hi-s.lo≤H := by
  dsimp only
  rw [decoded_search w b qe r hb x]
  apply NoisyBisectionMath.run_width _ r H ⟨0,2^(b-1)⟩ (by simp)
  simpa using hwidth

theorem search_decoded_adjacent (w b qe : ℕ) (hb : 1≤b) (x : Reg (weightInputWidth w)) :
    let s := decodedBracket w b (searchValue w b qe (b-1) x)
    s.hi-s.lo≤1 := by
  apply search_decoded_width w b qe (b-1) 1 hb
  simp

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
