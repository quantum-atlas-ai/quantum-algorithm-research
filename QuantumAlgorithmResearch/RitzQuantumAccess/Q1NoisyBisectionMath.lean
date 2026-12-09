import Lean.Elab.Tactic.Omega
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! Reusable mathematics only, not a native root circuit.
The abstract branch bit is instantiated only after actual single-step source
readback and its actual cosine-square error are proved. The autonomous run
below is the same mathematical iteration as the prototype, but that equivalence
is a separate elementary consumer. No free comparison oracle is claimed.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.NoisyBisectionMath
set_option autoImplicit false

structure Bracket where
  lo : ℕ
  hi : ℕ

def midpoint (s : Bracket) : ℕ := (s.lo+s.hi)/2

def step (keep : ℕ→Bool) (s : Bracket) : Bracket :=
  if keep (midpoint s) then ⟨midpoint s,s.hi⟩ else ⟨s.lo,midpoint s⟩

def run (keep : ℕ→Bool) : ℕ→Bracket→Bracket
  | 0,s => s
  | r+1,s => run keep r (step keep s)

/-- Both possible new integer widths are at most H when the old width is
at most 2H. Floor midpoint and its final carry are part of this arithmetic. -/
theorem midpoint_halves (s : Bracket) (H : ℕ)
    (horder : s.lo≤s.hi) (hwidth : s.hi-s.lo≤2*H) :
    s.lo≤midpoint s ∧ midpoint s≤s.hi ∧
      midpoint s-s.lo≤H ∧ s.hi-midpoint s≤H := by
  unfold midpoint
  omega

theorem step_order (keep : ℕ→Bool) (s : Bracket) (horder : s.lo≤s.hi) :
    (step keep s).lo≤(step keep s).hi := by
  have hm : s.lo≤midpoint s ∧ midpoint s≤s.hi := by unfold midpoint; omega
  unfold step
  split_ifs <;> simp only <;> omega

theorem step_width (keep : ℕ→Bool) (s : Bracket) (H : ℕ)
    (horder : s.lo≤s.hi) (hwidth : s.hi-s.lo≤2*H) :
    (step keep s).hi-(step keep s).lo≤H := by
  have hm := midpoint_halves s H horder hwidth
  unfold step
  split_ifs <;> simp only <;> omega

/-- No property at all of the branch function is needed for integer width
reduction. This supports noisy and nonmonotone approximate cosine values. -/
theorem run_width (keep : ℕ→Bool) (r H : ℕ) (s : Bracket)
    (horder : s.lo≤s.hi) (hwidth : s.hi-s.lo≤2^r*H) :
    (run keep r s).hi-(run keep r s).lo≤H := by
  induction r generalizing s with
  | zero => simpa [run] using hwidth
  | succ r ih =>
      have hw : s.hi-s.lo≤2*(2^r*H) := by
        simpa only [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hwidth
      exact ih (step keep s) (step_order keep s horder)
        (step_width keep s (2^r*H) horder hw)

/-- The physical initial interval [0,2^b/2] is adjacent after b-1 rounds,
including the b=1 boundary where zero rounds already suffice. -/
theorem initial_adjacent_after_b_sub_one (keep : ℕ→Bool) (b : ℕ) (hb : 1≤b) :
    let s : Bracket := ⟨0,2^b/2⟩
    (run keep (b-1) s).hi-(run keep (b-1) s).lo≤1 := by
  have hpow : 2^b/2=2^(b-1) := by
    have hp : 2^b=2^(b-1)*2 := by
      rw [←pow_succ]
      congr 1
      omega
    rw [hp]
    omega
  apply run_width keep (b-1) 1 ⟨0,2^b/2⟩ (by simp)
  simp [hpow]

/-- A bounded sample error suffices for both endpoint updates. No monotonicity
of approximate samples is required. Equality belongs to the keep branch. -/
theorem noisy_sample_branches (p exact approx eta : ℝ)
    (herr : |approx-exact|≤eta) :
    (p≤approx → p-eta≤exact) ∧ (approx<p → exact≤p+eta) := by
  have h := abs_le.mp herr
  constructor <;> intro hp <;> linarith

/-- The endpoint invariant propagates even when the sample branches are
nonmonotone. The hypotheses are intentionally abstract mathematical helpers;
actual native readback must discharge them, rather than export them as promises. -/
theorem step_invariant (keep : ℕ→Bool) (f : ℕ→ℝ) (p eta : ℝ)
    (htrue : ∀ j, keep j=true → p-eta≤f j)
    (hfalse : ∀ j, keep j=false → f j≤p+eta)
    (s : Bracket) (hlo : p-eta≤f s.lo) (hhi : f s.hi≤p+eta) :
    p-eta≤f (step keep s).lo ∧ f (step keep s).hi≤p+eta := by
  cases hm : keep (midpoint s) with
  | false =>
      simpa [step,hm] using And.intro hlo (hfalse (midpoint s) hm)
  | true =>
      simpa [step,hm] using And.intro (htrue (midpoint s) hm) hhi

/-- The same invariant for any fixed static unrolling length. No monotonicity
of the approximation or exact function is assumed. -/
theorem run_invariant (keep : ℕ→Bool) (f : ℕ→ℝ) (p eta : ℝ)
    (htrue : ∀ j, keep j=true → p-eta≤f j)
    (hfalse : ∀ j, keep j=false → f j≤p+eta)
    (r : ℕ) (s : Bracket) (hlo : p-eta≤f s.lo) (hhi : f s.hi≤p+eta) :
    p-eta≤f (run keep r s).lo ∧ f (run keep r s).hi≤p+eta := by
  induction r generalizing s with
  | zero => exact ⟨hlo,hhi⟩
  | succ r ih =>
      have hs := step_invariant keep f p eta htrue hfalse s hlo hhi
      exact ih (step keep s) hs.1 hs.2

/-- Once the endpoints are adjacent, only the true function's local increment
bound is needed. Its global monotonicity is not needed for this estimate. -/
theorem final_endpoint_error (p flo fhi eta edge : ℝ)
    (_heta : 0≤eta) (hedge : 0≤edge)
    (hlo : p-eta≤flo) (hhi : fhi≤p+eta) (hnear : |flo-fhi|≤edge) :
    |flo-p|≤eta+edge := by
  have h := abs_le.mp hnear
  apply abs_le.mpr
  constructor <;> linarith

/-- With eps=(13/4)*2^-q, q=b=2P+6 and pi<4, the scalar probability error
is strictly below (21/128)*2^(-2P). This statement isolates only arithmetic. -/
theorem dyadic_error_constant (P : ℕ) (piValue : ℝ) (hpi : piValue<4) :
    2*((13/4:ℝ)/(2:ℝ)^(2*P+6))+piValue/(2:ℝ)^(2*P+6) <
      (21/128:ℝ)/(2:ℝ)^(2*P) := by
  have hd : (0:ℝ)<(2:ℝ)^(2*P+6) := by positivity
  have hnum : 2*(13/4:ℝ)+piValue<21/2 := by linarith
  have hh := (div_lt_div_iff_of_pos_right hd).mpr hnum
  convert hh using 1 <;> simp only [pow_add] <;> norm_num <;> ring

end QuantumAlgorithmResearch.RitzQuantumAccess.NoisyBisectionMath
