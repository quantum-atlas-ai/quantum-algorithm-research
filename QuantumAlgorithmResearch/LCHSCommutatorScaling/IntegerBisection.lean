import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisectionModel
import Mathlib.Tactic
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Correctness and operand bounds of the shared integer bisection kernels.
The trace measures integer payload calls, including comparisons; it is not
a claim about primitive bit time or the uncharged parameter-selection front end. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

private theorem bisection_invariant (N : ℤ) (D k : ℕ) :
    let z := integerDyadicBisection N D k
    z.scale = (2 : ℤ)^k ∧ 0 ≤ z.low ∧ z.high = z.low + 1 ∧ z.high ≤ z.scale := by
  induction k with
  | zero => norm_num [integerDyadicBisection]
  | succ k ih =>
      dsimp only at ih
      rcases ih with ⟨hs, hl, hh, hu⟩
      simp only [integerDyadicBisection, IntegerDyadicCall.value, pow_succ]
      split_ifs <;> simp_all <;> omega

private theorem bisection_calls (N : ℤ) (D k : ℕ) :
    (integerDyadicBisection N D k).calls.length = 9*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [integerDyadicBisection, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega

private theorem midpoint_test (N x s : ℤ) (D : ℕ) (hs : 0 < s) (hD : 0 < D) :
    (((x + x + 1 : ℤ) : ℚ) / ((s+s : ℤ) : ℚ)) *
        (((x + x + 1 : ℤ) : ℚ) / ((s+s : ℤ) : ℚ)) ≤ (N : ℚ) / D ↔
      (x+x+1)*(x+x+1)*(D : ℤ) ≤ N*((s+s)*(s+s)) := by
  have hsQ : (0 : ℚ) < ((s+s : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 < s+s)
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hsQ hsQ) hDQ]
  exact_mod_cast (Iff.rfl :
    (x+x+1)*(x+x+1)*(D : ℤ) ≤ N*((s+s)*(s+s)) ↔
    (x+x+1)*(x+x+1)*(D : ℤ) ≤ N*((s+s)*(s+s)))

private theorem bisection_endpoints (N : ℤ) (D k : ℕ) (hD : 0 < D) :
    let z := integerDyadicBisection N D k
    (z.low : ℚ) / z.scale = (rationalSqrtBracket ((N : ℚ)/D) k).1 ∧
    (z.high : ℚ) / z.scale = (rationalSqrtBracket ((N : ℚ)/D) k).2.1 := by
  induction k with
  | zero => norm_num [integerDyadicBisection, rationalSqrtBracket]
  | succ k ih =>
      let z := integerDyadicBisection N D k
      have hz := bisection_invariant N D k
      change (z.low : ℚ)/z.scale = (rationalSqrtBracket ((N : ℚ)/D) k).1 ∧
        (z.high : ℚ)/z.scale = (rationalSqrtBracket ((N : ℚ)/D) k).2.1 at ih
      change z.scale = (2 : ℤ)^k ∧ 0 ≤ z.low ∧ z.high = z.low+1 ∧ z.high ≤ z.scale at hz
      have hs : 0 < z.scale := by
        change 0 < (integerDyadicBisection N D k).scale
        rw [hz.1]
        positivity
      have hsQ : (z.scale : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
      have hmid : ((rationalSqrtBracket ((N : ℚ)/D) k).1 +
          (rationalSqrtBracket ((N : ℚ)/D) k).2.1)/2 =
          ((z.low+z.low+1 : ℤ) : ℚ) / ((z.scale+z.scale : ℤ) : ℚ) := by
        rw [← ih.1, ← ih.2, hz.2.2.1]
        push_cast
        change ((z.low : ℚ)/z.scale + ((z.low : ℚ)+1)/z.scale)/2 = _
        field_simp
        <;> ring
      have ht := midpoint_test N z.low z.scale D hs hD
      have hsc : (integerDyadicBisection N D (k+1)).scale = z.scale+z.scale := rfl
      by_cases h : (z.low+z.low+1)*(z.low+z.low+1)*(D : ℤ) ≤
          N*((z.scale+z.scale)*(z.scale+z.scale))
      · have hrat := ht.mpr h
        have hl : (integerDyadicBisection N D (k+1)).low = z.low+z.low+1 := by
          change (if (if (z.low+z.low+1)*(z.low+z.low+1)*(D : ℤ) ≤
            N*((z.scale+z.scale)*(z.scale+z.scale)) then (1 : ℤ) else 0) = 1
            then z.low+z.low+1 else z.low+z.low) = _
          simp only [if_pos h, ite_true]
        have hh : (integerDyadicBisection N D (k+1)).high = z.low+z.low+1+1 := by
          change (if (if (z.low+z.low+1)*(z.low+z.low+1)*(D : ℤ) ≤
            N*((z.scale+z.scale)*(z.scale+z.scale)) then (1 : ℤ) else 0) = 1
            then z.low+z.low+1+1 else z.low+z.low+1) = _
          simp only [if_pos h, ite_true]
        have hrat' : ((rationalSqrtBracket ((N : ℚ)/D) k).1 +
            (rationalSqrtBracket ((N : ℚ)/D) k).2.1)/2 *
            (((rationalSqrtBracket ((N : ℚ)/D) k).1 +
              (rationalSqrtBracket ((N : ℚ)/D) k).2.1)/2) ≤ (N : ℚ)/D := by
          rw [hmid]
          exact hrat
        dsimp only
        rw [hl, hh, hsc]
        simp only [rationalSqrtBracket, if_pos hrat']
        constructor
        · exact hmid.symm
        · rw [← ih.2, hz.2.2.1]
          push_cast
          field_simp [hsQ]
          <;> ring
      · have hrat := mt ht.mp h
        have hl : (integerDyadicBisection N D (k+1)).low = z.low+z.low := by
          change (if (if (z.low+z.low+1)*(z.low+z.low+1)*(D : ℤ) ≤
            N*((z.scale+z.scale)*(z.scale+z.scale)) then (1 : ℤ) else 0) = 1
            then z.low+z.low+1 else z.low+z.low) = _
          simp only [if_neg h, show (0 : ℤ) ≠ 1 by decide, ite_false]
        have hh : (integerDyadicBisection N D (k+1)).high = z.low+z.low+1 := by
          change (if (if (z.low+z.low+1)*(z.low+z.low+1)*(D : ℤ) ≤
            N*((z.scale+z.scale)*(z.scale+z.scale)) then (1 : ℤ) else 0) = 1
            then z.low+z.low+1+1 else z.low+z.low+1) = _
          simp only [if_neg h, show (0 : ℤ) ≠ 1 by decide, ite_false]
        have hrat' : ¬((rationalSqrtBracket ((N : ℚ)/D) k).1 +
            (rationalSqrtBracket ((N : ℚ)/D) k).2.1)/2 *
            (((rationalSqrtBracket ((N : ℚ)/D) k).1 +
              (rationalSqrtBracket ((N : ℚ)/D) k).2.1)/2) ≤ (N : ℚ)/D := by
          rw [hmid]
          exact hrat
        dsimp only
        rw [hl, hh, hsc]
        simp only [rationalSqrtBracket, if_neg hrat']
        constructor
        · rw [← ih.1]
          push_cast
          field_simp [hsQ]
          <;> ring
        · exact hmid.symm

private def callSmall (B : ℤ) (c : IntegerDyadicCall) : Prop :=
  |c.left| ≤ B ∧ |c.right| ≤ B ∧ |c.value| ≤ B

private theorem callSmall_mono {A B : ℤ} {c : IntegerDyadicCall}
    (h : callSmall A c) (hAB : A ≤ B) : callSmall B c :=
  ⟨h.1.trans hAB, h.2.1.trans hAB, h.2.2.trans hAB⟩

private theorem callSmall_width (B : ℕ) (c : IntegerDyadicCall)
    (h : callSmall (B : ℤ) c) : c.width ≤ B.size := by
  have aux (z : ℤ) (hz : |z| ≤ (B : ℤ)) : z.natAbs.size ≤ B.size := by
    apply Nat.size_le_size
    have hcast : (z.natAbs : ℤ) ≤ (B : ℤ) := by
      simpa only [Int.natCast_natAbs] using hz
    exact_mod_cast hcast
  exact max_le (aux c.left h.1) (max_le (aux c.right h.2.1) (aux c.value h.2.2))

private def bisectionStepCalls (N : ℤ) (D : ℕ) (x s : ℤ) : List IntegerDyadicCall :=
  [⟨.add,x,x⟩, ⟨.add,x+x,1⟩, ⟨.add,x+x+1,1⟩, ⟨.add,s,s⟩,
   ⟨.mul,x+x+1,x+x+1⟩, ⟨.mul,(x+x+1)*(x+x+1),(D : ℤ)⟩,
   ⟨.mul,s+s,s+s⟩, ⟨.mul,N,(s+s)*(s+s)⟩,
   ⟨.testLe,(x+x+1)*(x+x+1)*(D : ℤ),N*((s+s)*(s+s))⟩]

private theorem step_calls_small (N x s B : ℤ) (D : ℕ)
    (hx : 0 ≤ x) (hxs : x+1 ≤ s) (hs : 1 ≤ s)
    (hB : 4*(s*s)*(|N|+(D : ℤ)+2) ≤ B) :
    ∀ c ∈ bisectionStepCalls N D x s, callSmall B c := by
  have hD : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  have hN : 0 ≤ |N| := abs_nonneg N
  have hss : 1 ≤ s*s := by nlinarith
  have hF : 2 ≤ |N|+(D : ℤ)+2 := by omega
  have hK : 4*(s*s) ≤ B := by
    have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ |N|+(D : ℤ)+2 by omega)
      (show 0 ≤ 4*(s*s) by positivity)
    nlinarith
  have hF' : |N|+(D : ℤ)+2 ≤ B := by
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 4*(s*s) by omega)
      (show 0 ≤ |N|+(D : ℤ)+2 by omega)
    nlinarith
  have hx' : |x| ≤ B := by rw [abs_of_nonneg hx]; nlinarith
  have htw : |x+x| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hm : |x+x+1| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hh : |x+x+1+1| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hs' : |s| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hsc : |s+s| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hmid2 : (x+x+1)*(x+x+1) ≤ 4*(s*s) := by nlinarith
  have hmm : |(x+x+1)*(x+x+1)| ≤ B := by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    exact hmid2.trans hK
  have hd' : |(D : ℤ)| ≤ B := by rw [abs_of_nonneg hD]; omega
  have hn' : |N| ≤ B := by omega
  have hscale2 : |(s+s)*(s+s)| ≤ B := by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    nlinarith
  have hl : |(x+x+1)*(x+x+1)*(D : ℤ)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg _), abs_of_nonneg hD]
    calc
      _ ≤ 4*(s*s)*(D : ℤ) := mul_le_mul_of_nonneg_right hmid2 hD
      _ ≤ 4*(s*s)*(|N|+(D : ℤ)+2) := by gcongr; omega
      _ ≤ B := hB
  have hr : |N*((s+s)*(s+s))| ≤ B := by
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg (s+s))]
    calc
      _ = 4*(s*s)*|N| := by ring
      _ ≤ 4*(s*s)*(|N|+(D : ℤ)+2) := by gcongr; omega
      _ ≤ B := hB
  have h1 : |(1 : ℤ)| ≤ B := by norm_num; nlinarith
  have htest : |(if (x+x+1)*(x+x+1)*(D : ℤ) ≤ N*((s+s)*(s+s))
      then (1 : ℤ) else 0)| ≤ B := by split_ifs <;> norm_num <;> nlinarith
  intro c hc
  simp only [bisectionStepCalls, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [callSmall, IntegerDyadicCall.value] <;> aesop

private theorem four_power (k : ℕ) : (4 : ℤ)^k = (2^k : ℤ)*(2^k : ℤ) := by
  calc
    (4 : ℤ)^k = ((2 : ℤ)^2)^k := by norm_num
    _ = ((2 : ℤ)^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := pow_two _

private theorem work_bound_cast (N : ℤ) (D k : ℕ) :
    (integerDyadicWorkBound N D k : ℤ) =
      16*(|N|+(D : ℤ)+2)*((2 : ℤ)^k*(2 : ℤ)^k) := by
  simp only [integerDyadicWorkBound, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_pow, Int.natCast_natAbs, pow_add]
  rw [four_power]
  norm_num
  ring

private theorem bisection_small (N : ℤ) (D k : ℕ) :
    ∀ c ∈ (integerDyadicBisection N D k).calls,
      callSmall (integerDyadicWorkBound N D k : ℤ) c := by
  induction k with
  | zero => simp [integerDyadicBisection]
  | succ k ih =>
      intro c hc
      let z := integerDyadicBisection N D k
      change c ∈ z.calls ++ bisectionStepCalls N D z.low z.scale at hc
      rcases List.mem_append.mp hc with hc | hc
      · apply callSmall_mono (ih c hc)
        apply Int.ofNat_le.mpr
        unfold integerDyadicWorkBound
        gcongr <;> omega
      · have hz := bisection_invariant N D k
        have hs : 1 ≤ z.scale := by
          change 1 ≤ (integerDyadicBisection N D k).scale
          rw [hz.1]
          exact one_le_pow₀ (by norm_num)
        apply step_calls_small N z.low z.scale _ D hz.2.1 (by
          change z.low+1 ≤ z.scale
          simpa only [hz.2.2.1] using hz.2.2.2) hs ?_ c hc
        rw [work_bound_cast, pow_succ]
        change 4*((integerDyadicBisection N D k).scale *
          (integerDyadicBisection N D k).scale)*(|N|+(D : ℤ)+2) ≤ _
        rw [hz.1]
        have hnonneg : 0 ≤ ((2 : ℤ)^k*(2 : ℤ)^k)*(|N|+(D : ℤ)+2) := by positivity
        nlinarith only [hnonneg]

private theorem bisection_spec (N : ℤ) (D k : ℕ) (hD : 0 < D) :
    let z := integerDyadicBisection N D k
    z.scale = (2 : ℤ)^k ∧ 0 ≤ z.low ∧ z.high = z.low+1 ∧ z.high ≤ z.scale ∧
    (z.low : ℚ)/z.scale = (rationalSqrtBracket ((N : ℚ)/D) k).1 ∧
    (z.high : ℚ)/z.scale = (rationalSqrtBracket ((N : ℚ)/D) k).2.1 ∧
    z.calls.length = 9*k ∧
    (∀ c ∈ z.calls, c.width ≤ (integerDyadicWorkBound N D k).size) := by
  have hi := bisection_invariant N D k
  have he := bisection_endpoints N D k hD
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, he.1, he.2,
    bisection_calls N D k, fun c hc => callSmall_width _ c (bisection_small N D k c hc)⟩

private theorem payoff_calls (N : ℤ) (D k : ℕ) :
    (integerDyadicPayoff N D k).calls.length = 18*k+8 := by
  simp only [integerDyadicPayoff, List.length_append, List.length_cons, List.length_nil,
    bisection_calls]
  omega

private theorem payoff_value (N : ℤ) (D k : ℕ) (hD : 0 < D) :
    0 < (integerDyadicPayoff N D k).den ∧
    integerDyadicPayoffValue (integerDyadicPayoff N D k) =
      rationalPayoffCS ((N : ℚ)/D) k := by
  let z := integerDyadicBisection N D k
  let v := integerDyadicBisection ((D : ℤ)-N) D k
  have hz := bisection_invariant N D k
  have hv := bisection_invariant ((D : ℤ)-N) D k
  have hs : 0 < z.scale := by change 0 < (integerDyadicBisection N D k).scale; rw [hz.1]; positivity
  have hr : 0 < z.scale+v.low := by have := hv.2.1; change 0 ≤ v.low at this; omega
  have hden : 0 < (z.scale+v.low)*(z.scale+v.low)+z.low*z.low := by nlinarith [mul_self_nonneg z.low]
  refine ⟨hden, ?_⟩
  have hcomp : (((D : ℤ)-N : ℤ) : ℚ)/(D : ℚ) = 1-(N : ℚ)/D := by
    have hd : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    push_cast
    field_simp
  have he := bisection_endpoints N D k hD
  have he' := bisection_endpoints ((D : ℤ)-N) D k hD
  have heq : v.scale = z.scale := hv.1.trans hz.1.symm
  have ht : rationalPayoffParameter ((N : ℚ)/D) k =
      (z.low : ℚ)/((z.scale+v.low : ℤ) : ℚ) := by
    unfold rationalPayoffParameter
    rw [← he.1, ← hcomp, ← he'.1, heq]
    change ((z.low : ℚ)/z.scale)/(1+(v.low : ℚ)/z.scale) =
      (z.low : ℚ)/((z.scale+v.low : ℤ) : ℚ)
    have hsQ : (z.scale : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
    have hrQ : ((z.scale+v.low : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    push_cast at hrQ ⊢
    field_simp [hsQ, hrQ]
    <;> ring
  simp only [rationalPayoffCS, ht, integerDyadicPayoffValue, integerDyadicPayoff,
    IntegerDyadicCall.value]
  change
    ((((z.scale+v.low)*(z.scale+v.low)-z.low*z.low : ℤ) : ℚ)/
      (((z.scale+v.low)*(z.scale+v.low)+z.low*z.low : ℤ) : ℚ),
     (((z.low+z.low)*(z.scale+v.low) : ℤ) : ℚ)/
      (((z.scale+v.low)*(z.scale+v.low)+z.low*z.low : ℤ) : ℚ)) = _
  have hrQ : ((z.scale+v.low : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hdQ : (((z.scale+v.low)*(z.scale+v.low)+z.low*z.low : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hden)
  push_cast at hrQ hdQ ⊢
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

private def payoffStepCalls (x y s : ℤ) : List IntegerDyadicCall :=
  [⟨.add,s,y⟩,⟨.mul,x,x⟩,⟨.mul,s+y,s+y⟩,
   ⟨.sub,(s+y)*(s+y),x*x⟩,⟨.add,x,x⟩,⟨.mul,x+x,s+y⟩,
   ⟨.add,(s+y)*(s+y),x*x⟩]

private theorem payoff_step_small (x y s B : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxs : x ≤ s) (hys : y ≤ s) (hs : 1 ≤ s) (hB : 5*(s*s) ≤ B) :
    ∀ c ∈ payoffStepCalls x y s, callSmall B c := by
  have hss : 1 ≤ s*s := by nlinarith
  have hxx : x*x ≤ s*s := mul_self_le_mul_self hx hxs
  have hrr : (s+y)*(s+y) ≤ 4*(s*s) := by nlinarith
  have hxrr : x*x ≤ (s+y)*(s+y) := mul_self_le_mul_self hx (by omega)
  have hx' : |x| ≤ B := by rw [abs_of_nonneg hx]; nlinarith
  have hy' : |y| ≤ B := by rw [abs_of_nonneg hy]; nlinarith
  have hs' : |s| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hr : |s+y| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hm : |x*x| ≤ B := by rw [abs_of_nonneg (mul_self_nonneg _)]; nlinarith
  have hrr' : |(s+y)*(s+y)| ≤ B := by rw [abs_of_nonneg (mul_self_nonneg _)]; nlinarith
  have hc : |(s+y)*(s+y)-x*x| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith [mul_self_nonneg x]
  have ht : |x+x| ≤ B := by rw [abs_of_nonneg (by omega)]; nlinarith
  have hp : |(x+x)*(s+y)| ≤ B := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxs) (by omega : 0 ≤ s+y),
      mul_nonneg (by omega : 0 ≤ s) (sub_nonneg.mpr hys)]
  have hd : |(s+y)*(s+y)+x*x| ≤ B := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  intro c hc'
  simp only [payoffStepCalls, List.mem_cons, List.mem_nil_iff, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [callSmall, IntegerDyadicCall.value] <;> aesop

private theorem payoff_small (N : ℤ) (D k : ℕ) :
    ∀ c ∈ (integerDyadicPayoff N D k).calls,
      callSmall ((2*integerDyadicWorkBound N D k : ℕ) : ℤ) c := by
  let z := integerDyadicBisection N D k
  let v := integerDyadicBisection ((D : ℤ)-N) D k
  have hz := bisection_invariant N D k
  have hv := bisection_invariant ((D : ℤ)-N) D k
  have hB : ((2*integerDyadicWorkBound N D k : ℕ) : ℤ) =
      32*(|N|+(D : ℤ)+2)*(z.scale*z.scale) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, work_bound_cast]
    change _ = 32*(|N|+(D : ℤ)+2)*
      ((integerDyadicBisection N D k).scale*(integerDyadicBisection N D k).scale)
    rw [hz.1]
    ring
  have hs : 1 ≤ z.scale := by
    change 1 ≤ (integerDyadicBisection N D k).scale
    rw [hz.1]
    exact one_le_pow₀ (by norm_num)
  have hs2 : 1 ≤ z.scale*z.scale := by nlinarith
  have hF : 2 ≤ |N|+(D : ℤ)+2 := by
    have := abs_nonneg N
    have := Int.natCast_nonneg D
    omega
  have hD : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  have hN : 0 ≤ |N| := abs_nonneg N
  have hNK : |(D : ℤ)-N| ≤ (D : ℤ)+|N| := by
    simpa only [abs_of_nonneg hD] using abs_sub (D : ℤ) N
  have hfactor : |N|+(D : ℤ)+2 ≤ ((2*integerDyadicWorkBound N D k : ℕ) : ℤ) := by
    rw [hB]
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 32*(z.scale*z.scale) by omega)
      (show 0 ≤ |N|+(D : ℤ)+2 by omega)
    nlinarith only [hm]
  intro c hc
  change c ∈ (⟨.sub,(D : ℤ),N⟩ :: z.calls) ++ v.calls ++
    payoffStepCalls z.low v.low z.scale at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · refine ⟨?_, ?_, ?_⟩
        · simpa only [abs_of_nonneg hD] using (show (D : ℤ) ≤ _ by
            have := abs_nonneg N; omega)
        · have := abs_nonneg N; change |N| ≤ _; omega
        · change |(D : ℤ)-N| ≤ _; omega
      · apply callSmall_mono (bisection_small N D k c hc)
        exact_mod_cast (by omega : integerDyadicWorkBound N D k ≤ 2*integerDyadicWorkBound N D k)
    · apply callSmall_mono (bisection_small ((D : ℤ)-N) D k c hc)
      rw [work_bound_cast, hB]
      have hm := mul_le_mul_of_nonneg_right
        (show 16*(|(D : ℤ)-N|+(D : ℤ)+2) ≤ 32*(|N|+(D : ℤ)+2) by omega)
        (show 0 ≤ (2 : ℤ)^k*(2 : ℤ)^k by positivity)
      change _ ≤ 32*(|N|+(D : ℤ)+2)*
        ((integerDyadicBisection N D k).scale*(integerDyadicBisection N D k).scale)
      rw [hz.1]
      exact hm
  · apply payoff_step_small z.low v.low z.scale _ hz.2.1 hv.2.1 ?_ ?_ hs ?_ c hc
    · have hh := hz.2.2.1; have hu := hz.2.2.2
      change z.high = z.low+1 at hh
      change z.high ≤ z.scale at hu
      omega
    · have hh := hv.2.2.1; have hu := hv.2.2.2
      have heq : v.scale = z.scale := hv.1.trans hz.1.symm
      change v.high = v.low+1 at hh
      change v.high ≤ v.scale at hu
      omega
    · rw [hB]
      have hm := mul_le_mul_of_nonneg_right (show (5 : ℤ) ≤ 32*(|N|+(D : ℤ)+2) by omega)
        (show 0 ≤ z.scale*z.scale by positivity)
      exact hm

private theorem payoff_spec (N : ℤ) (D k : ℕ) (hD : 0 < D) :
    let z := integerDyadicPayoff N D k
    0 < z.den ∧ integerDyadicPayoffValue z = rationalPayoffCS ((N : ℚ)/D) k ∧
    z.calls.length = 18*k+8 ∧
    (∀ c ∈ z.calls, c.width ≤ (2*integerDyadicWorkBound N D k).size) := by
  have hv := payoff_value N D k hD
  exact ⟨hv.1, hv.2, payoff_calls N D k,
    fun c hc => callSmall_width _ c (payoff_small N D k c hc)⟩

/-- The same shared integer kernels feed both generated frequency and the two
actual finite PREPARE tables, including zero ratios and every trace operand. -/
theorem integer_dyadic_generated_consumers :
  (∀ (N : ℤ) (D k : ℕ), 0 < D →
    let q : ℚ := (N : ℚ) / (D : ℚ)
    let z := integerDyadicBisection N D k
    z.scale = (2 : ℤ) ^ k ∧ 0 ≤ z.low ∧ z.high = z.low + 1 ∧ z.high ≤ z.scale ∧
    (z.low : ℚ) / z.scale = (rationalSqrtBracket q k).1 ∧
    (z.high : ℚ) / z.scale = (rationalSqrtBracket q k).2.1 ∧
    z.calls.length = 9 * k ∧
    (∀ call ∈ z.calls, call.width ≤ (integerDyadicWorkBound N D k).size)) ∧
  (∀ (N : ℤ) (D k : ℕ), 0 < D →
    let q : ℚ := (N : ℚ) / (D : ℚ)
    let z := integerDyadicPayoff N D k
    0 < z.den ∧ integerDyadicPayoffValue z = rationalPayoffCS q k ∧
    z.calls.length = 18 * k + 8 ∧
    (∀ call ∈ z.calls, call.width ≤ (2 * integerDyadicWorkBound N D k).size)) ∧
  (∀ (a ω t ε : ℚ),
    let q := rationalFrequencyRatio a ω
    let k := rationalCoefficientFrequencyBits a ω t ε
    let z := integerDyadicBisection q.num q.den k
    ω * ((z.high : ℚ) / z.scale) = rationalCoefficientFrequency a ω t ε ∧
    z.calls.length = 9 * k ∧
    (∀ call ∈ z.calls, call.width ≤ (integerDyadicWorkBound q.num q.den k).size)) ∧
  (∀ (a ω t ε : ℚ) (j : Fin 2),
    let c := rationalGeneratedCoefficients a ω t ε
    let w := rationalRescaledWeights c.1 c.2.1 c.2.2
    let q := rationalWeightRatio w j
    let k := rationalGeneratedPrepareBits a ω ε
    let z := integerDyadicPayoff q.num q.den k
    let cs := integerDyadicPayoffValue z
    rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w k j ∧
    0 < z.den ∧ z.calls.length = 18 * k + 8 ∧
    (∀ call ∈ z.calls, call.width ≤ (2 * integerDyadicWorkBound q.num q.den k).size)) := by
  refine ⟨bisection_spec, payoff_spec, ?_, ?_⟩
  · intro a ω t ε
    dsimp only
    let q := rationalFrequencyRatio a ω
    let k := rationalCoefficientFrequencyBits a ω t ε
    have h := bisection_spec q.num q.den k q.den_pos
    rw [Rat.num_div_den] at h
    exact ⟨congrArg (fun x : ℚ => ω*x) h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · intro a ω t ε j
    dsimp only
    let c := rationalGeneratedCoefficients a ω t ε
    let w := rationalRescaledWeights c.1 c.2.1 c.2.2
    let q := rationalWeightRatio w j
    let k := rationalGeneratedPrepareBits a ω ε
    have h := payoff_spec q.num q.den k q.den_pos
    rw [Rat.num_div_den] at h
    refine ⟨?_, h.1, h.2.2.1, h.2.2.2⟩
    change rationalThreeLabelRotationData j (integerDyadicPayoffValue _).1
      (integerDyadicPayoffValue _).2 = rationalThreeLabelGateData w k j
    rw [h.2.1]
    rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling
