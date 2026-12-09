import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRootData
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-!
# Actual integer root bisection and its protected upper endpoint

The runtime uses shared integer prefix states and the actual binary products.
Correspondence to rational midpoint bisection certifies the interval; the scan
bound includes input reads, additions, shifts, comparison, copy and loop fees.
This is neither host timing nor a reversible arithmetic gate certificate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem q1_root_scan_step_value (A D i : ℕ) (previous : Q1RootScanResult) :
    (q1RootScanStep A D i previous).lower =
      if (2*previous.lower+1)^2*D ≤ A*2^(2*(i+1)) then
        2*previous.lower+1 else 2*previous.lower := by
  simp only [q1RootScanStep,gaussianScanNatAdd,gaussian_scan_nat_mul_value,
    gaussian_scan_pow2_value]
  congr 1
  · congr 1 <;> ring
  · omega
  · omega

theorem q1_root_scan_word (A D k : ℕ) :
    (q1RootScan A D k).lower < 2^k := by
  induction k with
  | zero => simp [q1RootScan]
  | succ k ih =>
    rw [q1RootScan,q1_root_scan_step_value,pow_succ]
    split_ifs <;> omega

/-- The actual integer recurrence equals the executable rational midpoint program. -/
theorem q1_root_scan_bisection (A D k : ℕ) (hD : 0 < D) :
    rationalSqrtBracket ((A:ℚ)/D) k =
      (((q1RootScan A D k).lower:ℚ)/(2:ℚ)^k,
        (((q1RootScan A D k).lower+1:ℕ):ℚ)/(2:ℚ)^k,k) := by
  have hDR : (0:ℚ)<D := by exact_mod_cast hD
  induction k with
  | zero => simp [rationalSqrtBracket,q1RootScan]
  | succ k ih =>
    let m := (q1RootScan A D k).lower
    have hp : (0:ℚ)<(2:ℚ)^k := by positivity
    have hp' : (0:ℚ)<(2:ℚ)^(k+1) := by positivity
    have hmid : (((m:ℚ)/(2:ℚ)^k)+((m+1:ℕ):ℚ)/(2:ℚ)^k)/2 =
        ((2*m+1:ℕ):ℚ)/(2:ℚ)^(k+1) := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    have hcmp : (((2*m+1:ℕ):ℚ)/(2:ℚ)^(k+1))^2 ≤ (A:ℚ)/D ↔
        (2*m+1)^2*D ≤ A*2^(2*(k+1)) := by
      rw [div_pow,div_le_div_iff₀ (pow_pos hp' 2) hDR]
      rw [←pow_mul,show (k+1)*2=2*(k+1) by omega]
      exact_mod_cast (Iff.rfl :
        ((2*m+1:ℕ):ℚ)^2*(D:ℚ) ≤ (A:ℚ)*(2:ℚ)^(2*(k+1)) ↔
        ((2*m+1:ℕ):ℚ)^2*(D:ℚ) ≤ (A:ℚ)*(2:ℚ)^(2*(k+1)))
    simp only [rationalSqrtBracket,ih,q1RootScan,q1_root_scan_step_value]
    dsimp only [m] at hmid hcmp
    rw [hmid,←pow_two]
    by_cases hc : (2*m+1)^2*D ≤ A*2^(2*(k+1))
    · rw [if_pos (hcmp.mpr hc),if_pos hc]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · push_cast
          rw [pow_succ]
          field_simp
          ring
        · rfl
    · rw [if_neg (fun h => hc (hcmp.mp h)),if_neg hc]
      apply Prod.ext
      · push_cast
        rw [pow_succ]
        field_simp
      · rfl

private theorem root_nat_mul_bits (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  have h := gaussian_integer_mul_bits (x:ℤ) (y:ℤ) x.size y.size (by simp) (by simp)
  simpa only [←Nat.cast_mul,Int.natAbs_natCast] using h

private theorem root_step_charge (A D i : ℕ) (previous : Q1RootScanResult)
    (hm : previous.lower < 2^i) :
    (q1RootScanStep A D i previous).charge ≤ previous.charge+
      2048*(A.size+D.size+i+8)^2 := by
  let W := A.size+D.size+i+8
  let m := previous.lower
  let c := 2*m+1
  have hW : 8 ≤ W := by dsimp [W]; omega
  have hmS : m.size ≤ i := Nat.size_le.mpr hm
  have hc : c < 2^(i+1) := by dsimp [c]; rw [pow_succ]; omega
  have hcS : c.size ≤ i+1 := Nat.size_le.mpr hc
  have htwS : (m+m).size ≤ i+1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  have hcSq : (c*c).size ≤ 2*(i+1) := (root_nat_mul_bits c c).trans (by omega)
  have hlS : (c*c*D).size ≤ 2*(i+1)+D.size :=
    (root_nat_mul_bits (c*c) D).trans (by omega)
  have hrS : (A*2^(2*(i+1))).size ≤ A.size+2*(i+1)+1 := by
    have h := root_nat_mul_bits A (2^(2*(i+1)))
    rw [Nat.size_pow] at h
    omega
  have hiS : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  have hi2S : (i+i).size ≤ i+i := Nat.size_le.mpr Nat.lt_two_pow_self
  have hexpS : (i+i+2).size ≤ i+i+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs := gaussian_scan_nat_mul_charge c c
  have hl := gaussian_scan_nat_mul_charge (c*c) D
  have hr := gaussian_scan_nat_mul_charge A (2^(2*(i+1)))
  have hcs : c.size+c.size+2 ≤ 2*W := by dsimp [W]; omega
  have hls : (c*c).size+D.size+2 ≤ 2*W := by dsimp [W]; omega
  have hrs : A.size+(2^(2*(i+1))).size+2 ≤ 2*W := by rw [Nat.size_pow]; dsimp [W]; omega
  have hn512 : 128*(2*W)^2 = 512*W^2 := by ring
  have hs' : (gaussianScanNatMul c c).charge ≤ 512*W^2 := by
    exact (hs.trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hcs 2))).trans_eq hn512
  have hl' : (gaussianScanNatMul (c*c) D).charge ≤ 512*W^2 := by
    exact (hl.trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hls 2))).trans_eq hn512
  have hr' : (gaussianScanNatMul A (2^(2*(i+1)))).charge ≤ 512*W^2 := by
    exact (hr.trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hrs 2))).trans_eq hn512
  have hcopy : (if c*c*D ≤ A*2^(2*(i+1)) then c else m+m).size ≤ i+1 := by
    split_ifs <;> assumption
  have hlinear : 4*(m.size+m.size+2)+4*((m+m).size+1+2)+
      4*(i.size+i.size+2)+4*((i+i).size+2+2)+(i+i+2)+(i+i+2).size+3+
      4*((c*c*D).size+(A*2^(2*(i+1))).size+2)+
      (if c*c*D ≤ A*2^(2*(i+1)) then c else m+m).size+1+i.size+5 ≤ 128*W := by
    dsimp [W]
    omega
  have hWW : W ≤ W^2 := by nlinarith
  simp only [q1RootScanStep,gaussianScanNatAdd,gaussian_scan_nat_mul_value,
    gaussian_scan_pow2_value]
  -- Normalize candidate/exponent syntactic forms without replacing the actual calls.
  have hcEq : m+m+1=c := by dsimp [c]; omega
  have heEq : i+i+2=2*(i+1) := by omega
  dsimp only [m] at hcEq
  rw [hcEq,heEq]
  simp only [gaussianScanNatPow2,Nat.size_one,show Nat.size 2 = 2 from rfl]
  rw [heEq] at hlinear
  dsimp only [m,W] at hs' hl' hr' hlinear hWW
  nlinarith only [hs',hl',hr',hlinear,hWW]

theorem q1_root_scan_charge (A D k : ℕ) :
    (q1RootScan A D k).charge ≤ 4096*(k+1)*(A.size+D.size+k+8)^2 := by
  induction k with
  | zero =>
    simp only [q1RootScan,zero_add,add_zero]
    have h : 8 ≤ A.size+D.size+8 := by omega
    nlinarith
  | succ k ih =>
    have hs := root_step_charge A D k (q1RootScan A D k) (q1_root_scan_word A D k)
    have hmono : (A.size+D.size+k+8)^2 ≤ (A.size+D.size+(k+1)+8)^2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hi := Nat.mul_le_mul_left (4096*(k+1)) hmono
    have hi2 := Nat.mul_le_mul_left 2048 hmono
    change (q1RootScanStep A D k (q1RootScan A D k)).charge ≤ _
    nlinarith only [ih,hs,hi,hi2]

/-- The same executed integer upper endpoint protects a later division. -/
theorem q1_root_scan_upper (A D k : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    let U := (((q1RootScan A D k).lower+1:ℕ):ℝ)/(2:ℝ)^k
    0 < U ∧ Real.sqrt ((A:ℝ)/D) ≤ U ∧ U ≤ 1 ∧
      |U-Real.sqrt ((A:ℝ)/D)| ≤ 1/(2:ℝ)^k := by
  let q : ℚ := (A:ℚ)/D
  have hDR : (0:ℚ)<D := by exact_mod_cast hD
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    apply (div_le_one hDR).mpr
    exact_mod_cast hA
  obtain ⟨hl,hlu,hu,hlsq,hqusq,hw,_hn,_herr⟩ :=
    rational_sqrt_bracket_actual_interval_and_comparisons q k hq0 hq1
  have hid := q1_root_scan_bisection A D k hD
  change rationalSqrtBracket q k = _ at hid
  rw [hid] at hl hlu hu hlsq hqusq hw
  dsimp only at hl hlu hu hlsq hqusq hw
  let L : ℝ := ((q1RootScan A D k).lower:ℝ)/(2:ℝ)^k
  let U : ℝ := (((q1RootScan A D k).lower+1:ℕ):ℝ)/(2:ℝ)^k
  have hL : 0 ≤ L := by
    have hh := (Rat.cast_nonneg (K:=ℝ)).mpr hl
    push_cast at hh
    simpa only [L,U,Nat.cast_add,Nat.cast_one] using hh
  have hLU : L ≤ U := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hlu
    push_cast at hh
    simpa only [L,U,Nat.cast_add,Nat.cast_one] using hh
  have hU1 : U ≤ 1 := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hu
    push_cast at hh
    simpa only [L,U,Nat.cast_add,Nat.cast_one] using hh
  have hLsq : L^2 ≤ (A:ℝ)/D := by
    dsimp [q] at hlsq
    have hh := (Rat.cast_le (K:=ℝ)).mpr hlsq
    push_cast at hh
    simpa only [L,U,Nat.cast_add,Nat.cast_one] using hh
  have hUsq : (A:ℝ)/D ≤ U^2 := by
    dsimp [q] at hqusq
    have hh := (Rat.cast_le (K:=ℝ)).mpr hqusq
    push_cast at hh
    simpa only [L,U,Nat.cast_add,Nat.cast_one] using hh
  have hwidth : U-L = 1/(2:ℝ)^k := by
    have hh := congrArg (fun x:ℚ => (x:ℝ)) hw
    push_cast at hh
    simpa only [L,U,Nat.cast_add,Nat.cast_one] using hh
  have hU : 0 < U := by dsimp [U]; positivity
  have hroot := Real.sq_sqrt (show (0:ℝ)≤(A:ℝ)/D by positivity)
  have hnonneg := Real.sqrt_nonneg ((A:ℝ)/D)
  have hlow : L ≤ Real.sqrt ((A:ℝ)/D) := by nlinarith
  have hupp : Real.sqrt ((A:ℝ)/D) ≤ U := by nlinarith
  change 0 < U ∧ _
  refine ⟨hU,hupp,hU1,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hupp)]
  linarith

end QuantumAlgorithmResearch.RitzQuantumAccess
