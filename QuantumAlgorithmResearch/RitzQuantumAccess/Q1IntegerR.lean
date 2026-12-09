import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRoot
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ParameterStability
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
/-!
# Actual signed r computation with protected integer root and full scalar scan fee

The same binary square and integer upper-root state determine the signed
quotient. Both floor endpoints, errors, word sizes and every scalar-core scan
are certified. The angle/cos producer, host timing and reversible compilation
have separate obligations.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem q1_dyadic_r_value (z : ℤ) (b k d : ℕ) :
    let D := 4*(2:ℕ)^(2*b)
    let A := D-(z*z).toNat
    let m := (q1RootScan A D k).lower
    q1DyadicRNumerator z b k d =
      ((2:ℤ)^d*(3*z*(2:ℤ)^k)) / ((2*(2:ℕ)^b*(m+1):ℕ):ℤ) := by
  simp only [q1DyadicRNumerator,q1DyadicRScan,gaussianScanNatAdd,
    gaussianScanNatSub,gaussianScanIntToNat,gaussianScanNatCast,
    gaussian_scan_nat_mul_value,gaussian_scan_int_mul_value,
    gaussian_scan_pow2_value,gaussian_scan_int_div_value,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show b+b=2*b by omega]
  congr 1; congr 1; push_cast; first | rfl | ring

private theorem r_square_bound (z : ℤ) (b : ℕ) (hz : z.natAbs ≤ 2^b) :
    z*z ≤ (2:ℤ)^(2*b) := by
  have h := Int.mul_le_mul_of_natAbs_le hz hz
  simpa only [Nat.cast_pow,Nat.cast_ofNat,←pow_add,show b+b=2*b by omega] using h

private theorem r_root_domain (z : ℤ) (b : ℕ) (hz : z.natAbs ≤ 2^b) :
    let D := 4*(2:ℕ)^(2*b)
    let A := D-(z*z).toNat
    0 < D ∧ A ≤ D ∧ (3/4:ℝ) ≤ (A:ℝ)/D ∧
      (A:ℝ)/D = 1-((z:ℝ)/(2:ℝ)^b)^2/4 := by
  let Q := (2:ℕ)^(2*b)
  let D := 4*Q
  let A := D-(z*z).toNat
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hZZ : ((z*z).toNat:ℤ)=z*z := Int.toNat_of_nonneg (mul_self_nonneg z)
  have hsq : (z*z).toNat ≤ Q := by
    have hs := r_square_bound z b hz
    rw [←hZZ] at hs
    exact_mod_cast hs
  have hsqD : (z*z).toNat ≤ D := by dsimp [D]; omega
  have hA3 : 3*Q ≤ A := by dsimp [A,D]; omega
  have hA1 : A ≤ D := Nat.sub_le _ _
  have hDR : (0:ℝ)<D := by exact_mod_cast (show 0<D by dsimp [D]; positivity)
  have hQr : (0:ℝ)<(2:ℝ)^(2*b) := by positivity
  have hcastZZ : ((z*z).toNat:ℝ)=(z:ℝ)*(z:ℝ) := by exact_mod_cast hZZ
  have hDcast : (D:ℝ)=4*(2:ℝ)^(2*b) := by dsimp [D,Q]; push_cast; rfl
  have hAcast : (A:ℝ)=4*(2:ℝ)^(2*b)-(z:ℝ)*(z:ℝ) := by
    dsimp [A]
    rw [Nat.cast_sub hsqD,hcastZZ,hDcast]
  have hlo : (3/4:ℝ) ≤ (A:ℝ)/D := by
    apply (le_div_iff₀ hDR).mpr
    have h := (show (3:ℝ)*Q ≤ (A:ℝ) by exact_mod_cast hA3)
    dsimp [D] at *
    push_cast at *
    nlinarith only [h]
  have heq : (A:ℝ)/D=1-((z:ℝ)/(2:ℝ)^b)^2/4 := by
    rw [hAcast,hDcast]
    have hp : (2:ℝ)^(2*b)=((2:ℝ)^b)^2 := by
      rw [show 2*b=b*2 by omega,pow_mul]
    rw [hp]
    field_simp
  exact ⟨by positivity,hA1,hlo,heq⟩

private theorem r_upper_approximation (x U E : ℝ) (hx : |x| ≤ 1)
    (hU : Real.sqrt (1-x^2/4) ≤ U)
    (hE : 0 ≤ E) (he : |U-Real.sqrt (1-x^2/4)| ≤ E) :
    |3*x/(2*U)| ≤ 2 ∧
      |3*x/(2*U)-3*x/Real.sqrt (4-x^2)| ≤ 2*E := by
  let R := Real.sqrt (1-x^2/4)
  obtain ⟨hxm,hxp⟩ := abs_le.mp hx
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hq : 0 ≤ 1-x^2/4 := by nlinarith
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRs : R^2=1-x^2/4 := Real.sq_sqrt hq
  have hR : (3/4:ℝ) ≤ R := by nlinarith
  have hRp : 0 < R := by linarith
  have hUp : 0 < U := by change R ≤ U at hU; linarith
  have hprod : (3/4:ℝ) ≤ U*R := by
    have hm := mul_le_mul_of_nonneg_right hU hR0
    change R*R ≤ U*R at hm
    nlinarith
  have hsqrt : Real.sqrt (4-x^2)=2*R := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hR0)).mp
    have hs := Real.sq_sqrt (show 0 ≤ 4-x^2 by nlinarith)
    nlinarith only [hs,hRs]
  have hden : 0 < 2*U := by positivity
  have habs : |3*x/(2*U)| ≤ 2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos hden]
    apply (div_le_iff₀ hden).mpr
    change R ≤ U at hU
    nlinarith only [hx,hR,hU]
  refine ⟨habs,?_⟩
  rw [hsqrt]
  have hid : 3*x/(2*U)-3*x/(2*R)=3*x*(R-U)/(2*U*R) := by
    field_simp [hUp.ne',hRp.ne']
  rw [hid,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (show 0 < 2*U*R by positivity),
    abs_of_nonpos (show R-U ≤ 0 by change R ≤ U at hU; linarith)]
  apply (div_le_iff₀ (show 0 < 2*U*R by positivity)).mpr
  have hdiff : U-R ≤ E := (abs_le.mp he).2
  have hdiff0 : 0 ≤ U-R := sub_nonneg.mpr hU
  have hn : (3:ℝ) * |x| * (U-R) ≤ 3*E := by
    have hm := mul_le_mul_of_nonneg_right hx hdiff0
    nlinarith only [hm,hdiff]
  have hd := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4*E by positivity)
  nlinarith only [hn,hd]

/-- Semantic rational value only; the runtime stays in the integer scan program. -/
private def rFraction (z : ℤ) (b k : ℕ) : ℚ :=
  let D := 4*(2:ℕ)^(2*b)
  let A := D-(z*z).toNat
  let m := (q1RootScan A D k).lower
  ((3*z*(2:ℤ)^k:ℤ):ℚ)/(2*(2:ℕ)^b*(m+1):ℕ)

private theorem r_fraction_round (z : ℤ) (b k d : ℕ) :
    q1DyadicRNumerator z b k d = gaussianRationalRound d (rFraction z b k) := by
  rw [q1_dyadic_r_value]
  exact gaussian_unreduced_round_eq _ _ _

private theorem r_fraction_approximation (z : ℤ) (b k : ℕ)
    (hz : z.natAbs ≤ 2^b) :
    |(rFraction z b k:ℝ)| ≤ 2 ∧
      |(rFraction z b k:ℝ)-3*((z:ℝ)/(2:ℝ)^b)/
        Real.sqrt (4-((z:ℝ)/(2:ℝ)^b)^2)| ≤ 2/(2:ℝ)^k := by
  let D := 4*(2:ℕ)^(2*b)
  let A := D-(z*z).toNat
  let m := (q1RootScan A D k).lower
  let U : ℝ := ((m+1:ℕ):ℝ)/(2:ℝ)^k
  let x : ℝ := (z:ℝ)/(2:ℝ)^b
  obtain ⟨hD,hA,hq,heq⟩ := r_root_domain z b hz
  change 0 < D at hD
  change A ≤ D at hA
  change (3/4:ℝ) ≤ (A:ℝ)/D at hq
  change (A:ℝ)/D=1-x^2/4 at heq
  rw [heq] at hq
  have hx : |x| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hq]
  have hu := q1_root_scan_upper A D k hD hA
  change 0 < U ∧ Real.sqrt ((A:ℝ)/D) ≤ U ∧ U ≤ 1 ∧
    |U-Real.sqrt ((A:ℝ)/D)| ≤ 1/(2:ℝ)^k at hu
  rw [heq] at hu
  have hf : (rFraction z b k:ℝ)=3*x/(2*U) := by
    dsimp only [rFraction]
    change ((((3*z*(2:ℤ)^k:ℤ):ℚ)/((2*(2:ℕ)^b*(m+1):ℕ):ℚ):ℚ):ℝ)=3*x/(2*U)
    push_cast
    dsimp only [x,U]
    field_simp
    push_cast
    rfl
  rw [hf]
  simpa only [mul_one_div] using r_upper_approximation x U (1/(2:ℝ)^k)
    hx hu.2.1 (by positivity) hu.2.2.2

/-- Exact zero numerator executes to zero at every root/output precision. -/
theorem q1_dyadic_r_zero (b k d : ℕ) : q1DyadicRNumerator 0 b k d = 0 := by
  rw [q1_dyadic_r_value]
  simp

/-- Same actual integer quotient has root-error plus one output ulp. -/
theorem q1_dyadic_r_error (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    |(q1DyadicRNumerator z b k d:ℝ)/(2:ℝ)^d -
      3*((z:ℝ)/(2:ℝ)^b)/Real.sqrt (4-((z:ℝ)/(2:ℝ)^b)^2)| ≤
      2/(2:ℝ)^k+1/(2:ℝ)^d := by
  rw [r_fraction_round]
  have hr := gaussian_rational_round_error d (rFraction z b k)
  have he := (r_fraction_approximation z b k hz).2
  calc
    _ ≤ |(gaussianRationalRound d (rFraction z b k):ℝ)/(2:ℝ)^d-(rFraction z b k:ℝ)|+
        |(rFraction z b k:ℝ)-3*((z:ℝ)/(2:ℝ)^b)/Real.sqrt (4-((z:ℝ)/(2:ℝ)^b)^2)| :=
      abs_sub_le _ _ _
    _ ≤ 1/(2:ℝ)^d+2/(2:ℝ)^k := add_le_add hr he
    _ = _ := add_comm _ _

/-- Integer-aligned signed endpoints survive the actual downward quotient. -/
theorem q1_dyadic_r_bounds (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    -(2*(2:ℤ)^d) ≤ q1DyadicRNumerator z b k d ∧
      q1DyadicRNumerator z b k d ≤ 2*(2:ℤ)^d := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp (r_fraction_approximation z b k hz).1
  have hp : (0:ℝ)<(2:ℝ)^d := by positivity
  rw [r_fraction_round,gaussian_rational_round_eq_floor]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    have h := mul_le_mul_of_nonneg_left hlo hp.le
    nlinarith only [h]
  · have hf := Int.floor_le ((2:ℝ)^d*(rFraction z b k:ℝ))
    have h := mul_le_mul_of_nonneg_left hhi hp.le
    have hb : (Int.floor ((2:ℝ)^d*(rFraction z b k:ℝ)):ℝ) ≤ 2*(2:ℝ)^d := by
      nlinarith only [hf,h]
    exact_mod_cast hb

/-- The actual signed output word is bounded by its proved interval. -/
theorem q1_dyadic_r_word (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    (q1DyadicRNumerator z b k d).natAbs.size ≤ d+2 := by
  have hb := q1_dyadic_r_bounds z b k d hz
  have hi : |q1DyadicRNumerator z b k d| ≤ (2:ℤ)^(d+1) := by
    rw [abs_le]
    simpa only [pow_succ,mul_comm] using hb
  have hn : (q1DyadicRNumerator z b k d).natAbs ≤ 2^(d+1) := by
    rw [←Int.natCast_natAbs] at hi
    exact_mod_cast hi
  apply Nat.size_le.mpr
  have hp : 0 < (2:ℕ)^(d+1) := by positivity
  have hg : (2:ℕ)^(d+1) < 2^(d+2) := by
    rw [show d+2=(d+1)+1 by omega,pow_succ]
    omega
  exact hn.trans_lt hg

private theorem r_actual_cosine_bound (N : ℕ) [NeZero N] (j : Fin N) (a p b : ℕ) :
    (q1AngleCosineNumerator N j a p b).natAbs ≤ 2^b := by
  by_cases hj : j=0
  · subst j
    rw [q1_angle_cosine_zero]
    simp [Int.natAbs_pow]
  · rw [q1AngleCosineNumerator,if_neg hj]
    exact (gaussian_reduced_phase_error a b
      (q1AngleScan (gaussianIntegerPi p) N j.val a).quotient).2.1

/-- Actual label outputs eliminate the integer-domain assumption. -/
theorem q1_angle_r_bounds (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) :
    -2 ≤ (q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d ∧
      (q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d ≤ 2 := by
  have hb := q1_dyadic_r_bounds _ b k d (r_actual_cosine_bound N j a p b)
  have hlo : -(2*(2:ℝ)^d) ≤ (q1AngleRNumerator N j a p b k d:ℝ) := by
    exact_mod_cast hb.1
  have hhi : (q1AngleRNumerator N j a p b k d:ℝ) ≤ 2*(2:ℝ)^d := by
    exact_mod_cast hb.2
  have hp : (0:ℝ)<(2:ℝ)^d := by positivity
  exact ⟨(le_div_iff₀ hp).mpr (by nlinarith only [hlo]),
    (div_le_iff₀ hp).mpr hhi⟩

/-- Signed cosine transport plus the same executed root and quotient errors. -/
theorem q1_angle_r_error (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) :
    |(q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d -
      3*(q1AliasCos N j)/Real.sqrt (4-(q1AliasCos N j)^2)| ≤
      (8/3:ℝ)*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2))+
        2/(2:ℝ)^k+1/(2:ℝ)^d := by
  let c : ℝ := (q1AngleCosineNumerator N j a p b:ℝ)/(2:ℝ)^b
  have hr := q1_dyadic_r_error _ b k d (r_actual_cosine_bound N j a p b)
  have he := (q1_angle_parameter_error N j a p b).2.2.2.2.2.2.2
  dsimp only at he
  calc
    _ ≤ |(q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d-3*c/Real.sqrt (4-c^2)|+
        |3*c/Real.sqrt (4-c^2)-3*(q1AliasCos N j)/Real.sqrt (4-(q1AliasCos N j)^2)| :=
      abs_sub_le _ _ _
    _ ≤ (2/(2:ℝ)^k+1/(2:ℝ)^d)+
        (8/3:ℝ)*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2)) := add_le_add hr he
    _ = _ := by ring

private theorem r_nat_mul_fee (x y W : ℕ) (hW : 1 ≤ W)
    (hx : x.size ≤ 4*W) (hy : y.size ≤ 4*W) :
    (gaussianScanNatMul x y).charge ≤ 12800*W^2 := by
  have hs : x.size+y.size+2 ≤ 10*W := by omega
  have h := (gaussian_scan_nat_mul_charge x y).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
  convert h using 1; ring

private theorem r_int_mul_fee (x y : ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4*W) (hy : y.natAbs.size ≤ 4*W) :
    (gaussianScanIntMul x y).charge ≤ 12800*W^2 := by
  have hs : x.natAbs.size+y.natAbs.size+2 ≤ 10*W := by omega
  have h := (gaussian_scan_int_mul_charge x y).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
  convert h using 1; ring

private theorem r_int_div_fee (x : ℤ) (D W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4*W) (hD : D.size ≤ 4*W) :
    (gaussianScanIntDiv x D).charge ≤ 12800*W^2 := by
  have hs : x.natAbs.size+D.size+2 ≤ 10*W := by omega
  have h := (gaussian_scan_int_div_charge x D).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
  convert h using 1; ring

/-- The same scalar core pays every root, operand, power, copy and quotient scan. -/
theorem q1_dyadic_r_charge (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    (q1DyadicRScan z b k d).charge ≤ 1048576*(b+k+d+8)^3 := by
  let W := b+k+d+8
  let Q := (2:ℕ)^(2*b)
  let D := 4*Q
  let A := D-(z*z).toNat
  let m := (q1RootScan A D k).lower
  let n₃ : ℤ := 3*z
  let nₖ : ℤ := n₃*(2:ℤ)^k
  let n_d : ℤ := (2:ℤ)^d*nₖ
  let den := 2*(2:ℕ)^b*(m+1)
  have hW : 8 ≤ W := by dsimp [W]; omega
  have hW1 : 1 ≤ W := by omega
  have hzs : z.natAbs.size ≤ b+1 := by
    have h := Nat.size_le_size hz
    rw [Nat.size_pow] at h
    exact h
  have hQs : Q.size=2*b+1 := Nat.size_pow
  have hDpow : D=(2:ℕ)^(2*b+2) := by
    dsimp [D,Q]
    rw [pow_add]
    norm_num
    omega
  have hDs : D.size=2*b+3 := by rw [hDpow,Nat.size_pow]
  have hAs : A.size ≤ 2*b+3 := by
    have h := Nat.size_le_size (show A ≤ D by exact Nat.sub_le _ _)
    rw [hDs] at h
    exact h
  have hsqAbs : (z*z).natAbs.size ≤ 2*b+2 := by
    have h := gaussian_integer_mul_bits z z (b+1) (b+1) hzs hzs
    omega
  have hsqNat : (z*z).toNat=(z*z).natAbs := by
    have h := congrArg Int.natAbs (Int.toNat_of_nonneg (mul_self_nonneg z))
    simpa only [Int.natAbs_natCast] using h
  have hsqNs : (z*z).toNat.size ≤ 2*b+2 := by rw [hsqNat]; exact hsqAbs
  have hmS : m.size ≤ k := Nat.size_le.mpr (q1_root_scan_word A D k)
  have huS : (m+1).size ≤ k+1 := by
    have hm := q1_root_scan_word A D k
    change m < 2^k at hm
    have h := Nat.size_le_size (show m+1 ≤ 2^k by omega)
    rw [Nat.size_pow] at h
    exact h
  have hkS : ((2:ℤ)^k).natAbs.size=k+1 := by simp [Int.natAbs_pow,Nat.size_pow]
  have hdS : ((2:ℤ)^d).natAbs.size=d+1 := by simp [Int.natAbs_pow,Nat.size_pow]
  have hn₃ : n₃.natAbs.size ≤ b+3 := by
    exact (gaussian_integer_mul_bits 3 z 2 (b+1) (by decide) hzs).trans (by omega)
  have hnₖ : nₖ.natAbs.size ≤ b+k+4 := by
    dsimp only [nₖ]
    have h := gaussian_integer_mul_bits n₃ ((2:ℤ)^k) (b+3) (k+1) hn₃ (by omega)
    omega
  have hnd : n_d.natAbs.size ≤ b+k+d+5 := by
    dsimp only [n_d]
    have h := gaussian_integer_mul_bits ((2:ℤ)^d) nₖ (d+1) (b+k+4) (by omega) hnₖ
    omega
  have htwoB : (2*(2:ℕ)^b).size=b+2 := by
    have hpow : 2*(2:ℕ)^b=2^(b+1) := by rw [pow_succ]; omega
    rw [hpow,Nat.size_pow]
  have hden : den.size ≤ b+k+3 := by
    have h := gaussian_integer_mul_bits (2*(2:ℕ)^b:ℕ) (m+1:ℕ)
      (b+2) (k+1) (by simpa only [Int.natAbs_natCast] using htwoB.le)
      (by simpa only [Int.natAbs_natCast] using huS)
    simpa only [←Nat.cast_mul,Int.natAbs_natCast,den] using
      h.trans (by omega)
  have hbS : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hkiS : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hdiS : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2bS : (2*b).size ≤ 2*b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hDfee := r_nat_mul_fee 4 Q W hW1 (by change 3 ≤ 4*W; dsimp [W]; omega)
    (by rw [hQs]; dsimp [W]; omega)
  have hSquareFee := r_int_mul_fee z z W hW1 (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hThreeFee := r_int_mul_fee 3 z W hW1 (by change 2 ≤ 4*W; dsimp [W]; omega) (by dsimp [W]; omega)
  have hNumeratorFee := r_int_mul_fee n₃ ((2:ℤ)^k) W hW1
    (by dsimp [W]; omega) (by rw [hkS]; dsimp [W]; omega)
  have hDividendFee := r_int_mul_fee ((2:ℤ)^d) nₖ W hW1
    (by rw [hdS]; dsimp [W]; omega) (by dsimp [W]; omega)
  have hDenFee := r_nat_mul_fee (2*(2:ℕ)^b) (m+1) W hW1
    (by rw [htwoB]; dsimp [W]; omega) (by dsimp [W]; omega)
  have hDivFee := r_int_div_fee n_d den W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hRoot := q1_root_scan_charge A D k
  have hRootBox : (q1RootScan A D k).charge ≤ 331776*W^3 := by
    have hw : A.size+D.size+k+8 ≤ 9*W := by dsimp [W]; omega
    have hk : k+1 ≤ W := by dsimp [W]; omega
    have hs := Nat.pow_le_pow_left hw 2
    calc
      _ ≤ 4096*(k+1)*(A.size+D.size+k+8)^2 := hRoot
      _ ≤ 4096*W*(9*W)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hk) hs
      _ = _ := by ring
  have hLinear : 4*(b.size+b.size+2)+(2*b)+(2*b).size+3+
      ((z*z).natAbs.size+1)+4*(D.size+(z*z).toNat.size+2)+
      4*(m.size+1+2)+(b+b.size+3)+(k+k.size+3)+(d+d.size+3)+
      ((2:ℕ)^k).size+1+((2:ℕ)^d).size+1+
      4*(((2:ℕ)^b).size+((2:ℕ)^b).size+2) ≤ 1024*W := by
    rw [Nat.size_pow,Nat.size_pow,Nat.size_pow]
    dsimp [W]
    omega
  have hW2 : W^2 ≤ W^3 := pow_le_pow_right₀ hW1 (by decide : 2 ≤ 3)
  have hW3 : W ≤ W^3 := by simpa only [pow_one] using pow_le_pow_right₀ hW1 (by decide : 1 ≤ 3)
  simp only [q1DyadicRScan,gaussianScanNatAdd,gaussianScanNatSub,gaussianScanIntToNat,
    gaussianScanNatCast,gaussian_scan_nat_mul_value,gaussian_scan_int_mul_value,
    gaussian_scan_pow2_value,Nat.cast_pow,Nat.cast_ofNat]
  rw [show b+b=2*b by omega]
  have hbb : (2:ℕ)^b+(2:ℕ)^b=2*(2:ℕ)^b := by omega
  rw [hbb]
  simp only [gaussianScanNatPow2,Nat.size_one]
  dsimp only [W,Q,D,A,m,n₃,nₖ,n_d,den] at hDfee hSquareFee hThreeFee hNumeratorFee hDividendFee hDenFee hDivFee hRootBox hLinear hW2 hW3
  nlinarith only [hDfee,hSquareFee,hThreeFee,hNumeratorFee,hDividendFee,hDenFee,
    hDivFee,hRootBox,hLinear,hW2,hW3]

end QuantumAlgorithmResearch.RitzQuantumAccess
