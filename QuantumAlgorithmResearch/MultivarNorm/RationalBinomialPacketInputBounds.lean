module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramPacketSize
public import Mathlib.Data.Rat.Lemmas
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Source heights and complete target-payload bounds

The original rational inputs control the saved program and its normalization beta.
Exactly zero coupling denominators remain included. Payload bounds are not operation costs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem division_den (a b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a/b).den ≤ a.den*b.den := by
  by_cases hb : b=0
  · subst b
    simp only [div_zero,Rat.den_zero,Nat.mul_one]
    exact a.den_pos
  have hnum : b.num.natAbs ≤ b.den := by
    have hd : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
    have hn : |(b.num : ℚ)|/(b.den : ℚ) ≤ 1 := by
      rw [← abs_of_pos hd,← abs_div,b.num_div_den,abs_of_nonneg hb0]
      exact hb1
    have hh := (div_le_one hd).1 hn
    have hh' : (b.num.natAbs : ℚ) ≤ b.den := by simpa using hh
    exact_mod_cast hh'
  have hdiv := Nat.le_of_dvd (Nat.mul_pos a.den_pos (b⁻¹).den_pos) (Rat.mul_den_dvd a b⁻¹)
  rw [Rat.den_inv_of_ne_zero hb] at hdiv
  have ha : (a/b).den ≤ a.den*b.num.natAbs := by simpa only [div_eq_mul_inv] using hdiv
  exact ha.trans (Nat.mul_le_mul_left a.den hnum)

/-- Near-zero defects cannot require more denominator bits than the exact rational input allows. -/
theorem binomial_coupling_den_bound (t : ℚ) (d : ℚ × ℚ) (ht : t^2 ≤ 1) :
    binomialScalarInputDen (binomialRationalCoupling t d) ≤ (d.1.den*d.2.den)*t.den^4 := by
  have hb0 : (0 : ℚ) ≤ 1-t^2 := by linarith
  have hb1 : (1-t^2 : ℚ) ≤ 1 := by nlinarith [sq_nonneg t]
  have hdiv : (1-t^2).den ∣ (t*t).den := by simp [pow_two]
  have hdiv' : (1-t^2).den ∣ t.den^2 :=
    hdiv.trans (by simpa [pow_two] using Rat.mul_den_dvd t t)
  have hbden := Nat.le_of_dvd (pow_pos t.den_pos 2) hdiv'
  have h1 := (division_den d.1 (1-t^2) hb0 hb1).trans (Nat.mul_le_mul_left d.1.den hbden)
  have h2 := (division_den d.2 (1-t^2) hb0 hb1).trans (Nat.mul_le_mul_left d.2.den hbden)
  change (d.1/(1-t^2)).den*(d.2/(1-t^2)).den ≤ _
  calc
    _ ≤ (d.1.den*t.den^2)*(d.2.den*t.den^2) := Nat.mul_le_mul h1 h2
    _ = (d.1.den*d.2.den)*t.den^4 := by ring

/-- Whole program payload is bounded using original t/d/u denominators, not an inverse gap value. -/
theorem binomial_program_input_bits (t : ℚ) (d u : ℚ × ℚ) (η : ℚ)
    (hu : ‖rationalBinomialComplex u‖ ≤ 1)
    (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1) :
    (binomialProgramPacket t d u η).bits ≤ 47+25*(binomialScalarPrecisionGrid η).size+
      8*((u.1.den*u.2.den).size+((d.1.den*d.2.den)*t.den^4).size+t.den.size) := by
  have ht : t^2 ≤ 1 := by
    have htr : (t : ℝ)^2 ≤ 1 := by nlinarith [norm_nonneg (rationalBinomialComplex d)]
    exact_mod_cast htr
  have hs := Nat.size_le_size (binomial_coupling_den_bound t d ht)
  have hb := binomial_program_packet_bits t d u η hu hd
  dsimp only [binomialScalarInputDen] at hb
  dsimp only [binomialScalarInputDen] at hs
  omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem height_pos (q : ℚ) : 1 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q :=
  q.den_pos.trans_le (le_max_right _ _)

private theorem height_repr (q : ℚ) (n d : ℤ) (hd : d ≠ 0)
    (hq : q = (n : ℚ)/(d : ℚ)) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q ≤ max n.natAbs d.natAbs := by
  obtain ⟨c,hn,he⟩ := Rat.num_den_mk hd (by simpa only [Rat.divInt_eq_div] using hq)
  have hc : c ≠ 0 := by intro hz; apply hd; simpa [hz] using he
  have hp : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
  have hn' : n.natAbs = c.natAbs*q.num.natAbs := by rw [hn,Int.natAbs_mul]
  have hd' : d.natAbs = c.natAbs*q.den := by rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  apply max_le
  · exact (by nlinarith [Nat.mul_le_mul_right q.num.natAbs hp] :
      q.num.natAbs ≤ n.natAbs).trans (le_max_left _ _)
  · exact (by nlinarith [Nat.mul_le_mul_right q.den hp] :
      q.den ≤ d.natAbs).trans (le_max_right _ _)

private theorem height_mul (a b : ℚ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a*b) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b := by
  have h := height_repr (a*b) (a.num*b.num) ((a.den : ℤ)*b.den)
    (by positivity) (by push_cast; rw [mul_div_mul_comm,a.num_div_den,b.num_div_den])
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact h.trans (max_le
    (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)))

private theorem height_add (a b : ℚ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a+b) ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b) := by
  have h := height_repr (a+b) (a.num*b.den+(a.den : ℤ)*b.num) ((a.den : ℤ)*b.den)
    (by positivity) (by simpa only [Rat.divInt_eq_div] using Rat.add_num_den a b)
  have hn := Int.natAbs_add_le (a.num*b.den) ((a.den : ℤ)*b.num)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h hn
  have h1 := Nat.mul_le_mul (le_max_left a.num.natAbs a.den) (le_max_right b.num.natAbs b.den)
  have h2 := Nat.mul_le_mul (le_max_right a.num.natAbs a.den) (le_max_left b.num.natAbs b.den)
  have h3 := Nat.mul_le_mul (le_max_right a.num.natAbs a.den) (le_max_right b.num.natAbs b.den)
  exact h.trans (max_le (by dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]; omega) (by dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]; omega))

private theorem height_neg (a : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (-a) = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a := by
  simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]

private theorem height_abs (a : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight |a| = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,height_neg]

private theorem height_inv (a : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a⁻¹ ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a := by
  by_cases ha : a = 0
  · subst a; simp
  have hn : a.num ≠ 0 := Rat.num_ne_zero.mpr ha
  have he : a⁻¹ = (a.den : ℚ)/(a.num : ℚ) := by
    conv_lhs => rw [← a.num_div_den,inv_div]
  have h := height_repr a⁻¹ (a.den : ℤ) a.num hn (by exact_mod_cast he)
  simpa only [Int.natAbs_natCast,max_comm,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight] using h

private theorem size_product (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

private theorem bits_mul (a b : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a*b)).size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size :=
  (Nat.size_le_size (height_mul a b)).trans (size_product _ _)

private theorem size_double (n : ℕ) : (2*n).size ≤ 1+n.size := by
  apply Nat.size_le.mpr
  calc
    2*n < 2*2^n.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self n) (by decide)
    _ = 2^(1+n.size) := by rw [pow_add]; rfl

private theorem bits_add (a b : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a+b)).size ≤ 1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size := by
  have h := (Nat.size_le_size (height_add a b)).trans (size_double _)
  have hh := size_product (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a) (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b)
  omega

private theorem bits_div (a b : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a/b)).size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size := by
  have h := bits_mul a b⁻¹
  have hi := Nat.size_le_size (height_inv b)
  rw [← div_eq_mul_inv] at h
  omega

private theorem bits_sq (a : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a^2)).size ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size := by
  simpa only [pow_two,two_mul] using bits_mul a a

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem height_nat (n : ℕ) (hn : 0 < n) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (n : ℚ) = n := by
  have h1 : 1 ≤ n := by omega
  simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight,max_eq_left h1]

private theorem value_le_height (q : ℚ) : |q| ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q : ℚ) := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have he : |q| = (q.num.natAbs : ℚ)/(q.den : ℚ) := by
    conv_lhs => rw [← q.num_div_den,abs_div]
    simp
  rw [he]
  exact (div_le_self (by positivity) hd).trans (by exact_mod_cast le_max_left q.num.natAbs q.den)

private theorem floor_height (q : ℚ) : ⌊q⌋₊ ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q := by
  have h := Nat.floor_mono ((le_abs_self q).trans (value_le_height q))
  simpa using h

private theorem grid_bits (q : ℚ) : (⌈q⌉₊+1).size ≤ 1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := by
  have h : ⌈q⌉₊ ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q := Nat.ceil_le.mpr
    ((le_abs_self q).trans (value_le_height q))
  have hp := height_pos q
  exact (Nat.size_le_size (by omega : ⌈q⌉₊+1 ≤
    2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q)).trans
    (size_double _)

private theorem bits_sub (a b : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (a-b)).size ≤ 1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size := by
  simpa only [sub_eq_add_neg,height_neg] using bits_add a (-b)

private theorem sqrt_bits (q : ℚ) (N : ℕ) (hN : 0 < N) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialSqrtDown q N)).size ≤
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+2*N.size := by
  let m : ℕ := ⌊q*(N : ℚ)^2⌋₊
  let k := Nat.sqrt m
  have hn := height_pos q
  have hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ((N : ℚ)^2) ≤ N*N := by
    simpa only [pow_two,height_nat N hN] using height_mul (N : ℚ) (N : ℚ)
  have hm : m ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q*(N*N) :=
    (floor_height _).trans ((height_mul _ _).trans (Nat.mul_le_mul_left _ hs))
  have hk : k ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q*(N*N) := (Nat.sqrt_le_self m).trans hm
  have hd : N ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q*(N*N) := by
    have h1 : N ≤ N*N := by nlinarith
    exact h1.trans (by nlinarith [Nat.mul_le_mul_right (N*N) hn])
  have hr := height_repr ((k : ℚ)/N) (k : ℤ) (N : ℤ) (by exact_mod_cast hN.ne') rfl
  simp only [Int.natAbs_natCast] at hr
  have h := Nat.size_le_size (hr.trans (max_le hk hd))
  have h1 := size_product (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q) (N*N)
  have h2 := size_product N N
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ((k : ℚ)/N)).size ≤ _
  omega

private theorem source_grid_bits (q : ℚ) :
    (rationalBinomialGrid q).size ≤ 6+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := by
  have h1 := bits_add 1 q
  have h2 := bits_mul 4 (1+q)
  have h3 := bits_div (4*(1+q)) q
  have h4 := grid_bits (4*(1+q)/q)
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have b4 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (4 : ℚ)).size = 3 := by decide
  change (⌈4*(1+q)/q⌉₊+1).size ≤ _
  omega

private theorem precision_grid_bits (η : ℚ) :
    (binomialScalarPrecisionGrid η).size ≤ 5+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size := by
  have h1 := bits_sq η
  have h2 := bits_div 12 (η^2)
  have h3 := grid_bits (12/η^2)
  have b12 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (12 : ℚ)).size = 4 := by decide
  change (⌈12/η^2⌉₊+1).size ≤ _
  omega

private theorem bits_le_payload (q : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ≤ binomialRatPayload q := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem payload_le_bits (q : ℚ) : binomialRatPayload q ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1 := by
  have hn := Nat.size_le_size (le_max_left q.num.natAbs q.den)
  have hd := Nat.size_le_size (le_max_right q.num.natAbs q.den)
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
  omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem upper_bits (c : ℚ × ℚ) (ε : ℚ) (L : ℕ)
    (ha : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size ≤ L) (hb : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size ≤ L)
    (hN : (rationalBinomialGrid ε).size ≤ 16+4*L) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexUpper c ε)).size ≤ 54+22*L := by
  let s := rationalBinomialComplexSize c
  let q := rationalBinomialComplexSquare c/s^2
  let N := rationalBinomialGrid ε
  have hNp : 0 < N := by unfold N rationalBinomialGrid; omega
  have hs : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight s).size ≤ 1+2*L := by
    have h := bits_add |c.1| |c.2|
    rw [height_abs,height_abs] at h
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (|c.1|+|c.2|)).size ≤ _
    omega
  have hsq : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexSquare c)).size ≤ 1+4*L := by
    have h1 := bits_sq c.1
    have h2 := bits_sq c.2
    have h3 := bits_add (c.1^2) (c.2^2)
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (c.1^2+c.2^2)).size ≤ _
    omega
  have hq : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ≤ 3+8*L := by
    have h1 := bits_sq s
    have h2 := bits_div (rationalBinomialComplexSquare c) (s^2)
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexSquare c/s^2)).size ≤ _
    omega
  have hr := sqrt_bits q N hNp
  have hi := bits_div 1 (N : ℚ)
  rw [height_nat N hNp] at hi
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have hsum := bits_add (rationalBinomialSqrtDown q N) (1/(N : ℚ))
  have hp := bits_mul s (rationalBinomialSqrtDown q N+1/(N : ℚ))
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (s*(rationalBinomialSqrtDown q N+1/(N : ℚ)))).size ≤ _
  change N.size ≤ _ at hN
  omega

/-- Original input bounds propagate through the actual generator, including totalized divisions. -/
theorem binomial_source_height_bits (d z : ℚ × ℚ) (τ η : ℚ) :
    let L := binomialTargetInputBits d z τ η
    let ε := rationalBinomialComplexSlack τ
    let N := rationalBinomialGrid ε
    let β := rationalBinomialComplexScale d z τ
    let t := rationalBinomialComplexAmplitude d z τ
    let u := rationalBinomialComplexInternal d z τ
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size ≤ 5+2*L ∧ N.size ≤ 16+4*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexUpper d ε)).size ≤ 54+22*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexUpper z ε)).size ≤ 54+22*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight β).size ≤ 118+46*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight t).size ≤ 206+76*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (d.1/β)).size ≤ 118+47*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (d.2/β)).size ≤ 118+47*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.1).size ≤ 532+199*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.2).size ≤ 532+199*L := by
  let L := binomialTargetInputBits d z τ η
  let ε := rationalBinomialComplexSlack τ
  let N := rationalBinomialGrid ε
  let D := rationalBinomialComplexUpper d ε
  let Z := rationalBinomialComplexUpper z ε
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  have hd1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hd2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hτ : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have b2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (2 : ℚ)).size = 2 := by decide
  have b4 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (4 : ℚ)).size = 3 := by decide
  have hε : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size ≤ 5+2*L := by
    have h1 := bits_add 1 τ
    have h2 := bits_mul 4 (1+τ)
    have h3 := bits_div τ (4*(1+τ))
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (τ/(4*(1+τ)))).size ≤ _
    omega
  have hN : N.size ≤ 16+4*L := by
    have h := source_grid_bits ε
    change N.size ≤ _ at h
    omega
  have hNp : 0 < N := by unfold N rationalBinomialGrid; omega
  have hD := upper_bits d ε L hd1 hd2 hN
  have hZ := upper_bits z ε L hz1 hz2 hN
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D).size ≤ _ at hD
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z).size ≤ _ at hZ
  have hβ : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight β).size ≤ 118+46*L := by
    have h1 := bits_add 1 ε
    have h2 := bits_div |Z| 2
    have h3 := bits_add |D| (|Z|/2)
    have h4 := bits_mul (1+ε) (|D|+|Z|/2)
    rw [height_abs] at h2 h3
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ((1+ε)*(|D|+|Z|/2))).size ≤ _
    omega
  have ht : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight t).size ≤ 206+76*L := by
    have h1 := bits_div |D| β
    rw [height_abs] at h1
    have h2 := bits_sub 1 (|D|/β)
    have h3 := sqrt_bits (1-|D|/β) N hNp
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialSqrtDown (1-|D|/β) N)).size ≤ _
    omega
  have hδ1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (d.1/β)).size ≤ 118+47*L := by
    have h := bits_div d.1 β
    omega
  have hδ2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (d.2/β)).size ≤ 118+47*L := by
    have h := bits_div d.2 β
    omega
  have ha : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (2*β*t^2)).size ≤ 532+198*L := by
    have h1 := bits_mul 2 β
    have h2 := bits_sq t
    have h3 := bits_mul (2*β) (t^2)
    omega
  have hu1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (z.1/(2*β*t^2))).size ≤ 532+199*L := by
    have h := bits_div z.1 (2*β*t^2)
    omega
  have hu2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (z.2/(2*β*t^2))).size ≤ 532+199*L := by
    have h := bits_div z.2 (2*β*t^2)
    omega
  exact ⟨hε,hN,hD,hZ,hβ,ht,hδ1,hδ2,hu1,hu2⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem denominator_bits (q : ℚ) : q.den.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size :=
  Nat.size_le_size (le_max_right _ _)

/-- The entire saved target, beta included, has linear payload in the original input bits.
This bounds integer storage, not integer-operation runtime or a finite gate-set compilation. -/
theorem binomial_target_input_bits (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    (binomialTargetPacket d z τ η).bits ≤ 20000+7200*binomialTargetInputBits d z τ η := by
  let L := binomialTargetInputBits d z τ η
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  let δ : ℚ × ℚ := (d.1/β,d.2/β)
  let a := binomialRationalCoupling t δ
  obtain ⟨_,_,_,_,hβ,ht,hδ1,hδ2,hu1,hu2⟩ := binomial_source_height_bits d z τ η
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight β).size ≤ 118+46*L at hβ
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight t).size ≤ 206+76*L at ht
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight δ.1).size ≤ 118+47*L at hδ1
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight δ.2).size ≤ 118+47*L at hδ2
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.1).size ≤ 532+199*L at hu1
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.2).size ≤ 532+199*L at hu2
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have hs := bits_sq t
  have hd := bits_sub 1 (t^2)
  have ha1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a.1).size ≤ 532+199*L := by
    have h := bits_div δ.1 (1-t^2)
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (δ.1/(1-t^2))).size ≤ _
    omega
  have ha2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a.2).size ≤ 532+199*L := by
    have h := bits_div δ.2 (1-t^2)
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (δ.2/(1-t^2))).size ≤ _
    omega
  have hη : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hM := precision_grid_bits η
  have hu1d := (denominator_bits u.1).trans hu1
  have hu2d := (denominator_bits u.2).trans hu2
  have ha1d := (denominator_bits a.1).trans ha1
  have ha2d := (denominator_bits a.2).trans ha2
  have htd := (denominator_bits t).trans ht
  have hud := size_product u.1.den u.2.den
  have had := size_product a.1.den a.2.den
  have hpayload := payload_le_bits β
  obtain ⟨_,_,hun,hdn,_⟩ := rational_binomial_complex_parameters d z τ hτ hc
  have he : rationalBinomialComplex δ = rationalBinomialComplex d/(β : ℂ) := by
    dsimp [δ,rationalBinomialComplex]
    push_cast
    ring
  have hp := binomial_program_packet_bits t δ u η hun (by rw [he]; exact hdn)
  change (binomialProgramPacket t δ u η).bits ≤
    47+25*(binomialScalarPrecisionGrid η).size+8*((u.1.den*u.2.den).size+(a.1.den*a.2.den).size+t.den.size) at hp
  change binomialRatPayload β+(binomialProgramPacket t δ u η).bits ≤ 20000+7200*L
  omega

open Matrix

/-- A single saved record simultaneously carries the original-query semantics, scale and payload. -/
theorem binomial_target_packet_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let p := binomialTargetPacket d z τ η
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    p.bits ≤ 20000+7200*binomialTargetInputBits d z τ η ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have hscale := binomial_target_packet_scale d z τ η hτ hc
  exact ⟨binomial_target_input_bits d z τ η hτ hc,hscale.1,hscale.2.1,hscale.2.2,
    binomial_target_packet_circuit d z τ η hτ hc hη S A U hU hs⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Expose the existing precision-grid estimate for executed root consumers. -/
theorem binomial_precision_grid_input_bits (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialScalarPrecisionGrid η).size ≤ 5+2*binomialTargetInputBits d z τ η := by
  have hη : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size ≤ binomialTargetInputBits d z τ η :=
    (bits_le_payload _).trans (by unfold binomialTargetInputBits; omega)
  have h := precision_grid_bits η
  omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem norm_floor_bits (c : ℚ × ℚ) (N L : ℕ) (hN : 0 < N)
    (hNs : N.size ≤ 16+4*L) (h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size ≤ L)
    (h2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size ≤ L) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (binomialNormFloorInput c N)).size ≤ 35+16*L := by
  have hsz := bits_add |c.1| |c.2|
  rw [height_abs,height_abs] at hsz
  have hsq1 := bits_sq c.1
  have hsq2 := bits_sq c.2
  have hsq := bits_add (c.1^2) (c.2^2)
  have hd := bits_sq (|c.1|+|c.2|)
  have hq := bits_div (c.1^2+c.2^2) ((|c.1|+|c.2|)^2)
  have hn := bits_sq (N : ℚ)
  rw [height_nat N hN] at hn
  have hp := bits_mul ((c.1^2+c.2^2)/(|c.1|+|c.2|)^2) ((N : ℚ)^2)
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (((c.1^2+c.2^2)/(|c.1|+|c.2|)^2)*(N : ℚ)^2)).size ≤ _
  omega

private theorem scalar_floor_bits (c : ℚ × ℚ) (M H : ℕ) (hM : 0 < M)
    (h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size ≤ H) (h2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size ≤ H) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (binomialScalarFloorInput c M)).size ≤ 3+4*H+2*M.size := by
  have hs1 := bits_sq c.1
  have hs2 := bits_sq c.2
  have hsum := bits_add (c.1^2) (c.2^2)
  have hsub := bits_sub 1 (c.1^2+c.2^2)
  have hn := bits_sq (M : ℚ)
  rw [height_nat M hM] at hn
  have hp := bits_mul (1-(c.1^2+c.2^2)) ((M : ℚ)^2)
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ((1-(c.1^2+c.2^2))*(M : ℚ)^2)).size ≤ _
  omega

/-- The six canonical operands are bounded from the original inputs, not supplied for free. -/
theorem binomial_target_floor_input_bits (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetFloorInputs d z τ η).length = 6 ∧
    ∀ p ∈ binomialTargetFloorInputs d z τ η,
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size ≤ 2141+800*binomialTargetInputBits d z τ η := by
  let L := binomialTargetInputBits d z τ η
  let ε := rationalBinomialComplexSlack τ
  let N := rationalBinomialGrid ε
  let M := binomialScalarPrecisionGrid η
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  let δ : ℚ × ℚ := (d.1/β,d.2/β)
  let a := binomialRationalCoupling t δ
  obtain ⟨_,hNs,hD,_,hβ,ht,hδ1,hδ2,hu1,hu2⟩ := binomial_source_height_bits d z τ η
  have hNp : 0 < N := by unfold N rationalBinomialGrid; omega
  have hMp : 0 < M := by unfold M binomialScalarPrecisionGrid; omega
  have hMs : M.size ≤ 5+2*L := binomial_precision_grid_input_bits d z τ η
  change N.size ≤ 16+4*L at hNs
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexUpper d ε)).size ≤ 54+22*L at hD
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight β).size ≤ 118+46*L at hβ
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight t).size ≤ 206+76*L at ht
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight δ.1).size ≤ 118+47*L at hδ1
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight δ.2).size ≤ 118+47*L at hδ2
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.1).size ≤ 532+199*L at hu1
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.2).size ≤ 532+199*L at hu2
  have hd1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hd2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hnd := norm_floor_bits d N L hNp hNs hd1 hd2
  have hnz := norm_floor_bits z N L hNp hNs hz1 hz2
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have hden : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1-t^2)).size ≤ 414+152*L := by
    have h1 := bits_sq t
    have h2 := bits_sub 1 (t^2)
    omega
  have ha1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a.1).size ≤ 532+199*L := by
    have h := bits_div δ.1 (1-t^2)
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (δ.1/(1-t^2))).size ≤ _
    omega
  have ha2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a.2).size ≤ 532+199*L := by
    have h := bits_div δ.2 (1-t^2)
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (δ.2/(1-t^2))).size ≤ _
    omega
  have hzero : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (0 : ℚ)).size ≤ 532+199*L := by
    have h : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (0 : ℚ)).size = 1 := by decide
    omega
  have hsfU := scalar_floor_bits u M (532+199*L) hMp hu1 hu2
  have hsfA := scalar_floor_bits a M (532+199*L) hMp ha1 ha2
  have hsfT := scalar_floor_bits (t,0) M (532+199*L) hMp (by dsimp; omega) hzero
  have htf : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ((1-|rationalBinomialComplexUpper d ε|/β)*(N : ℚ)^2)).size ≤
      206+76*L := by
    have h1 := bits_div |rationalBinomialComplexUpper d ε| β
    rw [height_abs] at h1
    have h2 := bits_sub 1 (|rationalBinomialComplexUpper d ε|/β)
    have h3 := bits_sq (N : ℚ)
    rw [height_nat N hNp] at h3
    have h4 := bits_mul (1-|rationalBinomialComplexUpper d ε|/β) ((N : ℚ)^2)
    omega
  refine ⟨rfl,?_⟩
  intro p hp
  change p ∈ [binomialNormFloorInput d N,binomialNormFloorInput z N,
    (1-|rationalBinomialComplexUpper d ε|/β)*(N : ℚ)^2,
    binomialScalarFloorInput u M,binomialScalarFloorInput a M,binomialScalarFloorInput (t,0) M] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size ≤ 2141+800*L
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The two actual ceil operands have linear height in the six original rational inputs. -/
theorem binomial_grid_operand_bits (d z : ℚ × ℚ) (τ η : ℚ) :
    let L := binomialTargetInputBits d z τ η
    let ε := rationalBinomialComplexSlack τ
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (4*(1+ε)/ε)).size ≤ 15+4*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (12/η^2)).size ≤ 4+2*L := by
  let L := binomialTargetInputBits d z τ η
  let ε := rationalBinomialComplexSlack τ
  have hε := (binomial_source_height_bits d z τ η).1
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size ≤ 5+2*L at hε
  have hη : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size ≤ L :=
    (bits_le_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have b1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have b4 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (4 : ℚ)).size = 3 := by decide
  have b12 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (12 : ℚ)).size = 4 := by decide
  have h1 := bits_add 1 ε
  have h2 := bits_mul 4 (1+ε)
  have h3 := bits_div (4*(1+ε)) ε
  have h4 := bits_sq η
  have h5 := bits_div 12 (η^2)
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (4*(1+ε)/ε)).size ≤ 15+4*L ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (12/η^2)).size ≤ 4+2*L
  constructor <;> omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Export the existing precision-grid width bound for later actual arithmetic consumers. -/
theorem binomial_precision_grid_height_bits (η : ℚ) :
    (binomialScalarPrecisionGrid η).size ≤ 5+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size :=
  precision_grid_bits η

end QuantumAlgorithmResearch.MultivarNorm
