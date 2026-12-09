module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! # Certified finite dyadic square roots

The executable quotient is a natural-number quotient. Its integer square-root
bracket is transported to the reals only after clearing the integer divisor.
The source-length grid guarantees positive output and relative error for every
positive rational n/d, without an upper bound on that rational. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The actual integer quotient and square root give an exact, strict bracket.
No identification of natural division with real division is used. -/
theorem boundary_cayley_sqrt_integer_bracket (n d s : ℕ) (hd : 0 < d) :
    let r := boundaryCayleySqrtRun n d s
    r.word^2*d ≤ n*2^(2*r.precision) ∧
      n*2^(2*r.precision) < (r.word+1)^2*d := by
  dsimp [boundaryCayleySqrtRun]
  constructor
  · exact (Nat.le_div_iff_mul_le hd).1 (Nat.sqrt_le' _)
  · exact (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_sqrt' _)

/-- Complete finite-output local G1: the actual word is positive, brackets the
scaled input exactly, and decodes to a positive lower approximation with the
stated strong relative error. This includes n/d greater than one. -/
theorem boundary_cayley_sqrt_certificate :
    ∀ n d s : ℕ, 0 < n → 0 < d →
      let r := boundaryCayleySqrtRun n d s
      r.precision = s+d.size+4 ∧
      0 < r.word ∧
      r.word^2*d ≤ n*2^(2*r.precision) ∧
      n*2^(2*r.precision) < (r.word+1)^2*d ∧
      0 < boundaryCayleySqrtValue r ∧
      boundaryCayleySqrtValue r ≤ Real.sqrt ((n : ℝ)/d) ∧
      Real.sqrt ((n : ℝ)/d)-boundaryCayleySqrtValue r <
        Real.sqrt ((n : ℝ)/d)/(2:ℝ)^(s+4) := by
  intro n d s hn hd
  let B := s+d.size+4
  let w := Nat.sqrt (n*2^(2*B)/d)
  have hbracket := boundary_cayley_sqrt_integer_bracket n d s hd
  change w^2*d ≤ n*2^(2*B) ∧ n*2^(2*B) < (w+1)^2*d at hbracket
  have hgrid : d ≤ n*2^(2*B) := by
    calc
      d ≤ 2^d.size := (Nat.lt_size_self d).le
      _ ≤ 2^(2*B) := Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)
      _ ≤ n*2^(2*B) := le_mul_of_one_le_left (by positivity) hn
  have hw : 0 < w := Nat.sqrt_pos.2 (Nat.div_pos hgrid hd)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hE : (0:ℝ) < (2:ℝ)^B := by positivity
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hlo : (w:ℝ)^2*d ≤ n*((2:ℝ)^B)^2 := by
    have h : (w:ℝ)^2*d ≤ n*(2:ℝ)^(2*B) := by exact_mod_cast hbracket.1
    simpa only [pow_mul, mul_comm 2 B] using h
  have hhi : (n:ℝ)*((2:ℝ)^B)^2 < ((w:ℝ)+1)^2*d := by
    have h : (n:ℝ)*(2:ℝ)^(2*B) < ((w:ℝ)+1)^2*d := by
      exact_mod_cast hbracket.2
    simpa only [pow_mul, mul_comm 2 B] using h
  have hvalue : 0 < (w:ℝ)/(2:ℝ)^B := div_pos hwR hE
  have hvalue_le : (w:ℝ)/(2:ℝ)^B ≤ Real.sqrt ((n:ℝ)/d) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    exact (div_le_div_iff₀ (sq_pos_of_pos hE) hdR).2 hlo
  have hupper : Real.sqrt ((n:ℝ)/d) < ((w:ℝ)+1)/(2:ℝ)^B := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).2
    rw [div_pow]
    exact (div_lt_div_iff₀ hdR (sq_pos_of_pos hE)).2 hhi
  have hstep : Real.sqrt ((n:ℝ)/d)-(w:ℝ)/(2:ℝ)^B < 1/(2:ℝ)^B := by
    rw [add_div] at hupper
    linarith only [hupper]
  have hbaseNat : d ≤ n*(2^d.size)^2 := by
    calc
      d ≤ 2^d.size := (Nat.lt_size_self d).le
      _ ≤ (2^d.size)^2 := by
        have hp : 1 ≤ (2:ℕ)^d.size := Nat.one_le_pow _ _ (by decide)
        simpa only [pow_two] using
          (le_mul_of_one_le_right (Nat.zero_le (2^d.size)) hp)
      _ ≤ n*(2^d.size)^2 := le_mul_of_one_le_left (by positivity) hn
  have hbase : 1/(2:ℝ)^d.size ≤ Real.sqrt ((n:ℝ)/d) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow]
    apply (div_le_div_iff₀ (by positivity) hdR).2
    simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (show (d:ℝ) ≤ ((n*(2^d.size)^2 : ℕ):ℝ) by exact_mod_cast hbaseNat)
  have hrelative : 1/(2:ℝ)^B ≤ Real.sqrt ((n:ℝ)/d)/(2:ℝ)^(s+4) := by
    calc
      1/(2:ℝ)^B = (1/(2:ℝ)^d.size)/(2:ℝ)^(s+4) := by
        rw [div_div, ← pow_add]
        congr 2
        dsimp [B]
        omega
      _ ≤ Real.sqrt ((n:ℝ)/d)/(2:ℝ)^(s+4) :=
        div_le_div_of_nonneg_right hbase (by positivity)
  change B = B ∧ 0 < w ∧ w^2*d ≤ n*2^(2*B) ∧
    n*2^(2*B) < (w+1)^2*d ∧
    0 < (w:ℝ)/(2:ℝ)^B ∧
    (w:ℝ)/(2:ℝ)^B ≤ Real.sqrt ((n:ℝ)/d) ∧
    Real.sqrt ((n:ℝ)/d)-(w:ℝ)/(2:ℝ)^B <
      Real.sqrt ((n:ℝ)/d)/(2:ℝ)^(s+4)
  exact ⟨rfl, hw, hbracket.1, hbracket.2, hvalue, hvalue_le, hstep.trans_le hrelative⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
