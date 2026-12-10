module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceArithmeticData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceRational
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Exact Gaussian source arithmetic with original-operand quartic budgets -/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianStructural


theorem rational_mul_value (a b : ℚ) :
    (BinomialStructural.ratMul a b).value = a*b :=
  (BinomialStructural.rational_interfaces a b).1

theorem rational_add_value (a b : ℚ) :
    (BinomialStructural.ratAdd a b).value = a+b :=
  (BinomialStructural.rational_interfaces a b).2.2.1

theorem rational_sub_value (a b : ℚ) :
    (BinomialStructural.ratSub a b).value = a-b :=
  (BinomialStructural.rational_interfaces a b).2.2.2.1

@[simp] theorem add_value (x y : GaussianRational) : (add x y).value=x+y := by
  dsimp only [add]
  simp only [rational_add_value]
  rfl

@[simp] theorem conj_value (x : GaussianRational) : (conj x).value=star x := by
  dsimp only [conj]
  rw [rational_sub_value]
  ext <;> simp

@[simp] theorem mul_value (x y : GaussianRational) : (mul x y).value=x*y := by
  dsimp only [mul]
  simp only [rational_mul_value,rational_sub_value,rational_add_value]
  ext <;> simp
  ring

theorem component_widths (z : GaussianRational) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.re).size ≤ (compactGaussianHeight z).size ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.im).size ≤ (compactGaussianHeight z).size :=
  ⟨Nat.size_le_size (le_max_left _ _),Nat.size_le_size (le_max_right _ _)⟩

/-- This is a bound on the intermediate rational child, before Gaussian assembly. -/
theorem rational_product_width (a b : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (BinomialStructural.ratMul a b).value).size ≤
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size := by
  rw [BinomialStructural.ratMul_value,BinomialErased.ratMul_eq]
  exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits a b).2.1

private theorem rational_bound (a b : ℚ) (w : ℕ)
    (ha : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size ≤ w) (hb : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size ≤ w)
    (r : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ)
    (hr : r ∈ [BinomialStructural.ratMul a b,BinomialStructural.ratDiv a b,
      BinomialStructural.ratAdd a b,BinomialStructural.ratSub a b]) :
    r.cells ≤ r.work ∧ r.work ≤ 2000000000*(w+1)^4 := by
  have h := (BinomialStructural.rational_interfaces a b).2.2.2.2 r hr
  refine ⟨h.1,h.2.trans ?_⟩
  gcongr
  exact max_le ha hb

theorem add_bound (x y : GaussianRational) (w : ℕ)
    (hx : (compactGaussianHeight x).size ≤ w)
    (hy : (compactGaussianHeight y).size ≤ w) : SourceBound (add x y) w := by
  have xw := component_widths x
  have yw := component_widths y
  have re := rational_bound x.re y.re w (by omega) (by omega)
    (BinomialStructural.ratAdd x.re y.re) (by simp)
  have im := rational_bound x.im y.im w (by omega) (by omega)
    (BinomialStructural.ratAdd x.im y.im) (by simp)
  have hp : 0 < (w+1)^4 := by positivity
  dsimp only [SourceBound,workCap,add]
  constructor <;> omega

theorem conj_bound (x : GaussianRational) (w : ℕ) (hw : 1 ≤ w)
    (hx : (compactGaussianHeight x).size ≤ w) : SourceBound (conj x) w := by
  have xw := component_widths x
  have hz : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (0 : ℚ)).size=1 := by decide +kernel
  have im := rational_bound 0 x.im w (by omega) (by omega)
    (BinomialStructural.ratSub 0 x.im) (by simp)
  have hp : 0 < (w+1)^4 := by positivity
  dsimp only [SourceBound,workCap,conj]
  constructor <;> omega

/-- All six rational children are charged, including normalization after cancellation. -/
theorem mul_bound (x y : GaussianRational) (w : ℕ)
    (hx : (compactGaussianHeight x).size ≤ w)
    (hy : (compactGaussianHeight y).size ≤ w) : SourceBound (mul x y) w := by
  have xw := component_widths x
  have yw := component_widths y
  have ac := rational_bound x.re y.re w (by omega) (by omega)
    (BinomialStructural.ratMul x.re y.re) (by simp)
  have bd := rational_bound x.im y.im w (by omega) (by omega)
    (BinomialStructural.ratMul x.im y.im) (by simp)
  have ad := rational_bound x.re y.im w (by omega) (by omega)
    (BinomialStructural.ratMul x.re y.im) (by simp)
  have bc := rational_bound x.im y.re w (by omega) (by omega)
    (BinomialStructural.ratMul x.im y.re) (by simp)
  have acw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (BinomialStructural.ratMul x.re y.re).value).size ≤ 2*w :=
    (rational_product_width x.re y.re).trans (by omega)
  have bdw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (BinomialStructural.ratMul x.im y.im).value).size ≤ 2*w :=
    (rational_product_width x.im y.im).trans (by omega)
  have adw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (BinomialStructural.ratMul x.re y.im).value).size ≤ 2*w :=
    (rational_product_width x.re y.im).trans (by omega)
  have bcw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (BinomialStructural.ratMul x.im y.re).value).size ≤ 2*w :=
    (rational_product_width x.im y.re).trans (by omega)
  have re := rational_bound _ _ (2*w) acw bdw
    (BinomialStructural.ratSub (BinomialStructural.ratMul x.re y.re).value
      (BinomialStructural.ratMul x.im y.im).value) (by simp)
  have im := rational_bound _ _ (2*w) adw bcw
    (BinomialStructural.ratAdd (BinomialStructural.ratMul x.re y.im).value
      (BinomialStructural.ratMul x.im y.re).value) (by simp)
  have hp : (2*w+1)^4 ≤ 16*(w+1)^4 := by
    calc
      (2*w+1)^4 ≤ (2*(w+1))^4 := by gcongr; omega
      _ = 16*(w+1)^4 := by ring
  have hp0 : 0 < (w+1)^4 := by positivity
  dsimp only [SourceBound,workCap,mul]
  constructor <;> omega

/-- Exact values and one uniform source bound, from only the two original widths. -/
theorem arithmetic_spec (x y : GaussianRational) (w : ℕ) (hw : 1 ≤ w)
    (hx : (compactGaussianHeight x).size ≤ w)
    (hy : (compactGaussianHeight y).size ≤ w) :
    (add x y).value=x+y ∧ (conj x).value=star x ∧ (mul x y).value=x*y ∧
    SourceBound (add x y) w ∧ SourceBound (conj x) w ∧ SourceBound (mul x y) w :=
  ⟨add_value x y,conj_value x,mul_value x y,
    add_bound x y w hx hy,conj_bound x w hw hx,mul_bound x y w hx hy⟩

theorem source_bound_mono {r : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational} {u w : ℕ}
    (h : SourceBound r u) (huw : u ≤ w) : SourceBound r w := by
  refine ⟨h.1,h.2.trans ?_⟩
  unfold workCap
  gcongr

end QuantumAlgorithmResearch.MultivarNorm.GaussianStructural
