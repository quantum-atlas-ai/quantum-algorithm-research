import QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! Locality transfer for the actual finite midpoint clocks.
The proof compares two evolutions on one ambient normed space; it neither
transfers a spectral gap to the cut nor supplies a quantum preparation circuit. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite uniform signed operator signal; its denominator is the actual cardinality. -/
def signal {C : Type*} [Fintype C] (w : C → ℝ) (F : C → E) : E :=
  (Fintype.card C : ℝ)⁻¹ • ∑ j, w j • F j

theorem signal_error {C : Type*} [Fintype C] [Nonempty C]
    (w : C → ℝ) (F G : C → E) (ζ : ℝ) (_hζ : 0 ≤ ζ)
    (hw : ∀ j, |w j| ≤ 1) (hFG : ∀ j, ‖F j - G j‖ ≤ ζ) :
    ‖signal w F - signal w G‖ ≤ ζ := by
  have hn : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  simp only [signal, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (inv_pos.mpr hn))]
  calc
    _ ≤ (Fintype.card C : ℝ)⁻¹ * ∑ j, ‖w j • (F j - G j)‖ := by
      apply mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card C : ℝ)⁻¹ * ∑ _j : C, ζ := by
      gcongr with j
      rw [norm_smul, Real.norm_eq_abs]
      calc |w j| * ‖F j - G j‖ ≤ 1 * ζ := by gcongr; exact hw j; exact hFG j
           _ = ζ := one_mul ζ
    _ = ζ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hn), one_mul]

/-- Actual midpoint in the unit interval. -/
def midpoint (N : ℕ) (j : Fin N) : ℝ := ((j : ℝ) + 1/2) / N

/-- The corresponding symmetric midpoint in [-2,2]. -/
def symmetricMidpoint (N : ℕ) (j : Fin N) : ℝ := 4 * midpoint N j - 2

theorem midpoint_bounds (N : ℕ) (hN : 0 < N) (j : Fin N) :
    0 ≤ midpoint N j ∧ midpoint N j ≤ 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hj : (j : ℝ) < N := by exact_mod_cast j.isLt
  constructor
  · dsimp [midpoint]; positivity
  · dsimp [midpoint]
    apply (div_le_one hn).mpr
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_iff.mpr j.isLt
    linarith

theorem symmetricMidpoint_abs (N : ℕ) (hN : 0 < N) (j : Fin N) :
    |symmetricMidpoint N j| ≤ 2 := by
  have h := midpoint_bounds N hN j
  rw [abs_le]
  dsimp [symmetricMidpoint]
  constructor <;> linarith

/-- The ideal finite sinc weight, before its separately budgeted polynomial approximation. -/
def sincWeight (N m : ℕ) (j : Fin N) : ℝ := (Real.sinc (symmetricMidpoint N j))^(2*m)

/-- The finite Taylor weight used by the rational producer, with the same factorials.
Its accuracy and odd-index range bound are separate obligations. -/
def polynomialWeight (N m d : ℕ) (j : Fin N) : ℝ :=
  (∑ r ∈ Finset.range (d+1),
    ((-1 : ℝ)^r / (Nat.factorial (2*r+1) : ℝ)) *
      (symmetricMidpoint N j)^(2*r))^(2*m)

theorem sincWeight_abs (N m : ℕ) (j : Fin N) : |sincWeight N m j| ≤ 1 := by
  rw [sincWeight, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

def staticTime (N : ℕ) (S : ℝ) (j : Fin N) : ℝ := S * symmetricMidpoint N j / 2

def primitiveTime (N : ℕ) (S : ℝ) (j : Fin N × Fin N) : ℝ :=
  midpoint N j.2 * staticTime N S j.1

def primitiveWeight (N : ℕ) (w : Fin N → ℝ) (j : Fin N × Fin N) : ℝ :=
  -(symmetricMidpoint N j.1 / 2) * w j.1

theorem primitiveWeight_abs (N : ℕ) (hN : 0 < N) (w : Fin N → ℝ)
    (hw : ∀ j, |w j| ≤ 1) (j : Fin N × Fin N) :
    |primitiveWeight N w j| ≤ 1 := by
  have hu := symmetricMidpoint_abs N hN j.1
  rw [primitiveWeight, abs_mul, abs_neg, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc |symmetricMidpoint N j.1| / 2 * |w j.1| ≤ 1 * 1 := by
         gcongr
         · linarith
         · exact hw j.1
       _ = 1 := one_mul 1

theorem staticTime_abs (N : ℕ) (hN : 0 < N) (S : ℝ) (hS : 0 ≤ S) (j : Fin N) :
    |staticTime N S j| ≤ S := by
  rw [staticTime, abs_div, abs_mul, abs_of_nonneg hS,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (symmetricMidpoint_abs N hN j) hS
  linarith

theorem primitiveTime_abs (N : ℕ) (hN : 0 < N) (S : ℝ) (hS : 0 ≤ S)
    (j : Fin N × Fin N) : |primitiveTime N S j| ≤ S := by
  have hv := midpoint_bounds N hN j.2
  rw [primitiveTime, abs_mul, abs_of_nonneg hv.1]
  calc midpoint N j.2 * |staticTime N S j.1| ≤ 1 * S := by
         gcongr
         · exact hv.2
         · exact staticTime_abs N hN S hS j.1
       _ = S := one_mul S

/-- The same three finite signals used by the separated readout ledger. -/
def weightedFilteredClock (a : Dynamics E) (N : ℕ) (w : Fin N → ℝ)
    (g T S : ℝ) (x : E) : E :=
  g • (T • signal w (fun j => a.flow (staticTime N S j) x) +
    S • (signal (primitiveWeight N w) (fun j => a.flow (T + primitiveTime N S j) x) -
      signal (primitiveWeight N w) (fun j => a.flow (primitiveTime N S j) x)))

def filteredClock (a : Dynamics E) (N m : ℕ) (g T S : ℝ) (x : E) : E :=
  weightedFilteredClock a N (sincWeight N m) g T S x

/-- Actual finite polynomial-weight clock, before gate synthesis. -/
def polynomialClock (a : Dynamics E) (N m d : ℕ) (g T S : ℝ) (x : E) : E :=
  weightedFilteredClock a N (polynomialWeight N m d) g T S x

@[simp] theorem filteredClock_zero (a : Dynamics E) (N m : ℕ) (g S : ℝ) (x : E) :
    filteredClock a N m g 0 S x = 0 := by
  simp [filteredClock, weightedFilteredClock]

/-- Pointwise full/cut evolution control transfers to the actual finite clock.
Both dynamics are on the same ambient space, as after a specified cut embedding. -/
theorem weightedFilteredClock_locality (a b : Dynamics E) (N : ℕ) (hN : 0 < N)
    (w : Fin N → ℝ) (hw : ∀ j, |w j| ≤ 1)
    (g T S ζ : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ)
    (x y : E) (hloc : ∀ t, |t| ≤ T+S → ‖a.flow t x - b.flow t y‖ ≤ ζ) :
    ‖weightedFilteredClock a N w g T S x - weightedFilteredClock b N w g T S y‖ ≤
      g * (T + 2*S) * ζ := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let D := signal w (fun j => a.flow (staticTime N S j) x) -
    signal w (fun j => b.flow (staticTime N S j) y)
  let P := signal (primitiveWeight N w) (fun j => a.flow (primitiveTime N S j) x) -
    signal (primitiveWeight N w) (fun j => b.flow (primitiveTime N S j) y)
  let Q := signal (primitiveWeight N w) (fun j => a.flow (T+primitiveTime N S j) x) -
    signal (primitiveWeight N w) (fun j => b.flow (T+primitiveTime N S j) y)
  have hD : ‖D‖ ≤ ζ := signal_error _ _ _ ζ hζ hw (fun j =>
    hloc _ ((staticTime_abs N hN S hS j).trans (by linarith)))
  have hP : ‖P‖ ≤ ζ := signal_error _ _ _ ζ hζ (primitiveWeight_abs N hN w hw) (fun j =>
    hloc _ ((primitiveTime_abs N hN S hS j).trans (by linarith)))
  have hQ : ‖Q‖ ≤ ζ := signal_error _ _ _ ζ hζ (primitiveWeight_abs N hN w hw) (fun j => by
    apply hloc
    calc |T + primitiveTime N S j| ≤ |T| + |primitiveTime N S j| := abs_add_le _ _
         _ ≤ T + S := by rw [abs_of_nonneg hT]; gcongr; exact primitiveTime_abs N hN S hS j)
  have hid : weightedFilteredClock a N w g T S x - weightedFilteredClock b N w g T S y =
      g • (T • D + S • (Q-P)) := by
    dsimp [weightedFilteredClock, D, P, Q]
    module
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  calc
    _ ≤ g * (T * ‖D‖ + S * (‖Q‖ + ‖P‖)) := by
      apply mul_le_mul_of_nonneg_left _ hg
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hT, abs_of_nonneg hS]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hS)
    _ ≤ g * (T * ζ + S * (ζ+ζ)) := by gcongr
    _ = _ := by ring

theorem filteredClock_locality (a b : Dynamics E) (N m : ℕ) (hN : 0 < N)
    (g T S ζ : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ)
    (x y : E) (hloc : ∀ t, |t| ≤ T+S → ‖a.flow t x - b.flow t y‖ ≤ ζ) :
    ‖filteredClock a N m g T S x - filteredClock b N m g T S y‖ ≤
      g * (T + 2*S) * ζ :=
  weightedFilteredClock_locality a b N hN _ (sincWeight_abs N m) g T S ζ hg hT hS hζ x y hloc

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
