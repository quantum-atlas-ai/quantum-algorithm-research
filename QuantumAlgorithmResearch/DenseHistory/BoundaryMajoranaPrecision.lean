import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaObservableError
import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
Finite rational precision selection for the actual same-array readout words.
The normalization upper bound is the actual integer-root NormData output.
Both exponents are computed by dyadicBits on rational requests; neither a
real root nor an upper-envelope/error certificate enters the constructor.

The two generated budgets are epsilon/16 each, yielding epsilon/8 for the
actual full physical observable pullback. This concerns measurement of the
observable of the supplied finite vector, not the original ODE integral.
Zero mass and zero pivot count retain total finite parameter definitions.
Physical word consumers require n>0 and fabricate no Fin 0 target. Existing
word/tag costs are preserved; no zero-payload deletion or CPU theorem is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrecision

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaLinear
open scoped Classical BigOperators Matrix.Norms.L2Operator

def normalizationBits (eps : ℚ) : ℕ := FilteredEvolution.Clock.dyadicBits (16/eps)

/-- Generated from the same actual finite array by Nat.sqrt and Nat.div. -/
def upper (v : Array ℚ) (eps : ℚ) : ℚ :=
  BoundaryMajoranaNormData.normUpper v (normalizationBits eps)

def planeBits (v : Array ℚ) (eps : ℚ) : ℕ :=
  FilteredEvolution.Clock.dyadicBits (64*((v.size-1 : ℕ) : ℚ)*upper v eps/eps)

theorem upper_nonneg (v : Array ℚ) (eps : ℚ) : 0 ≤ upper v eps :=
  BoundaryMajoranaNormData.normUpper_nonneg v (normalizationBits eps)

theorem upper_zero_mass (v : Array ℚ) (eps : ℚ) (hm : BoundaryMajoranaNormData.mass v = 0) :
    upper v eps = 0 := BoundaryMajoranaNormData.normUpper_zero v (normalizationBits eps) hm

theorem planeBits_zero_upper (v : Array ℚ) (eps : ℚ) (hu : upper v eps = 0) :
    planeBits v eps = 0 := by
  simp [planeBits, hu, FilteredEvolution.Clock.dyadicBits]

theorem planeBits_zero_mass (v : Array ℚ) (eps : ℚ) (hm : BoundaryMajoranaNormData.mass v = 0) :
    planeBits v eps = 0 := planeBits_zero_upper v eps (upper_zero_mass v eps hm)

theorem planeBits_zero_count (v : Array ℚ) (eps : ℚ) (hv : v.size ≤ 1) :
    planeBits v eps = 0 := by
  have hn : v.size-1 = 0 := by omega
  simp [planeBits, hn, FilteredEvolution.Clock.dyadicBits]

theorem normalization_budget_rat (eps : ℚ) (heps : 0 < eps) :
    1/(2 : ℚ)^(normalizationBits eps) ≤ eps/16 := by
  have hb := FilteredEvolution.Clock.dyadicBits_bound (16/eps)
  have hh := (div_le_iff₀ heps).mp hb
  have hp : (0 : ℚ) < (2 : ℚ)^(normalizationBits eps) := by positivity
  apply (div_le_iff₀ hp).mpr
  dsimp only [normalizationBits] at *
  nlinarith

theorem plane_budget_rat (v : Array ℚ) (eps : ℚ) (heps : 0 < eps) :
    4*((v.size-1 : ℕ) : ℚ)*upper v eps/(2 : ℚ)^(planeBits v eps) ≤ eps/16 := by
  have hb := FilteredEvolution.Clock.dyadicBits_bound
    (64*((v.size-1 : ℕ) : ℚ)*upper v eps/eps)
  have hh := (div_le_iff₀ heps).mp hb
  have hp : (0 : ℚ) < (2 : ℚ)^(planeBits v eps) := by positivity
  apply (div_le_iff₀ hp).mpr
  dsimp only [planeBits] at *
  nlinarith

theorem normalization_budget (eps : ℚ) (heps : 0 < eps) :
    1/(2 : ℝ)^(normalizationBits eps) ≤ (eps : ℝ)/16 := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (normalization_budget_rat eps heps)
  push_cast at hh
  exact hh

/-- Ordering matches the actual finite_norm observable-error interface. -/
theorem plane_budget (v : Array ℚ) (eps : ℚ) (heps : 0 < eps) :
    ((v.size-1 : ℕ) : ℝ)*(4/(2 : ℝ)^(planeBits v eps))*(upper v eps : ℝ) ≤
      (eps : ℝ)/16 := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (plane_budget_rat v eps heps)
  push_cast at hh
  calc
    _ = 4*((v.size-1 : ℕ) : ℝ)*(upper v eps : ℝ)/(2 : ℝ)^(planeBits v eps) := by ring
    _ ≤ (eps : ℝ)/16 := hh

theorem upper_error (v : Array ℚ) (eps : ℚ) (heps : 0 < eps) :
    (upper v eps : ℝ)-Real.sqrt (BoundaryMajoranaNormData.mass v : ℝ) ≤ (eps : ℝ)/16 :=
  (BoundaryMajoranaNormData.normUpper_error v (normalizationBits eps)).trans
    (normalization_budget eps heps)

theorem total_budget (v : Array ℚ) (eps : ℚ) (heps : 0 < eps) :
    ((v.size-1 : ℕ) : ℝ)*(4/(2 : ℝ)^(planeBits v eps))*(upper v eps : ℝ)+
      1/(2 : ℝ)^(normalizationBits eps) ≤ (eps : ℝ)/8 := by
  have hp := plane_budget v eps heps
  have hn := normalization_budget eps heps
  linarith

def Uinstructions {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (hn : 0 < n) :
    List (Instruction n) := BoundaryMajoranaReadoutBasis.Uword x (planeBits x.v eps) hn

def measurementInstructions {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0 < n) : List (Instruction n) :=
  BoundaryMajoranaReadoutBasis.measurementWord x (planeBits x.v eps) hn

theorem Uinstructions_legal {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (hn : 0 < n) :
    reflectionLegal ((Uinstructions x eps hn).map interpret) :=
  BoundaryMajoranaReadoutBasis.Uword_legal x (planeBits x.v eps) hn

theorem measurementInstructions_legal {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0 < n) : reflectionLegal ((measurementInstructions x eps hn).map interpret) :=
  BoundaryMajoranaReadoutBasis.measurementWord_legal x (planeBits x.v eps) hn

/-- Same actual emitted U word and generated normalization, no upper-bound premise. -/
theorem Uinstructions_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (upper x.v eps : ℝ) • ((matrix (Uinstructions x eps hn))ᴴ*
        FilteredEvolution.PauliChain.single n .Y 0*matrix (Uinstructions x eps hn))‖ ≤
      (eps : ℝ)/8 := by
  have hh := BoundaryMajoranaObservableError.finite_norm_Uword_error
    x (planeBits x.v eps) (normalizationBits eps) hn
  have hb := total_budget x.v eps heps
  simpa only [Uinstructions, upper] using hh.trans hb

/-- The actual computational measurement word has the same generated error budget. -/
theorem measurementInstructions_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (heps : 0 < eps) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (upper x.v eps : ℝ) • ((matrix (measurementInstructions x eps hn))ᴴ*
        FilteredEvolution.PauliChain.single n .Z 0*matrix (measurementInstructions x eps hn))‖ ≤
      (eps : ℝ)/8 := by
  have hh := BoundaryMajoranaObservableError.finite_norm_measurementWord_error
    x (planeBits x.v eps) (normalizationBits eps) hn
  have hb := total_budget x.v eps heps
  simpa only [measurementInstructions, upper] using hh.trans hb

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrecision
