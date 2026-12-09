import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootRatio
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPositiveGuard
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanRootAccuracy
import Mathlib.Tactic.Push
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! candidate. Original labels determine all cosine words,
integer polynomials, and produced-weight outputs. The only branch premise is
the literal nonzero transverse alias. The root accuracy concerns the SAME
clipped source/proxy reference mean, not the true-cosine physical mean.

This file does not implement a Boolean DAG producing Num/Den, prove unsigned
width bounds, or transport a native root word. It consumes the actual Frozen
greedy recurrence, not an invented integer-division/Nat.sqrt implementation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootSource

set_option autoImplicit false
attribute [local irreducible] q1AngleCosineNumerator q1ShiftedSchurProducedWeight

def precision (n Q : ℕ) : ℕ := Q+2*n+4

def scale (n Q : ℕ) : ℤ := (2:ℤ)^(2*precision n Q)

def longitudinal (n Q : ℕ) (k : Fin (2^n)) : ℤ :=
  let q := precision n Q
  let A := q1AngleCosineNumerator (2^n) k q q q
  2*A^2-scale n Q

def transverse (n Q : ℕ) (l : Fin (2^n)) (e : Fin 2) : ℤ :=
  let q := precision n Q
  let B := q1AngleCosineNumerator (2^n) l q q q
  (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B

def integerNumerator (n Q : ℕ) (l : Fin (2^n)) (e : Fin 2) : ℤ :=
  let R := scale n Q
  let Y := transverse n Q l e
  3*R*(R-Y)*(4*R-Y)

/-- Den is defined using the actual signed output weights at their original
native source width (2^n).size, not by supplying its polynomial value. -/
def integerDenominator (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) : ℤ :=
  let q := precision n Q
  let x := q1NodalGreenInput (2^n) k l (0,e)
  2*(2*q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0 x+
    q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1 x)

def unsignedNumerator (n Q : ℕ) (l : Fin (2^n)) (e : Fin 2) : ℕ :=
  (integerNumerator n Q l e).toNat

def unsignedDenominator (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) : ℕ :=
  (integerDenominator n Q k l e).toNat

noncomputable def proxyMean (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) : ℝ :=
  Real.sqrt (q1ShiftedSchurScaledTau (scale n Q:ℝ) (transverse n Q l e:ℝ)/
    ShiftedSchurReferenceRootRatio.referenceSymbol (scale n Q:ℝ) (longitudinal n Q k:ℝ)
      (transverse n Q l e:ℝ))/2

/-- All strict/range premises for the ratio theorem come from actual source
labels and the proved native precision recipe. -/
theorem actual_source_ranges (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    0<(scale n Q:ℝ) ∧
      (-(scale n Q:ℝ)≤(longitudinal n Q k:ℝ) ∧
        (longitudinal n Q k:ℝ)≤(scale n Q:ℝ)) ∧
      (-(scale n Q:ℝ)≤(transverse n Q l e:ℝ) ∧
        (transverse n Q l e:ℝ)<(scale n Q:ℝ)) := by
  have hr := q1_shifted_schur_actual_scaled_source_ranges (2^n) k l e (precision n Q)
  change 0<scale n Q ∧
    (-scale n Q ≤ longitudinal n Q k ∧ longitudinal n Q k ≤ scale n Q) ∧
    (-scale n Q ≤ transverse n Q l e ∧ transverse n Q l e ≤ scale n Q) at hr
  have hy := q1_shifted_schur_actual_dyadic_y_lt_scale n Q l e hne
  change transverse n Q l e<scale n Q at hy
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast hr.1
  · exact_mod_cast hr.2.1
  · exact_mod_cast hr.2.2.1
  · exact_mod_cast hy

theorem numerator_readback (n Q : ℕ) (l : Fin (2^n)) (e : Fin 2) :
    (integerNumerator n Q l e:ℝ) =
      ShiftedSchurReferenceRootRatio.numerator (scale n Q:ℝ) (transverse n Q l e:ℝ) := by
  dsimp only [integerNumerator,ShiftedSchurReferenceRootRatio.numerator]
  push_cast
  ring

/-- Actual graph-output readback supplies Den's polynomial value. -/
theorem denominator_readback (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    (integerDenominator n Q k l e:ℝ) =
      ShiftedSchurReferenceRootRatio.denominator (scale n Q:ℝ) (longitudinal n Q k:ℝ)
        (transverse n Q l e:ℝ) := by
  have hr := q1_shifted_schur_produced_scaled_numerators (2^n) k l e (precision n Q)
  change
    (q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 0
      (q1NodalGreenInput (2^n) k l (0,e)):ℝ)=
      q1ShiftedSchurEndpointNumerator (scale n Q:ℝ) (transverse n Q l e:ℝ) ∧
    (q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 1
      (q1NodalGreenInput (2^n) k l (0,e)):ℝ)=
      q1ShiftedSchurDifferenceNumerator (scale n Q:ℝ) (longitudinal n Q k:ℝ)
        (transverse n Q l e:ℝ) ∧
    (q1ShiftedSchurProducedDelta (2^n) (2^n).size (precision n Q) 0
      (q1NodalGreenInput (2^n) k l (0,e)):ℝ)=
        (scale n Q:ℝ)+2*(transverse n Q l e:ℝ) at hr
  dsimp only [integerDenominator,ShiftedSchurReferenceRootRatio.denominator]
  push_cast
  rw [hr.1,hr.2.1]

/-- Genuine unsigned guards, including Num<Den to exclude greedy-root
saturation. No correct cosine, weight, gap, or positivity promise is supplied. -/
theorem actual_integer_guards (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    0 ≤ integerNumerator n Q l e ∧
      integerNumerator n Q l e < integerDenominator n Q k l e ∧
      0 < integerDenominator n Q k l e := by
  have hr := actual_source_ranges n Q k l e hne
  have hd := ShiftedSchurReferenceRootRatio.denominator_pos (scale n Q:ℝ) (longitudinal n Q k:ℝ)
    (transverse n Q l e:ℝ) hr.1 hr.2.1 hr.2.2
  have hlt := ShiftedSchurReferenceRootRatio.numerator_lt_denominator (scale n Q:ℝ) (longitudinal n Q k:ℝ)
    (transverse n Q l e:ℝ) hr.1 hr.2.1 hr.2.2
  have hn : 0≤ShiftedSchurReferenceRootRatio.numerator (scale n Q:ℝ) (transverse n Q l e:ℝ) := by
    have hR := hr.1
    have hRY : 0<(scale n Q:ℝ)-(transverse n Q l e:ℝ) := sub_pos.mpr hr.2.2.2
    have h4 : 0<4*(scale n Q:ℝ)-(transverse n Q l e:ℝ) := by
      linarith [hr.1,hr.2.2.2]
    dsimp only [ShiftedSchurReferenceRootRatio.numerator]
    positivity
  rw [←numerator_readback n Q l e] at hn
  rw [←numerator_readback n Q l e,←denominator_readback n Q k l e] at hlt
  rw [←denominator_readback n Q k l e] at hd
  exact ⟨by exact_mod_cast hn,by exact_mod_cast hlt,by exact_mod_cast hd⟩

/-- Conversion to unsigned naturals loses no value, and the actual root
arguments satisfy its strict positive-denominator/range requirements. -/
theorem actual_unsigned_guards (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    (unsignedNumerator n Q l e:ℤ)=integerNumerator n Q l e ∧
      (unsignedDenominator n Q k l e:ℤ)=integerDenominator n Q k l e ∧
      0 < unsignedDenominator n Q k l e ∧
      unsignedNumerator n Q l e < unsignedDenominator n Q k l e := by
  have hg := actual_integer_guards n Q k l e hne
  have ha : (unsignedNumerator n Q l e:ℤ)=integerNumerator n Q l e :=
    Int.toNat_of_nonneg hg.1
  have hd : (unsignedDenominator n Q k l e:ℤ)=integerDenominator n Q k l e :=
    Int.toNat_of_nonneg hg.2.2.le
  refine ⟨ha,hd,?_,?_⟩
  · have h : (0:ℤ)<(unsignedDenominator n Q k l e:ℤ) := by rw [hd]; exact hg.2.2
    exact_mod_cast h
  · have h : (unsignedNumerator n Q l e:ℤ)<(unsignedDenominator n Q k l e:ℤ) := by
      rw [ha,hd]
      exact hg.2.1
    exact_mod_cast h

theorem actual_proxy_mean_readback (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    proxyMean n Q k l e =
      Real.sqrt ((unsignedNumerator n Q l e:ℝ)/(unsignedDenominator n Q k l e:ℝ)) := by
  have hr := actual_source_ranges n Q k l e hne
  have hg := actual_unsigned_guards n Q k l e hne
  have ha : (unsignedNumerator n Q l e:ℝ)=(integerNumerator n Q l e:ℝ) := by
    exact_mod_cast hg.1
  have hd : (unsignedDenominator n Q k l e:ℝ)=(integerDenominator n Q k l e:ℝ) := by
    exact_mod_cast hg.2.1
  calc
    proxyMean n Q k l e =
        Real.sqrt (ShiftedSchurReferenceRootRatio.numerator (scale n Q:ℝ) (transverse n Q l e:ℝ)/
          ShiftedSchurReferenceRootRatio.denominator (scale n Q:ℝ) (longitudinal n Q k:ℝ)
            (transverse n Q l e:ℝ)) :=
      ShiftedSchurReferenceRootRatio.reference_root_mean (scale n Q:ℝ) (longitudinal n Q k:ℝ)
        (transverse n Q l e:ℝ) hr.1 hr.2.1 hr.2.2
    _ = Real.sqrt ((integerNumerator n Q l e:ℝ)/(integerDenominator n Q k l e:ℝ)) := by
      rw [numerator_readback,denominator_readback]
    _ = Real.sqrt ((unsignedNumerator n Q l e:ℝ)/(unsignedDenominator n Q k l e:ℝ)) := by
      rw [ha,hd]

/-- Actual-source consumer of the proved Frozen recurrence accuracy. This
is an inward PROXY-reference mean error; it does not claim a native Num/Den
producer, finite word width, or a true-physical reference-root error. -/
theorem actual_reference_root_error (n Q bits : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    0≤proxyMean n Q k l e-
      (booleanRootApprox (unsignedNumerator n Q l e) (unsignedDenominator n Q k l e) bits:ℝ)/
        (2:ℝ)^bits ∧
      proxyMean n Q k l e-
        (booleanRootApprox (unsignedNumerator n Q l e) (unsignedDenominator n Q k l e) bits:ℝ)/
          (2:ℝ)^bits<1/(2:ℝ)^bits := by
  have hg := actual_unsigned_guards n Q k l e hne
  simpa only [actual_proxy_mean_readback n Q k l e hne] using
    BooleanRootAccuracy.real_error (unsignedNumerator n Q l e)
      (unsignedDenominator n Q k l e) bits hg.2.2.1 hg.2.2.2

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootSource
