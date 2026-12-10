import QuantumAlgorithmResearch.NonlinearFourierBaxter.Regression
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Sharpness
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Wiener
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Bridge
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Witness

open scoped BigOperators Polynomial
open L19

set_option autoImplicit false
set_option warningAsError true

namespace StrictConsumer

theorem weighted_tail (w : Weight) (r : ℤ → ℂ)
    (hr : Summable fun n => ‖r n‖ * w.value n) (M N : ℝ) (K : ℕ)
    (hM : (∑' n, ‖r n‖ * w.value n) ≤ M) (hsub : M < 1) :
    (∑' n : ℤ, if N < ((|n| : ℤ) : ℝ) then ‖inverseWord r n‖ * w.value n else 0) ≤
      (∑ k ∈ Finset.range (K + 1),
        M ^ (2 * k) * (∑' j : ℤ, if N / ((2 * k + 1 : ℕ) : ℝ) < ((|j| : ℤ) : ℝ)
          then ‖r j‖ * w.value j else 0)) +
      M ^ (2 * K + 3) / (((2 * K + 3 : ℕ) : ℝ) * (1 - M ^ 2)) := by
  simpa [inputMass, outputMass, inputTail, restrict] using
    inverseWord_tail_budget w r hr M hM hsub K N

theorem unweighted_artanh (r : ℤ → ℂ)
    (hr : Summable fun n => ‖r n‖) (M : ℝ) (hM : (∑' n, ‖r n‖) ≤ M) (hsub : M < 1) :
    (∑' n, ‖inverseWord r n‖) ≤ Real.artanh M := by
  have hrs : Summable (inputMass Weight.unweighted r) :=
    hr.congr fun n => by simp [inputMass, Weight.unweighted]
  have hM' : (∑' n, inputMass Weight.unweighted r n) ≤ M := by
    simpa [inputMass, Weight.unweighted] using hM
  simpa [Weight.unweighted] using inverseWord_artanh Weight.unweighted r hrs M hM' hsub

example :
    (∑' n, outputMass Weight.unweighted (inverseWord (monomial 5 (1 / 2)))
      (fun n => (1 : ℝ) < ((|n| : ℤ) : ℝ)) n) = 1 / 2 :=
  f34_single_layer.1

example {ι : Type*} (members : ι → Prop) (radius layer : ι → ℝ)
    (h : ∀ m, 0 ≤ m → m < 1 →
      IsLUB {x : ℝ | ∃ i, members i ∧ radius i ≤ m ∧ layer i = x} (Real.artanh m)) :
    ¬ BddAbove {x : ℝ | ∃ i, members i ∧ radius i ≤ 1 ∧ layer i = x} :=
  unbounded_at_one_of_subcritical_lub members radius layer h le_rfl

example (r x y : ℤ → ℂ) (cut : ℤ)
    (hr : Summable (inputMass Weight.unweighted r))
    (hx : Summable (inputMass Weight.unweighted x))
    (hy : Summable (inputMass Weight.unweighted y))
    (hsub : wienerNorm Weight.unweighted r < 1)
    (h₁ : x = e₀ - cutC r cut x) (h₂ : y = e₀ - cutC r cut y) :
    x = y :=
  pinned_unique Weight.unweighted r x y cut hr hx hy hsub h₁ h₂

/-- The consumer pins the same convolution system used by the weighted inverse. -/
theorem actual_pinned_word_series (w : Weight) (r : ℤ → ℂ) (n : ℤ)
    (hr : Summable fun j => ‖r j‖ * w.value j)
    (hm : (∑' j, ‖r j‖ * w.value j) < 1) :
    ∃! X : ℤ → ℂ, (Summable fun j => ‖X j‖ * w.value j) ∧
      X = e₀ - cutC r n X ∧
      (∑' j, ‖X j‖ * w.value j) ≤ (1 - (∑' j, ‖r j‖ * w.value j) ^ 2)⁻¹ ∧
      cutT r n X n = ∑' k : ℕ, (-1 : ℂ) ^ k * degreeCoeff r k n := by
  exact pinned_exists_inverseWord w r hr hm n

/-- The implemented weighted artanh majorant applies to the actual
ratios of the normalized left cuts of a single outer factor. -/
theorem normalized_cut_artanh (w : Weight) (r : ℤ → ℂ)
    (hr : Summable fun j => ‖r j‖ * w.value j)
    (hm : (∑' j, ‖r j‖ * w.value j) < 1)
    (o : WienerOuter w r) (c : ∀ n : ℤ, WienerCut w r o n) :
    (∑' n, ‖(c n).BL n / (c n).AL 0‖ * w.value n) ≤
      Real.artanh (∑' j, ‖r j‖ * w.value j) := by
  simp_rw [fun n => inverseWord_of_wiener_outer_cut w r hr hm o n (c n)]
  exact inverseWord_artanh w r hr _ le_rfl hm

/-- Outer data are constructed at every cut and give the original
alternating word-series coefficient. -/
theorem constructed_cuts_realize_series (w : Weight) (r : ℤ → ℂ)
    (hr : Summable fun j => ‖r j‖ * w.value j)
    (hm : (∑' j, ‖r j‖ * w.value j) < 1) :
    ∃ o : WienerOuter w r, ∀ n : ℤ, ∃ c : WienerCut w r o n,
      c.BL n / c.AL 0 = ∑' k : ℕ, (-1 : ℂ) ^ k * degreeCoeff r k n :=
  normalized_outer_inverse w r hr hm

/-- The zeroth moment and the fixed pointwise margin are obtained from
one analytic polynomial and its same unitary outer data. -/
theorem fixed_margin_zeroth_moment (η M ε : ℝ) (hη : η < 1)
    (hM : 0 ≤ M) (hM1 : M < 1) (hε : 0 < ε) :
    ∃ p : ℂ[X], (Summable fun j => ‖polynomialCoeffs p j‖) ∧
      (∑' j, ‖polynomialCoeffs p j‖) = M ∧
      ∃ o : WienerOuter Weight.unweighted (polynomialCoeffs p),
        (∀ z : Boundary, ‖circleSeries (convolve (polynomialCoeffs p) o.A) z‖ ≤ 1 - η) ∧
        1 ≤ (∑' j, ‖convolve o.A (reflect o.A) j‖) + ε := by
  obtain ⟨p, hp, hmass, o, hm, hs⟩ := spectral_moment_zero_witness η M ε hη hM hM1 hε
  simp only [inputMass, Weight.unweighted, mul_one, wienerNorm] at hmass hs
  have hp' := hp.congr fun j => (show inputMass Weight.unweighted (polynomialCoeffs p) j =
    ‖polynomialCoeffs p j‖ by simp [inputMass, Weight.unweighted])
  exact ⟨p, hp', hmass, o, hm, hs⟩

/-- One polynomial meets the pointwise off-diagonal margin and the
entire finite spectral lower bound for arbitrary order and error. -/
theorem fixed_margin_all_moments (η M ε : ℝ) (hη : 0 < η ∧ η < 1)
    (hM : 0 ≤ M) (hM1 : M < 1) (hε : 0 < ε) (K : ℕ) :
    ∃ p : ℂ[X], p.coeff 0 = 0 ∧ (Summable fun j => ‖polynomialCoeffs p j‖) ∧
      (∑' j, ‖polynomialCoeffs p j‖) = M ∧
      ∃ o : WienerOuter Weight.unweighted (polynomialCoeffs p),
        (∀ z : Boundary, ‖circleSeries (convolve (polynomialCoeffs p) o.A) z‖ ≤ 1 - η) ∧
        (∑ k ∈ Finset.range (K + 1), (M ^ 2) ^ k) ≤
          (∑' j, ‖convolve o.A (reflect o.A) j‖) + ε := by
  obtain ⟨p, hp0, hp, hmass, o, hm, hs⟩ := spectral_moment_witness η M ε hη.2 hM hM1 hε K
  simp only [inputMass, Weight.unweighted, mul_one, wienerNorm] at hmass hs
  have hp' := hp.congr fun j => (show inputMass Weight.unweighted (polynomialCoeffs p) j =
    ‖polynomialCoeffs p j‖ by simp [inputMass, Weight.unweighted])
  exact ⟨p, hp0, hp', hmass, o, hm, hs⟩

end StrictConsumer
