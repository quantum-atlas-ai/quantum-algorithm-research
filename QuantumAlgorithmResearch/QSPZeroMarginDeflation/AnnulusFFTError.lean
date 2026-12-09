module

public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumError
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumSemantics

/-! # Actual half-projection FFT error from analytic annulus data

The analytic function itself supplies its actual two-sided Fourier coefficients,
absolute summability and pointwise reconstruction.  The source-root sampling
angles identify this reconstruction with the samples consumed by the executed
FFT.  The generic alias kernel and the exact two-transform semantics then give
the safe half-spectrum error, including negative aliases and Nyquist.
There is no supplied tail, coefficient sequence or interpolation certificate.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- G28: the same executed half-projection FFT, fed by the actual circle samples
of an arbitrary complex analytic function, approximates its actual outer
half-series.  All spectral premises of the kernel are derived from G21. -/
theorem annulus_half_projection_error
    (f : ℂ → ℂ) (r B : ℝ) (k K : ℕ)
    (hr : 1 < r) (hr2 : r ≤ 2) (hB : 0 ≤ B) (hK : 0 < K)
    (hNK : 2 ^ k = 2 * K) :
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ f S → (∀ z ∈ S, ‖f z‖ ≤ B) →
    let N : ℕ := 2 ^ k
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)
    let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
      (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
    ∀ j : Fin N,
      ‖(sampleHalfProjectionRun k (fun l => f (ω ^ l.val))).1 j -
        outerHalfSeries a (ω ^ j.val)‖ ≤ 4 * B / ((r - 1) * r ^ K) := by
  dsimp only
  intro hf hbound
  let N : ℕ := 2 ^ k
  let ω : ℂ := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
  change ∀ j : Fin N,
    ‖(sampleHalfProjectionRun k (fun l => f (ω ^ l.val))).1 j -
      outerHalfSeries a (ω ^ j.val)‖ ≤ 4 * B / ((r - 1) * r ^ K)
  have hNK' : N = 2 * K := hNK
  have hN : 0 < N := by rw [hNK']; omega
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNcomplex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp only [ω]
    congr 1
    push_cast
    ring
  have hωnorm : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
  have hωK : IsPrimitiveRoot ω (2 * K) := by
    simpa only [hNK'] using hω
  have hdata := Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay f r B hr hB hf hbound
  have hcoeff : ∀ q : ℤ, ‖a q‖ ≤ B / r ^ q.natAbs := hdata.1
  have ha : Summable a := hdata.2.1.of_norm
  have hrecon : ∀ θ : AddCircle (2 * Real.pi),
      HasSum (fun q : ℤ => a q * fourier q θ) (f (θ.toCircle : ℂ)) := hdata.2.2
  /- The angle is `2πl/N`, with the same denominator as the actual source root. -/
  have hgrid (l : ℕ) :
      (AddCircle.toCircle ((2 * Real.pi * l / (N : ℝ) : ℝ) :
        AddCircle (2 * Real.pi)) : ℂ) = ω ^ l := by
    rw [← fourier_one, fourier_coe_apply]
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hmode (l : ℕ) (q : ℤ) :
      fourier q ((2 * Real.pi * l / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
        ω ^ (q * l) := by
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, hgrid,
      ← zpow_natCast ω l, ← zpow_mul]
    congr 1
    ring
  have hsamples : ∀ l : Fin (2 * K),
      HasSum (fun q : ℤ => a q * ω ^ (q * l.val)) (f (ω ^ l.val)) := by
    intro l
    have hs := hrecon ((2 * Real.pi * l.val / (N : ℝ) : ℝ) :
      AddCircle (2 * Real.pi))
    simp_rw [hmode, hgrid] at hs
    exact hs
  intro j
  rw [sample_half_projection_run_correct]
  change ‖discreteHalfSpectrum N (fun l : Fin N => f (ω ^ l.val)) ω j.val -
    outerHalfSeries a (ω ^ j.val)‖ ≤ 4 * B / ((r - 1) * r ^ K)
  have hkernel := discrete_half_spectrum_error K ω a
    (fun l : Fin (2 * K) => f (ω ^ l.val)) r B
    hK hωK hωnorm hr hr2 hB ha hcoeff hsamples j.val
  /- Package the size-dependent samples into a single complex value.  The
  source root and the actual output index `j.val` stay fixed in this transport. -/
  have htransport :
      discreteHalfSpectrum N (fun l : Fin N => f (ω ^ l.val)) ω j.val =
        discreteHalfSpectrum (2 * K) (fun l : Fin (2 * K) => f (ω ^ l.val)) ω j.val :=
    congrArg
      (fun M : ℕ => discreteHalfSpectrum M (fun l : Fin M => f (ω ^ l.val)) ω j.val)
      hNK'
  rw [htransport]
  exact hkernel

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
