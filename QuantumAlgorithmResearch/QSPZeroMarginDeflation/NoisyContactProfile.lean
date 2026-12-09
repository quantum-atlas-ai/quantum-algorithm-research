import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyContactLocator
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationAlgebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-!
# Actual noisy-source quotient and Hermitian-profile data

This finite algebraic producer uses the SAME locator result, not supplied roots,
profiles or a zero-remainder root-extraction oracle. Theorems identify native
integer synthetic division with mathematical monic division only after execution.
Positive denominators and nominal padding are preserved, including constant tails.
No coefficient-error Gamma, positivity, FFT residual, bit/GCD/heap or phase-gate
certificate is claimed by these algebraic semantics alone.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

/-- An exact finite denominator adapter, not a unit/root hypothesis. -/
def noisyPointPacket (q : GaussianRat) : GaussianIntegerFraction :=
  ⟨(q.1.num * (q.2.den : ℤ), q.2.num * (q.1.den : ℤ)), q.1.den * q.2.den⟩

theorem noisy_point_packet_positive (q : GaussianRat) :
    0 < (noisyPointPacket q).denominator := mul_pos q.1.den_pos q.2.den_pos

theorem noisy_point_packet_decode (q : GaussianRat) :
    gaussianPointValue (noisyPointPacket q) = gaussianRatComplex q := by
  have h1 : (q.1.den : ℂ) ≠ 0 := by exact_mod_cast q.1.den_pos.ne'
  have h2 : (q.2.den : ℂ) ≠ 0 := by exact_mod_cast q.2.den_pos.ne'
  simp only [noisyPointPacket, gaussianPointValue, gaussianRatComplex, Rat.cast_def]
  push_cast
  field_simp [h1, h2]

def noisyPacketCons (r : GaussianIntegerFraction) (a : BoundaryReinsertionPacket) :
    BoundaryReinsertionPacket :=
  ⟨r.denominator * a.denominator,
    gaussianIntegerScale a.denominator r.numerator ::
      a.coefficients.map (gaussianIntegerScale r.denominator)⟩

private theorem noisy_decode_integer_scale (D : ℕ) (c : GaussianDyadicScalar) :
    gaussianScalarDecode 0 (gaussianIntegerScale D c) =
      (D : ℂ) * gaussianScalarDecode 0 c := by
  apply Complex.ext <;>
    simp [gaussianScalarDecode, gaussianIntegerScale, Complex.mul_re, Complex.mul_im]

theorem noisy_packet_cons_decode (r : GaussianIntegerFraction) (a : BoundaryReinsertionPacket)
    (hr : 0 < r.denominator) (ha : 0 < a.denominator) :
    boundaryReinsertionPolynomial (noisyPacketCons r a) =
      C (gaussianPointValue r) + X * boundaryReinsertionPolynomial a := by
  have hr' : (r.denominator : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha' : (a.denominator : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hv : gaussianPointValue r = gaussianScalarDecode 0 r.numerator / (r.denominator : ℂ) :=
    gaussian_point_value_num r.numerator r.denominator
  have h0 : ((r.denominator : ℂ) * (a.denominator : ℂ))⁻¹ * (a.denominator : ℂ) =
      (r.denominator : ℂ)⁻¹ := by field_simp
  have h1 : ((r.denominator : ℂ) * (a.denominator : ℂ))⁻¹ * (r.denominator : ℂ) =
      (a.denominator : ℂ)⁻¹ := by field_simp
  simp only [boundaryReinsertionPolynomial, noisyPacketCons, boundaryReinsertionCoefficients,
    noisy_decode_integer_scale, boundary_deflation_scale_polynomial, Nat.cast_mul]
  calc
    _ = C ((((r.denominator : ℂ) * (a.denominator : ℂ))⁻¹ * (a.denominator : ℂ)) *
          gaussianScalarDecode 0 r.numerator) +
        X * (C (((r.denominator : ℂ) * (a.denominator : ℂ))⁻¹ * (r.denominator : ℂ)) *
          boundaryReinsertionCoefficients a.coefficients) := by simp only [C_mul]; ring
    _ = _ := by rw [h0, h1, hv]; simp only [div_eq_mul_inv, C_mul]; ring

/-- A real finite construction of a common integer denominator for every input word. -/
def noisySourcePacket : List GaussianRat → BoundaryReinsertionPacket
  | [] => ⟨1, []⟩
  | q :: qs => noisyPacketCons (noisyPointPacket q) (noisySourcePacket qs)

theorem noisy_source_packet_positive (xs : List GaussianRat) :
    0 < (noisySourcePacket xs).denominator := by
  induction xs with
  | nil => decide
  | cons q qs ih =>
      exact mul_pos (noisy_point_packet_positive q) ih

theorem noisy_source_packet_length (xs : List GaussianRat) :
    (noisySourcePacket xs).coefficients.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons q qs ih => simp [noisySourcePacket, noisyPacketCons, ih]

theorem noisy_source_packet_decode (xs : List GaussianRat) :
    boundaryReinsertionPolynomial (noisySourcePacket xs) = dataPolynomial xs := by
  induction xs with
  | nil => simp [noisySourcePacket, boundaryReinsertionPolynomial, boundaryReinsertionCoefficients]
  | cons q qs ih =>
      rw [noisySourcePacket, noisy_packet_cons_decode _ _
        (noisy_point_packet_positive q) (noisy_source_packet_positive qs),
        noisy_point_packet_decode, ih, dataPolynomial_cons]

def noisyGaussianProduct : List GaussianRat → List GaussianRat → List GaussianRat
  | [], _ => []
  | a :: xs, ys => gaddList (gscale a ys) (gshift (noisyGaussianProduct xs ys))

theorem noisy_gaussian_product_decode (xs ys : List GaussianRat) :
    dataPolynomial (noisyGaussianProduct xs ys) = dataPolynomial xs * dataPolynomial ys := by
  induction xs with
  | nil => simp [noisyGaussianProduct]
  | cons a xs ih =>
      rw [noisyGaussianProduct, dataPolynomial_add, dataPolynomial_scale,
        dataPolynomial_shift, ih, dataPolynomial_cons]
      ring

private theorem noisy_gadd_length (xs ys : List GaussianRat) :
    (gaddList xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [gaddList]
  | cons a xs ih =>
      cases ys with
      | nil => simp [gaddList]
      | cons b ys => simp [gaddList, ih]

private theorem noisy_gsub_length (xs ys : List GaussianRat) :
    (gsubList xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [gsubList]
  | cons a xs ih =>
      cases ys with
      | nil => simp [gsubList]
      | cons b ys => simp [gsubList, ih]

theorem noisy_gaussian_product_length (xs ys : List GaussianRat)
    (hx : 0 < xs.length) (hy : 0 < ys.length) :
    (noisyGaussianProduct xs ys).length = xs.length + ys.length - 1 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
      cases xs with
      | nil => simp [noisyGaussianProduct, noisy_gadd_length, gscale, gshift]; omega
      | cons b xs =>
          have ht := ih (by simp)
          change (gaddList (gscale a ys) (gshift (noisyGaussianProduct (b :: xs) ys))).length = _
          simp only [noisy_gadd_length, gscale, List.length_map,
            gshift, List.length_cons, ht]
          omega

def noisyMonomial (d : ℕ) : List GaussianRat := List.replicate d gzero ++ [gone]

theorem noisy_monomial_decode (d : ℕ) : dataPolynomial (noisyMonomial d) = X ^ d := by
  induction d with
  | zero => simp [noisyMonomial, dataPolynomial_cons]
  | succ d ih =>
      simpa [noisyMonomial, List.replicate_succ, dataPolynomial_cons, pow_succ'] using ih

/-- Source defect construction uses the actual entire declared-cap packet. -/
def noisySourceDefect (xs : List GaussianRat) (d : ℕ) : List GaussianRat :=
  gsubList (noisyMonomial d) (noisyGaussianProduct xs (xs.reverse.map gconj))

theorem noisy_source_defect_decode (xs : List GaussianRat) (d : ℕ) :
    dataPolynomial (noisySourceDefect xs d) = X ^ d -
      dataPolynomial xs * dataPolynomial (xs.reverse.map gconj) := by
  rw [noisySourceDefect, dataPolynomial_sub, noisy_monomial_decode, noisy_gaussian_product_decode]

theorem noisy_source_defect_length (xs : List GaussianRat) (d : ℕ)
    (hlen : xs.length = d + 1) :
    (noisySourceDefect xs d).length = 2 * d + 1 := by
  have hx : 0 < xs.length := by omega
  have hy : 0 < (xs.reverse.map gconj).length := by simpa using hx
  have hp := noisy_gaussian_product_length xs (xs.reverse.map gconj) hx hy
  simp only [List.length_map, List.length_reverse, hlen] at hp
  simp only [noisySourceDefect, noisy_gsub_length, noisyMonomial,
    List.length_append, List.length_replicate, List.length_singleton, hp]
  omega

open Polynomial

/-- Fixed count, unconditional: never inspect remainder/root equality. -/
def noisyFixedQuotient (s : GaussianIntegerFraction) :
    ℕ → BoundaryReinsertionPacket → BoundaryReinsertionPacket
  | 0, a => a
  | k+1, a => noisyFixedQuotient s k (boundaryDeflationDivide a s).quotient

private theorem noisy_linear_remainder_degree
    (v e : ℂ) (R : Polynomial ℂ) (k : ℕ)
    (hR : R.degree < (k : WithBot ℕ)) :
    ((X-C v)*R+C e).degree < ((k+1 : ℕ) : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).2
  have hc := (Polynomial.degree_lt_iff_coeff_zero R k).1 hR
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
      have h0 : R.coeff n = 0 := hc n (by omega)
      have h1 : R.coeff (n+1) = 0 := hc (n+1) (by omega)
      simp [sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, h0, h1]

private theorem noisy_fixed_quotient_reconstruct
    (s : GaussianIntegerFraction) (hs : 0<s.denominator) :
    ∀ (k : ℕ) (a : BoundaryReinsertionPacket), 0<a.denominator →
      (noisyFixedQuotient s k a).coefficients.length = a.coefficients.length-k ∧
      0<(noisyFixedQuotient s k a).denominator ∧
      ∃ R : Polynomial ℂ,
        boundaryReinsertionPolynomial a =
          (X-C (gaussianPointValue s))^k *
            boundaryReinsertionPolynomial (noisyFixedQuotient s k a) + R ∧
        R.degree < (k : WithBot ℕ) := by
  intro k
  induction k with
  | zero =>
      intro a ha
      refine ⟨by simp [noisyFixedQuotient], ?_, 0, ?_, ?_⟩
      · simpa only [noisyFixedQuotient] using ha
      · simp [noisyFixedQuotient]
      · simp
  | succ k ih =>
      intro a ha
      let one := boundaryDeflationDivide a s
      let v := gaussianPointValue s
      let D : Polynomial ℂ := X-C v
      let e := gaussianPointValue ⟨one.remainder,one.quotient.denominator⟩
      have hone := boundary_deflation_divide_certificate a s ha hs
      have hshape : one.quotient.coefficients.length = a.coefficients.length-1 := hone.2.1
      have hden : 0<one.quotient.denominator := hone.2.2.1
      have hid : boundaryReinsertionPolynomial a =
          D*boundaryReinsertionPolynomial one.quotient+C e := hone.2.2.2.1
      obtain ⟨hlen,hpos,R,hrec,hR⟩ := ih one.quotient hden
      refine ⟨?_, hpos, D*R+C e, ?_, ?_⟩
      · change (noisyFixedQuotient s k one.quotient).coefficients.length =
          a.coefficients.length-(k+1)
        rw [hlen, hshape]
        omega
      · change boundaryReinsertionPolynomial a = D^(k+1)*
          boundaryReinsertionPolynomial (noisyFixedQuotient s k one.quotient) +
            (D*R+C e)
        calc
          _ = D*boundaryReinsertionPolynomial one.quotient+C e := hid
          _ = D*(D^k*boundaryReinsertionPolynomial
              (noisyFixedQuotient s k one.quotient)+R)+C e := by rw [hrec]
          _ = _ := by rw [pow_succ]; ring
      · exact noisy_linear_remainder_degree v e R k hR

/-- Even a nonzero remainder does not prevent the actual fixed-count quotient. -/
theorem noisy_fixed_quotient_correct
    (s : GaussianIntegerFraction) (k : ℕ) (a : BoundaryReinsertionPacket)
    (ha : 0<a.denominator) (hs : 0<s.denominator) :
    (noisyFixedQuotient s k a).coefficients.length = a.coefficients.length-k ∧
    0<(noisyFixedQuotient s k a).denominator ∧
    boundaryReinsertionPolynomial (noisyFixedQuotient s k a) =
      boundaryReinsertionPolynomial a /ₘ ((X-C (gaussianPointValue s))^k) := by
  obtain ⟨hlen,hpos,R,hrec,hR⟩ := noisy_fixed_quotient_reconstruct s hs k a ha
  refine ⟨hlen,hpos,?_⟩
  let D : Polynomial ℂ := X-C (gaussianPointValue s)
  have hmon : (D^k).Monic := (monic_X_sub_C (gaussianPointValue s)).pow k
  have hdegree : (D^k).degree = (k : WithBot ℕ) := by
    simp [D, Polynomial.degree_pow, Polynomial.degree_X_sub_C]
  have hu :
      boundaryReinsertionPolynomial a /ₘ (D^k) =
        boundaryReinsertionPolynomial (noisyFixedQuotient s k a) ∧
      boundaryReinsertionPolynomial a %ₘ (D^k) = R := by
    apply Polynomial.div_modByMonic_unique _ R hmon
    constructor
    · simpa only [add_comm] using hrec.symm
    · simpa only [hdegree] using hR
  exact hu.1.symm

theorem noisy_reverse_conj_decode (xs : List GaussianRat) (d : ℕ)
    (hlen : xs.length = d + 1) :
    dataPolynomial (xs.reverse.map gconj) =
      ((dataPolynomial xs).map (starRingEnd ℂ)).reflect d := by
  ext j
  rw [dataPolynomial_coeff, Polynomial.coeff_reflect, Polynomial.coeff_map]
  have hmap : (xs.reverse.map gconj).getD j gzero = gconj (xs.reverse.getD j gzero) := by
    simpa only [gconj, gzero, neg_zero] using List.getD_map xs.reverse gzero gconj (n := j)
  rw [hmap, complex_gconj]
  by_cases hj : j ≤ d
  · rw [Polynomial.revAt_le hj, dataPolynomial_coeff]
    rw [List.getD_reverse j (by omega : j < xs.length)]
    simp only [hlen, Nat.add_sub_cancel]
    rfl
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : d < j), dataPolynomial_coeff]
    rw [List.getD_eq_default xs gzero (by omega)]
    rw [List.getD_eq_default xs.reverse gzero (by simpa using (show xs.length ≤ j by omega))]
    rfl

/-- Decode a finite common-denominator packet back to native rational words. -/
def noisyPacketData (a : BoundaryReinsertionPacket) : List GaussianRat :=
  a.coefficients.map (fun c => ((c.1 : ℚ) / (a.denominator : ℚ),
    (c.2 : ℚ) / (a.denominator : ℚ)))

private theorem noisy_packet_word_decode (c : GaussianDyadicScalar) (D : ℕ) :
    gaussianRatComplex ((c.1 : ℚ) / (D : ℚ), (c.2 : ℚ) / (D : ℚ)) =
      (D : ℂ)⁻¹ * gaussianScalarDecode 0 c := by
  apply Complex.ext <;>
    simp [gaussianRatComplex, gaussianScalarDecode, div_eq_mul_inv,
      Complex.mul_re, Complex.mul_im, mul_comm]

theorem noisy_packet_data_decode (a : BoundaryReinsertionPacket) :
    dataPolynomial (noisyPacketData a) = boundaryReinsertionPolynomial a := by
  rcases a with ⟨D, cs⟩
  change dataPolynomial (cs.map _) = C ((D : ℂ)⁻¹) * boundaryReinsertionCoefficients cs
  induction cs with
  | nil => simp [boundaryReinsertionCoefficients]
  | cons c cs ih =>
      simp only [List.map_cons, dataPolynomial_cons, noisy_packet_word_decode,
        boundaryReinsertionCoefficients, C_mul, ih]
      ring

def noisyGaussianPower (q : GaussianRat) : ℕ → GaussianRat
  | 0 => gone
  | k + 1 => gmul q (noisyGaussianPower q k)

theorem noisy_gaussian_power_decode (q : GaussianRat) (k : ℕ) :
    gaussianRatComplex (noisyGaussianPower q k) = gaussianRatComplex q ^ k := by
  induction k with
  | zero => simp [noisyGaussianPower]
  | succ k ih => simp [noisyGaussianPower, ih, pow_succ']

/-- Full cleared Hermitian projection at the declared nominal cap. -/
def noisyHermitianData (as : List GaussianRat) : List GaussianRat :=
  gscale (1 / 2, 0) (gaddList as (as.reverse.map gconj))

theorem noisy_hermitian_data_decode (as : List GaussianRat) (N : ℕ)
    (hlen : as.length = N + 1) :
    dataPolynomial (noisyHermitianData as) =
      C (1 / 2) * (dataPolynomial as + ((dataPolynomial as).map (starRingEnd ℂ)).reflect N) := by
  rw [noisyHermitianData, dataPolynomial_scale, dataPolynomial_add,
    noisy_reverse_conj_decode as N hlen]
  congr 2
  simp [gaussianRatComplex]

theorem noisy_hermitian_data_length (as : List GaussianRat) :
    (noisyHermitianData as).length = as.length := by
  simp only [noisyHermitianData, gscale, List.length_map, noisy_gadd_length, List.length_reverse,
    max_self]

theorem noisy_hermitian_middle_real (as : List GaussianRat) (n : ℕ)
    (hlen : as.length = 2 * n + 1) :
    ((dataPolynomial (noisyHermitianData as)).coeff n).im = 0 := by
  rw [noisy_hermitian_data_decode as (2 * n) hlen]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_reflect, Polynomial.coeff_map, Polynomial.revAt_le (by omega : n ≤ 2 * n)]
  have hi : 2 * n - n = n := by omega
  simp [hi, Complex.mul_im]

def noisyHalfData (as : List GaussianRat) (n : ℕ) : List GaussianRat :=
  List.ofFn (fun i : Fin (n + 1) => as.getD (n + i.val) gzero)

theorem noisy_half_data_length (as : List GaussianRat) (n : ℕ) :
    (noisyHalfData as n).length = n + 1 := by simp [noisyHalfData]

theorem noisy_half_data_get (as : List GaussianRat) (n : ℕ) (j : Fin (n + 1)) :
    (noisyHalfData as n).getD j.val gzero = as.getD (n + j.val) gzero := by
  rw [List.getD_eq_getElem _ _ (by simpa [noisyHalfData] using j.isLt)]
  exact List.getElem_ofFn (f := fun i : Fin (n + 1) => as.getD (n + i.val) gzero)
    (by simpa only [List.length_ofFn] using j.isLt)

structure NoisyContactProfileResult where
  locator : NoisyContactLocatorResult
  encodedSelected : GaussianIntegerFraction
  source : BoundaryReinsertionPacket
  quotient : BoundaryReinsertionPacket
  phased : List GaussianRat
  profile : BoundaryReinsertionPacket
  half : List GaussianRat

/-- Actual source-to-profile algebra. Neither the true contact/profile nor a
remainder-zero witness is supplied. Real positivity/error bounds are separate. -/
def noisyContactProfile (xs : List GaussianRat) (d m : ℕ) (κ B ρ : ℚ) : NoisyContactProfileResult :=
  let loc := countedNoisyContactLocator xs κ B ρ
  let root := noisyPointPacket loc.selected
  let src := noisySourcePacket (noisySourceDefect xs d)
  let quotient := noisyFixedQuotient root (2 * m) src
  let phase := noisyGaussianPower (gsub gzero loc.selected) m
  let phased := gscale phase (noisyPacketData quotient)
  let projected := noisyHermitianData phased
  ⟨loc, root, src, quotient, phased, noisySourcePacket projected, noisyHalfData projected (d - m)⟩

/-- Full algebraic original-packet consumer: actual defect, unconditional power
quotient, phase and Hermitian projection. It does NOT assume or conclude Gamma. -/
theorem noisy_contact_profile_algebra (d m : ℕ) (xs : List GaussianRat) (κ B ρ : ℚ)
    (hlen : xs.length = d + 1) (hm : m ≤ d) :
    let loc := countedNoisyContactLocator xs κ B ρ
    let σ := gaussianRatComplex loc.selected
    let P := dataPolynomial xs
    let F := X ^ d - P * ((P.map (starRingEnd ℂ)).reflect d)
    let Q := F /ₘ ((X - C σ) ^ (2 * m))
    let J := C ((-σ) ^ m) * Q
    let n := d - m
    let out := noisyContactProfile xs d m κ B ρ
    out.locator = loc ∧
    0 < out.encodedSelected.denominator ∧ gaussianPointValue out.encodedSelected = σ ∧
    0 < out.source.denominator ∧ out.source.coefficients.length = 2 * d + 1 ∧
    boundaryReinsertionPolynomial out.source = F ∧
    0 < out.quotient.denominator ∧ out.quotient.coefficients.length = 2 * n + 1 ∧
    boundaryReinsertionPolynomial out.quotient = Q ∧
    out.phased.length = 2 * n + 1 ∧ dataPolynomial out.phased = J ∧
    0 < out.profile.denominator ∧ out.profile.coefficients.length = 2 * n + 1 ∧
    boundaryReinsertionPolynomial out.profile =
      C (1 / 2) * (J + (J.map (starRingEnd ℂ)).reflect (2 * n)) ∧
    out.half.length = n + 1 ∧
    (∀ j : Fin (n + 1), gaussianRatComplex (out.half.getD j.val gzero) =
      (boundaryReinsertionPolynomial out.profile).coeff (n + j.val)) ∧
    (gaussianRatComplex (out.half.getD 0 gzero)).im = 0 := by
  let loc := countedNoisyContactLocator xs κ B ρ
  let σ := gaussianRatComplex loc.selected
  let src := noisySourcePacket (noisySourceDefect xs d)
  let root := noisyPointPacket loc.selected
  let q := noisyFixedQuotient root (2 * m) src
  let n := d - m
  let phase := noisyGaussianPower (gsub gzero loc.selected) m
  let js := gscale phase (noisyPacketData q)
  let ss := noisyHermitianData js
  have hroot : 0 < root.denominator := noisy_point_packet_positive _
  have hrootval : gaussianPointValue root = σ := noisy_point_packet_decode _
  have hsrc : 0 < src.denominator := noisy_source_packet_positive _
  have hsrclen : src.coefficients.length = 2 * d + 1 := by
    rw [noisy_source_packet_length, noisy_source_defect_length xs d hlen]
  have hsrcval : boundaryReinsertionPolynomial src = X ^ d -
      dataPolynomial xs * ((dataPolynomial xs).map (starRingEnd ℂ)).reflect d := by
    rw [noisy_source_packet_decode, noisy_source_defect_decode, noisy_reverse_conj_decode xs d hlen]
  have hq := noisy_fixed_quotient_correct root (2 * m) src hsrc hroot
  have hqlen : q.coefficients.length = 2 * n + 1 := by
    change (noisyFixedQuotient root (2 * m) src).coefficients.length = _
    rw [hq.1, hsrclen]
    dsimp [n]
    omega
  have hqval := hq.2.2
  rw [hsrcval, hrootval] at hqval
  have hjslen : js.length = 2 * n + 1 := by
    simpa only [js, gscale, noisyPacketData, List.length_map] using hqlen
  have hphase : gaussianRatComplex phase = (-σ) ^ m := by
    simp [phase, noisy_gaussian_power_decode, complex_gsub, σ]
  have hjsval : dataPolynomial js = C ((-σ) ^ m) * boundaryReinsertionPolynomial q := by
    rw [dataPolynomial_scale, hphase, noisy_packet_data_decode]
  have hsslen : ss.length = 2 * n + 1 := by rw [noisy_hermitian_data_length]; exact hjslen
  have hssval := noisy_hermitian_data_decode js (2 * n) hjslen
  have hmid := noisy_hermitian_middle_real js n hjslen
  change loc = loc ∧ 0 < root.denominator ∧ gaussianPointValue root = σ ∧
    0 < src.denominator ∧ src.coefficients.length = 2 * d + 1 ∧ _
  refine ⟨rfl, hroot, hrootval, hsrc, hsrclen, hsrcval, hq.2.1, hqlen, hqval,
    hjslen, ?_, noisy_source_packet_positive ss, ?_, ?_, noisy_half_data_length ss n, ?_, ?_⟩
  · change dataPolynomial js = _
    rw [hjsval, hqval]
  · change (noisySourcePacket ss).coefficients.length = 2 * n + 1
    rw [noisy_source_packet_length]
    exact hsslen
  · change boundaryReinsertionPolynomial (noisySourcePacket ss) = _
    rw [noisy_source_packet_decode, hssval, hjsval, hqval]
  · intro j
    change gaussianRatComplex ((noisyHalfData ss n).getD j.val gzero) =
      (boundaryReinsertionPolynomial (noisySourcePacket ss)).coeff (n + j.val)
    rw [noisy_half_data_get, noisy_source_packet_decode, dataPolynomial_coeff]
  · change (gaussianRatComplex ((noisyHalfData ss n).getD 0 gzero)).im = 0
    rw [noisy_half_data_get ss n ⟨0, by omega⟩]
    simpa only [Nat.add_zero, dataPolynomial_coeff] using hmid

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
