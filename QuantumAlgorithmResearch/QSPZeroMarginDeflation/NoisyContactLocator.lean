module

public import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.MinMax
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.NormCast
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega
public import Qatlib.Concepts.NativeNumerics.PhaseSynthesis.GaussianResponseData
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralInputAccuracy
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-!
# Exact finite noisy-contact locator

Execution reads finite Gaussian rational coefficients and rational grid controls.
True source/contact/profile objects occur only in correctness theorem binders.
The cached-score fold evaluates native Horner once per sample and keeps first ties.
Structural counters are sample and Horner coefficient visits, not total input
reads, rational bit/GCD time, heap bounds or phase/physical-circuit guarantees.
Unlike the streaming Python scan, this Lean execution materializes a candidate list.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation


private noncomputable def locatorChart (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

private theorem locator_den_ne (t : ℝ) :
    (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [Complex.mul_re] at hr

private theorem locator_den_norm (t : ℝ) :
    1 ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
  simpa [Complex.mul_re] using
    (Complex.re_le_norm ((1 : ℂ) - (t : ℂ) * Complex.I))

private theorem locator_chord (t v : ℝ) :
    ‖locatorChart t - locatorChart v‖ ≤ 2 * |t-v| := by
  have hid : locatorChart t - locatorChart v =
      ((((2 * (t-v) : ℝ) : ℂ) * Complex.I) /
        (((1 : ℂ) - (t : ℂ)*Complex.I) *
          ((1 : ℂ) - (v : ℂ)*Complex.I))) := by
    dsimp [locatorChart]
    push_cast
    have ht : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
      simpa only [mul_comm] using locator_den_ne t
    have hv : (1 : ℂ) - Complex.I * (v : ℂ) ≠ 0 := by
      simpa only [mul_comm] using locator_den_ne v
    field_simp [locator_den_ne t, locator_den_ne v, ht, hv]
    ring
  have hn : ‖(((2*(t-v) : ℝ) : ℂ)*Complex.I)‖ = 2*|t-v| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_mul]
    norm_num
  have hd : 1 ≤ ‖((1 : ℂ)-(t : ℂ)*Complex.I) *
      ((1 : ℂ)-(v : ℂ)*Complex.I)‖ := by
    rw [norm_mul]
    simpa only [one_mul] using
      (mul_le_mul (locator_den_norm t) (locator_den_norm v)
        (show (0 : ℝ) ≤ 1 by norm_num)
        (norm_nonneg ((1 : ℂ)-(t : ℂ)*Complex.I)))
  rw [hid, norm_div, hn]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).2
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*|t-v| by positivity)

private theorem locator_hemisphere_inverse (w : ℂ)
    (hw : ‖w‖=1) (hre : 0 ≤ w.re) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ locatorChart t = w := by
  let t : ℝ := w.im / (1+w.re)
  have hd : 0 < 1+w.re := by linarith
  have hb : -1 ≤ w.im ∧ w.im ≤ 1 := by
    apply abs_le.mp
    simpa only [hw] using Complex.abs_im_le_norm w
  have hs : w.re^2+w.im^2=1 := by
    have h := congrArg (fun r : ℝ => r^2) hw
    change ‖w‖ ^ 2 = 1 ^ 2 at h
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    norm_num at h
    nlinarith [h]
  refine ⟨t, ?_, ?_, ?_⟩
  · dsimp [t]
    apply (le_div_iff₀ hd).2
    linarith [hb.1]
  · dsimp [t]
    apply (div_le_iff₀ hd).2
    linarith [hb.2]
  · unfold locatorChart
    apply (div_eq_iff (locator_den_ne t)).2
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;>
      dsimp [t] <;> field_simp [ne_of_gt hd] <;> nlinarith [hs]

def noisyCircleParameter (N : ℕ) (i : Fin (2*N+1)) : ℚ :=
  ((i.val : ℚ) - (N : ℚ)) / (N : ℚ)

def noisyCirclePoint (N : ℕ) (b : Bool) (i : Fin (2*N+1)) : GaussianRat :=
  let z := cayleyRat (noisyCircleParameter N i)
  if b then (-z.1,-z.2) else z

def noisyCircleCandidates (N : ℕ) : List (Bool × Fin (2*N+1)) :=
  (List.finRange (2*N+1)).map (fun i => (false,i)) ++
  (List.finRange (2*N+1)).map (fun i => (true,i))

private theorem locator_candidates_mem (N : ℕ) (b : Bool)
    (i : Fin (2*N+1)) : (b,i) ∈ noisyCircleCandidates N := by
  unfold noisyCircleCandidates
  cases b with
  | false =>
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  | true =>
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

private theorem locator_decode_neg (z : GaussianRat) :
    gaussianRatComplex (-z.1,-z.2) = -gaussianRatComplex z := by
  simp only [gaussianRatComplex, Rat.cast_neg]
  ring

private theorem locator_point_decode (N : ℕ) (b : Bool)
    (i : Fin (2*N+1)) :
    gaussianRatComplex (noisyCirclePoint N b i) =
      if b then -locatorChart (noisyCircleParameter N i : ℝ)
      else locatorChart (noisyCircleParameter N i : ℝ) := by
  have hb : gaussianRatComplex (cayleyRat (noisyCircleParameter N i)) =
      locatorChart (noisyCircleParameter N i : ℝ) := by
    simpa only [locatorChart, Complex.ofReal_ratCast] using
      gaussianRatComplex_cayleyRat (noisyCircleParameter N i)
  cases b with
  | false =>
      change gaussianRatComplex (cayleyRat (noisyCircleParameter N i)) = _
      exact hb
  | true =>
      change gaussianRatComplex (-(cayleyRat (noisyCircleParameter N i)).1,
        -(cayleyRat (noisyCircleParameter N i)).2) = _
      rw [locator_decode_neg, hb]
      simp

private theorem locator_nearest_index (N : ℕ) (hN : 0<N)
    (t : ℝ) (ht0 : -1≤t) (ht1 : t≤1) :
    ∃ i : Fin (2*N+1),
      |(noisyCircleParameter N i : ℝ)-t| ≤ 1/(2*(N : ℝ)) := by
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  let j : ℤ := round ((N : ℝ)*t)
  have hjr : |(N : ℝ)*t-(j : ℝ)| ≤ 1/2 :=
    abs_sub_round ((N : ℝ)*t)
  have hx0 : -(N : ℝ) ≤ (N : ℝ)*t := by
    nlinarith [mul_nonneg hNr.le (show 0≤t+1 by linarith)]
  have hx1 : (N : ℝ)*t ≤ (N : ℝ) := by
    nlinarith [mul_nonneg hNr.le (show 0≤1-t by linarith)]
  have hloR : -(N : ℝ)-1 < (j : ℝ) := by
    linarith [(abs_le.mp hjr).2]
  have hhiR : (j : ℝ)<(N : ℝ)+1 := by
    linarith [(abs_le.mp hjr).1]
  have hloZ : -(N : ℤ)-1<j := by exact_mod_cast hloR
  have hhiZ : j<(N : ℤ)+1 := by exact_mod_cast hhiR
  have hlo : -(N : ℤ)≤j := by omega
  have hhi : j≤(N : ℤ) := by omega
  have hsum : 0≤j+(N : ℤ) := by omega
  let i : Fin (2*N+1) := ⟨(j+(N : ℤ)).toNat, by omega⟩
  have hi : (i.val : ℤ)-(N : ℤ)=j := by
    dsimp [i]
    omega
  have hparam : (noisyCircleParameter N i : ℝ) = (j : ℝ)/(N : ℝ) := by
    dsimp [noisyCircleParameter]
    push_cast
    have hh : (i.val : ℝ)-(N : ℝ)=(j : ℝ) := by exact_mod_cast hi
    rw [hh]
  refine ⟨i, ?_⟩
  rw [hparam]
  have hid : (j : ℝ)/(N : ℝ)-t = ((j : ℝ)-(N : ℝ)*t)/(N : ℝ) := by
    field_simp [ne_of_gt hNr]
  rw [hid, abs_div, abs_of_pos hNr]
  calc
    _ ≤ (1/2)/(N : ℝ) := div_le_div_of_nonneg_right
      (by simpa only [abs_sub_comm] using hjr) hNr.le
    _ = 1/(2*(N : ℝ)) := by field_simp

private theorem locator_hemisphere_nearest (N : ℕ) (hN : 0<N)
    (w : ℂ) (hw : ‖w‖=1) (hre : 0≤w.re) :
    ∃ i : Fin (2*N+1),
      ‖locatorChart (noisyCircleParameter N i : ℝ)-w‖ ≤ 1/(N : ℝ) := by
  obtain ⟨t,ht0,ht1,ht⟩ := locator_hemisphere_inverse w hw hre
  obtain ⟨i,hi⟩ := locator_nearest_index N hN t ht0 ht1
  refine ⟨i, ?_⟩
  rw [←ht]
  calc
    _ ≤ 2*|(noisyCircleParameter N i : ℝ)-t| := locator_chord _ _
    _ ≤ 2*(1/(2*(N : ℝ))) := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = 1/(N : ℝ) := by field_simp

theorem noisy_circle_candidates_nearest (N : ℕ) (hN : 0<N)
    (τ : ℂ) (hτ : ‖τ‖=1) :
    ∃ a ∈ noisyCircleCandidates N,
      ‖gaussianRatComplex (noisyCirclePoint N a.1 a.2)-τ‖ ≤ 1/(N : ℝ) := by
  by_cases h : 0≤τ.re
  · obtain ⟨i,hi⟩ := locator_hemisphere_nearest N hN τ hτ h
    refine ⟨(false,i),locator_candidates_mem N false i,?_⟩
    rw [locator_point_decode]
    change ‖locatorChart (noisyCircleParameter N i : ℝ)-τ‖ ≤ 1/(N : ℝ)
    exact hi
  · have hn : ‖-τ‖=1 := by simpa only [norm_neg] using hτ
    have hr : 0≤(-τ).re := by
      simp only [Complex.neg_re]
      linarith
    obtain ⟨i,hi⟩ := locator_hemisphere_nearest N hN (-τ) hn hr
    refine ⟨(true,i),locator_candidates_mem N true i,?_⟩
    rw [locator_point_decode]
    change ‖-locatorChart (noisyCircleParameter N i : ℝ)-τ‖ ≤ 1/(N : ℝ)
    rw [show -locatorChart (noisyCircleParameter N i : ℝ)-τ =
        -(locatorChart (noisyCircleParameter N i : ℝ)-(-τ)) by ring,
      norm_neg]
    exact hi

theorem noisy_circle_candidates_length (N : ℕ) :
    (noisyCircleCandidates N).length = 4*N+2 := by
  simp only [noisyCircleCandidates, List.length_append,
    List.length_map, List.length_finRange]
  omega

theorem noisy_circle_point_norm (N : ℕ) (b : Bool)
    (i : Fin (2*N+1)) :
    ‖gaussianRatComplex (noisyCirclePoint N b i)‖=1 := by
  have h := (rational_cayley_unit_phase_and_angle
    (noisyCircleParameter N i)).1
  cases b with
  | false =>
      change ‖gaussianRatComplex (cayleyRat (noisyCircleParameter N i))‖=1
      exact h
  | true =>
      change ‖gaussianRatComplex (-(cayleyRat (noisyCircleParameter N i)).1,
        -(cayleyRat (noisyCircleParameter N i)).2)‖=1
      rw [locator_decode_neg, norm_neg]
      exact h

open Qatlib Polynomial

/-- Native Horner and its actual coefficient-visit counter. -/
def countedNoisyHorner (xs : List GaussianRat) (z : GaussianRat) : GaussianRat × ℕ :=
  match xs with
  | [] => (gzero, 0)
  | a :: tail =>
      let r := countedNoisyHorner tail z
      (gadd a (gmul z r.1), r.2 + 1)

theorem counted_noisy_horner_visits (xs : List GaussianRat) (z : GaussianRat) :
    (countedNoisyHorner xs z).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp [countedNoisyHorner, ih]

theorem counted_noisy_horner_decode (xs : List GaussianRat) (z : GaussianRat) :
    gaussianRatComplex (countedNoisyHorner xs z).1 =
      (dataPolynomial xs).eval (gaussianRatComplex z) := by
  induction xs with
  | nil => simp [countedNoisyHorner]
  | cons a tail ih =>
      simp [countedNoisyHorner, complex_gadd, complex_gmul, dataPolynomial_cons, ih]

/-- Signed observed defect; never absolute-value/clamp a negative sample. -/
def countedNoisyScore (xs : List GaussianRat) (z : GaussianRat) : ℚ × ℕ :=
  let r := countedNoisyHorner xs z
  (1 - (r.1.1 ^ 2 + r.1.2 ^ 2), r.2)

def noisyNativeScore (xs : List GaussianRat) (z : GaussianRat) : ℚ :=
  (countedNoisyScore xs z).1

theorem counted_noisy_score_visits (xs : List GaussianRat) (z : GaussianRat) :
    (countedNoisyScore xs z).2 = xs.length :=
  counted_noisy_horner_visits xs z

private theorem noisy_normsq_decode (z : GaussianRat) :
    ((z.1 ^ 2 + z.2 ^ 2 : ℚ) : ℝ) = ‖gaussianRatComplex z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [gaussianRatComplex, pow_two]

theorem noisy_native_score_decode (xs : List GaussianRat) (z : GaussianRat) :
    (noisyNativeScore xs z : ℝ) =
      1 - ‖(dataPolynomial xs).eval (gaussianRatComplex z)‖ ^ 2 := by
  unfold noisyNativeScore countedNoisyScore
  rw [Rat.cast_sub, Rat.cast_one, noisy_normsq_decode, counted_noisy_horner_decode]

/-- A cached best value/score, not a real-score oracle or a list of scored points. -/
structure NoisyCircleScanState where
  best : Option (GaussianRat × ℚ)
  sampleVisits : ℕ
  hornerCoefficientVisits : ℕ

def noisyCircleInitial : NoisyCircleScanState := ⟨none, 0, 0⟩

/-- Exactly one counted Horner per current point; strict comparison keeps first ties. -/
def noisyCircleScanStep (xs : List GaussianRat) (st : NoisyCircleScanState)
    (z : GaussianRat) : NoisyCircleScanState :=
  let r := countedNoisyScore xs z
  ⟨List.argAux (fun (a b : GaussianRat × ℚ) => a.2 < b.2) st.best (z, r.1),
    st.sampleVisits + 1, st.hornerCoefficientVisits + r.2⟩

def countedNoisyScan (xs points : List GaussianRat)
    (initial : NoisyCircleScanState) : NoisyCircleScanState :=
  points.foldl (noisyCircleScanStep xs) initial

theorem counted_noisy_scan_best (xs points : List GaussianRat)
    (initial : NoisyCircleScanState) :
    (countedNoisyScan xs points initial).best =
      (points.map (fun z => (z, noisyNativeScore xs z))).foldl
        (List.argAux (fun (a b : GaussianRat × ℚ) => a.2 < b.2)) initial.best := by
  induction points generalizing initial with
  | nil => rfl
  | cons z tail ih =>
      simpa only [countedNoisyScan, List.foldl_cons, List.map_cons,
        noisyCircleScanStep, noisyNativeScore] using ih (noisyCircleScanStep xs initial z)

theorem counted_noisy_scan_samples (xs points : List GaussianRat)
    (initial : NoisyCircleScanState) :
    (countedNoisyScan xs points initial).sampleVisits = initial.sampleVisits + points.length := by
  induction points generalizing initial with
  | nil => simp [countedNoisyScan]
  | cons z tail ih =>
      change (countedNoisyScan xs tail (noisyCircleScanStep xs initial z)).sampleVisits = _
      rw [ih]
      simp only [noisyCircleScanStep, List.length_cons]
      omega

theorem counted_noisy_scan_horner_visits (xs points : List GaussianRat)
    (initial : NoisyCircleScanState) :
    (countedNoisyScan xs points initial).hornerCoefficientVisits =
      initial.hornerCoefficientVisits + xs.length * points.length := by
  induction points generalizing initial with
  | nil => simp [countedNoisyScan]
  | cons z tail ih =>
      change (countedNoisyScan xs tail (noisyCircleScanStep xs initial z)).hornerCoefficientVisits = _
      rw [ih]
      simp only [noisyCircleScanStep, counted_noisy_score_visits, List.length_cons, Nat.mul_succ]
      omega

/-- Scored mapping is a proof interpretation only; the runtime fold caches just one best pair. -/
theorem counted_noisy_scan_argmin (xs points : List GaussianRat) :
    (countedNoisyScan xs points noisyCircleInitial).best =
      (points.map (fun z => (z, noisyNativeScore xs z))).argmin Prod.snd := by
  rw [counted_noisy_scan_best]
  rfl

theorem counted_noisy_scan_best_spec (xs points : List GaussianRat)
    (selected : GaussianRat × ℚ)
    (hselected : (countedNoisyScan xs points noisyCircleInitial).best = some selected) :
    selected.1 ∈ points ∧ selected.2 = noisyNativeScore xs selected.1 ∧
      ∀ z ∈ points, selected.2 ≤ noisyNativeScore xs z := by
  have harg : (points.map (fun z => (z, noisyNativeScore xs z))).argmin Prod.snd = some selected :=
    (counted_noisy_scan_argmin xs points).symm.trans hselected
  have hmem : selected ∈ (points.map (fun z => (z, noisyNativeScore xs z))).argmin Prod.snd := by
    rw [harg]
    simp
  obtain ⟨z, hz, heq⟩ := List.mem_map.mp (List.argmin_mem hmem)
  have hfirst : z = selected.1 := congrArg Prod.fst heq
  have hscore : noisyNativeScore xs z = selected.2 := congrArg Prod.snd heq
  refine ⟨hfirst ▸ hz, ?_, ?_⟩
  · simpa only [hfirst] using hscore.symm
  · intro w hw
    exact List.le_of_mem_argmin (List.mem_map.mpr ⟨w, hw, rfl⟩) hmem

open Qatlib Polynomial
open scoped BigOperators

private theorem noisy_locator_distance_lt (x y κ B ρ ν : ℝ) (m : ℕ)
    (hy : 0 ≤ y) (hκ : 0 < κ) (hκB : κ ≤ B)
    (hρ : 0 < ρ) (hm : 1 ≤ m)
    (hy_near : y ≤ κ * ρ / (2 * B))
    (hcomparison : κ * x ^ (2 * m) ≤ B * y ^ (2 * m) + 2 * ν)
    (hnoise : ν ≤ κ * ρ ^ (2 * m) / 4) : x < ρ := by
  have hB : 0 < B := lt_of_lt_of_le hκ hκB
  let a : ℝ := κ / (2 * B)
  have ha0 : 0 ≤ a := div_nonneg hκ.le (by positivity)
  have haHalf : a ≤ 1 / 2 := by
    dsimp [a]
    apply (div_le_iff₀ (show 0 < 2 * B by positivity)).2
    nlinarith
  have ha1 : a ≤ 1 := le_trans haHalf (by norm_num)
  have hpower : a ^ (2 * m) ≤ a ^ 2 :=
    pow_le_pow_of_le_one ha0 ha1 (by omega : 2 ≤ 2 * m)
  have haSquare : a ^ 2 ≤ a / 2 := by
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 / 2 - a by linarith)]
  have hscaled : B * a ^ (2 * m) ≤ κ / 4 := by
    calc
      _ ≤ B * a ^ 2 := mul_le_mul_of_nonneg_left hpower hB.le
      _ ≤ B * (a / 2) := mul_le_mul_of_nonneg_left haSquare hB.le
      _ = κ / 4 := by dsimp [a]; field_simp; norm_num
  have hy' : y ≤ a * ρ := by
    have hform : κ * ρ / (2 * B) = a * ρ := by dsimp [a]; ring
    exact hy_near.trans_eq hform
  have hnearEnergy : B * y ^ (2 * m) ≤ κ * ρ ^ (2 * m) / 4 := by
    calc
      _ ≤ B * (a * ρ) ^ (2 * m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' _) hB.le
      _ = (B * a ^ (2 * m)) * ρ ^ (2 * m) := by rw [mul_pow]; ring
      _ ≤ (κ / 4) * ρ ^ (2 * m) :=
        mul_le_mul_of_nonneg_right hscaled (pow_nonneg hρ.le _)
      _ = κ * ρ ^ (2 * m) / 4 := by ring
  by_contra hnot
  have hrx : ρ ≤ x := le_of_not_gt hnot
  have hp : κ * ρ ^ (2 * m) ≤ κ * x ^ (2 * m) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hrx _) hκ.le
  have hpos : 0 < κ * ρ ^ (2 * m) := mul_pos hκ (pow_pos hρ _)
  nlinarith

private theorem noisy_packet_polynomial (d : ℕ) (xs : List GaussianRat)
    (hlen : xs.length = d + 1) :
    dataPolynomial xs = generalFloorInput
      (fun i : Fin (d + 1) => gaussianRatComplex (xs.getD i.val gzero)) := by
  classical
  ext k
  rw [dataPolynomial_coeff, generalFloorInput, laurentCoefficientPolynomial_coeff]
  split_ifs with hk
  · rfl
  · rw [List.getD_eq_default xs gzero (by omega), complex_gzero]

private theorem noisy_pair_mass (q : GaussianRat) :
    ‖gaussianRatComplex q‖ ≤ ((|q.1| + |q.2| : ℚ) : ℝ) := by
  simpa [gaussianRatComplex] using
    Complex.norm_le_abs_re_add_abs_im (gaussianRatComplex q)

private theorem noisy_source_mass (d : ℕ) (xs : List GaussianRat)
    (p : Fin (d + 1) → ℂ) (δ : ℚ)
    (hnoise : (∑ i, ‖p i - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ)) :
    (∑ i, ‖p i‖) ≤
      (((∑ i : Fin (d + 1), (|(xs.getD i.val gzero).1| + |(xs.getD i.val gzero).2|)) + δ : ℚ) : ℝ) := by
  calc
    _ ≤ ∑ i : Fin (d + 1),
          (‖p i - gaussianRatComplex (xs.getD i.val gzero)‖ +
            ‖gaussianRatComplex (xs.getD i.val gzero)‖) := by
      exact Finset.sum_le_sum (fun i _ => norm_le_norm_sub_add _ _)
    _ = (∑ i, ‖p i - gaussianRatComplex (xs.getD i.val gzero)‖) +
        ∑ i : Fin (d + 1), ‖gaussianRatComplex (xs.getD i.val gzero)‖ :=
      Finset.sum_add_distrib
    _ ≤ (δ : ℝ) + ∑ i : Fin (d + 1),
        (((|(xs.getD i.val gzero).1| + |(xs.getD i.val gzero).2| : ℚ) : ℝ)) :=
      add_le_add hnoise (Finset.sum_le_sum (fun i _ => noisy_pair_mass _))
    _ = _ := by push_cast; ring

private theorem noisy_source_circle_norm (d : ℕ) (p : Fin (d + 1) → ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput p).eval z‖ ≤ ∑ i, ‖p i‖ := by
  have h := general_input_circle_error d p (fun _ => 0) z hz
  simpa [generalFloorInput, laurentCoefficientPolynomial] using h

def noisyCirclePoints (N : ℕ) : List GaussianRat :=
  (noisyCircleCandidates N).map (fun a => noisyCirclePoint N a.1 a.2)

theorem noisy_circle_points_length (N : ℕ) :
    (noisyCirclePoints N).length = 4 * N + 2 := by
  simp only [noisyCirclePoints, List.length_map, noisy_circle_candidates_length]

theorem noisy_circle_points_unit (N : ℕ) (z : GaussianRat)
    (hz : z ∈ noisyCirclePoints N) : ‖gaussianRatComplex z‖ = 1 := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
  exact noisy_circle_point_norm N a.1 a.2

theorem noisy_circle_points_nearest (N : ℕ) (hN : 0 < N) (τ : ℂ) (hτ : ‖τ‖ = 1) :
    ∃ z ∈ noisyCirclePoints N, ‖gaussianRatComplex z - τ‖ ≤ 1 / (N : ℝ) := by
  obtain ⟨a, ha, hnear⟩ := noisy_circle_candidates_nearest N hN τ hτ
  exact ⟨noisyCirclePoint N a.1 a.2, List.mem_map.mpr ⟨a, ha, rfl⟩, hnear⟩

/-- The actual finite execution result. Counters do not assert bit or heap complexity. -/
structure NoisyContactLocatorResult where
  selected : GaussianRat
  score : ℚ
  gridSize : ℕ
  sampleVisits : ℕ
  hornerCoefficientVisits : ℕ

def countedNoisyCircleGridScan (xs : List GaussianRat) (N : ℕ) : NoisyContactLocatorResult :=
  let st := countedNoisyScan xs (noisyCirclePoints N) noisyCircleInitial
  let best := st.best.getD (gone, 0)
  ⟨best.1, best.2, N, st.sampleVisits, st.hornerCoefficientVisits⟩

def noisyCircleGridSize (κ B ρ : ℚ) : ℕ := Nat.ceil (2 * B / (κ * ρ))

/-- No true source, contact, profile, or real-valued scoring oracle is an input. -/
def countedNoisyContactLocator (xs : List GaussianRat) (κ B ρ : ℚ) : NoisyContactLocatorResult :=
  countedNoisyCircleGridScan xs (noisyCircleGridSize κ B ρ)

theorem noisy_circle_grid_scan_selection (xs : List GaussianRat) (N : ℕ) :
    (countedNoisyCircleGridScan xs N).selected ∈ noisyCirclePoints N ∧
    (countedNoisyCircleGridScan xs N).score =
      noisyNativeScore xs (countedNoisyCircleGridScan xs N).selected ∧
    ∀ z ∈ noisyCirclePoints N,
      (countedNoisyCircleGridScan xs N).score ≤ noisyNativeScore xs z := by
  cases hbest : (countedNoisyScan xs (noisyCirclePoints N) noisyCircleInitial).best with
  | none =>
      have harg : ((noisyCirclePoints N).map (fun z => (z, noisyNativeScore xs z))).argmin Prod.snd = none :=
        (counted_noisy_scan_argmin xs (noisyCirclePoints N)).symm.trans hbest
      have hnil := List.argmin_eq_none.mp harg
      have hlength : (noisyCirclePoints N).length = 0 := by
        simpa only [List.length_map, List.length_nil] using congrArg List.length hnil
      rw [noisy_circle_points_length] at hlength
      omega
  | some selected =>
      have hspec := counted_noisy_scan_best_spec xs (noisyCirclePoints N) selected hbest
      simpa only [countedNoisyCircleGridScan, hbest, Option.getD_some] using hspec

theorem noisy_circle_grid_scan_counts (xs : List GaussianRat) (N : ℕ) :
    (countedNoisyCircleGridScan xs N).sampleVisits = 4 * N + 2 ∧
    (countedNoisyCircleGridScan xs N).hornerCoefficientVisits = xs.length * (4 * N + 2) := by
  simp only [countedNoisyCircleGridScan, counted_noisy_scan_samples,
    counted_noisy_scan_horner_visits, noisyCircleInitial, noisy_circle_points_length, zero_add]
  exact ⟨True.intro, True.intro⟩

private theorem noisy_circle_grid_bounds (κ B ρ : ℚ)
    (hκ : 0 < κ) (hκB : κ ≤ B) (hρ : 0 < ρ) :
    0 < noisyCircleGridSize κ B ρ ∧
    1 / (noisyCircleGridSize κ B ρ : ℝ) ≤ (κ : ℝ) * (ρ : ℝ) / (2 * (B : ℝ)) := by
  let N := noisyCircleGridSize κ B ρ
  have hB : 0 < B := lt_of_lt_of_le hκ hκB
  have hden : 0 < κ * ρ := mul_pos hκ hρ
  have hnum : 0 < 2 * B := by positivity
  have hceil : 2 * B / (κ * ρ) ≤ (N : ℚ) := Nat.le_ceil _
  have hNq : (0 : ℚ) < N := (div_pos hnum hden).trans_le hceil
  have hN : 0 < N := by exact_mod_cast hNq
  have hrec : (1 : ℚ) / (N : ℚ) ≤ κ * ρ / (2 * B) := by
    apply (div_le_div_iff₀ hNq hnum).2
    have hmul := (div_le_iff₀ hden).mp hceil
    nlinarith
  have hrecR : (((1 : ℚ) / (N : ℚ) : ℚ) : ℝ) ≤ ((κ * ρ / (2 * B) : ℚ) : ℝ) := by
    exact_mod_cast hrec
  push_cast at hrecR
  refine ⟨hN, ?_⟩
  simpa only [N] using hrecR

/-- Source-derived magnitude budget; no independent true-profile norm oracle. -/
def noisyPacketMass (d : ℕ) (xs : List GaussianRat) : ℚ :=
  ∑ i : Fin (d + 1), (|(xs.getD i.val gzero).1| + |(xs.getD i.val gzero).2|)

private theorem noisy_observed_error (d : ℕ) (xs : List GaussianRat)
    (hlen : xs.length = d + 1) (p : Fin (d + 1) → ℂ) (δ : ℚ)
    (hδ : 0 ≤ δ)
    (hdist : (∑ i, ‖p i - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ))
    (z : GaussianRat) (hz : ‖gaussianRatComplex z‖ = 1) :
    |(noisyNativeScore xs z : ℝ) -
      (1 - ‖(generalFloorInput p).eval (gaussianRatComplex z)‖ ^ 2)| ≤
      (((2 * (noisyPacketMass d xs + δ) + δ) * δ : ℚ) : ℝ) := by
  let Uq : ℚ := noisyPacketMass d xs + δ
  have hmass : (∑ i, ‖p i‖) ≤ (Uq : ℝ) := noisy_source_mass d xs p δ hdist
  have hnorm : ‖(generalFloorInput p).eval (gaussianRatComplex z)‖ ≤ (Uq : ℝ) :=
    (noisy_source_circle_norm d p _ hz).trans hmass
  have he := (general_input_circle_error d p
    (fun i => gaussianRatComplex (xs.getD i.val gzero)) (gaussianRatComplex z) hz).trans hdist
  rw [← noisy_packet_polynomial d xs hlen] at he
  have hs := squared_norm_error_of_norm_error
    ((generalFloorInput p).eval (gaussianRatComplex z))
    ((dataPolynomial xs).eval (gaussianRatComplex z)) (Uq : ℝ) (δ : ℝ)
    (by exact_mod_cast hδ) hnorm he
  rw [noisy_native_score_decode]
  rw [show 1 - ‖(dataPolynomial xs).eval (gaussianRatComplex z)‖ ^ 2 -
      (1 - ‖(generalFloorInput p).eval (gaussianRatComplex z)‖ ^ 2) =
      -(‖(dataPolynomial xs).eval (gaussianRatComplex z)‖ ^ 2 -
        ‖(generalFloorInput p).eval (gaussianRatComplex z)‖ ^ 2) by ring, abs_neg]
  convert hs using 1
  dsimp [Uq]
  push_cast
  ring

/-- Complete finite-input locator endpoint. All true-source/contact/profile values
are theorem-only comparison objects. Coverage, scoring and minimum selection are
proved from the actual executable packet/list, never supplied as oracles. -/
theorem counted_noisy_contact_locator_correct
    (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (p : Fin (d + 1) → ℂ) (τ : ℂ) (H : ℂ → ℝ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (_hmd : m ≤ d)
    (hκ : 0 < κ) (hκB : κ ≤ B) (hρ : 0 < ρ) (_hρ1 : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : ‖τ‖ = 1)
    (hdist : (∑ i, ‖p i - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ))
    (hdef : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput p).eval z‖ ^ 2 + ‖z - τ‖ ^ (2 * m) * H z = 1)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ H z ∧ H z ≤ (B : ℝ))
    (hbudget : (2 * (noisyPacketMass d xs + δ) + δ) * δ ≤ κ * ρ ^ (2 * m) / 4) :
    let N := noisyCircleGridSize κ B ρ
    let out := countedNoisyContactLocator xs κ B ρ
    out.gridSize = N ∧ out.sampleVisits = 4 * N + 2 ∧
      out.hornerCoefficientVisits = (d + 1) * (4 * N + 2) ∧
      ‖gaussianRatComplex out.selected‖ = 1 ∧
      ‖gaussianRatComplex out.selected - τ‖ < (ρ : ℝ) := by
  let N := noisyCircleGridSize κ B ρ
  let out := countedNoisyContactLocator xs κ B ρ
  let σ := gaussianRatComplex out.selected
  let ν : ℝ := (((2 * (noisyPacketMass d xs + δ) + δ) * δ : ℚ) : ℝ)
  have hgrid := noisy_circle_grid_bounds κ B ρ hκ hκB hρ
  have hselection : out.selected ∈ noisyCirclePoints N ∧
      out.score = noisyNativeScore xs out.selected ∧
      ∀ z ∈ noisyCirclePoints N, out.score ≤ noisyNativeScore xs z :=
    noisy_circle_grid_scan_selection xs N
  have hσ : ‖σ‖ = 1 := noisy_circle_points_unit N out.selected hselection.1
  obtain ⟨w, hw, hnear⟩ := noisy_circle_points_nearest N hgrid.1 τ hτ
  have hwunit := noisy_circle_points_unit N w hw
  have hminQ : noisyNativeScore xs out.selected ≤ noisyNativeScore xs w := by
    rw [← hselection.2.1]
    exact hselection.2.2 w hw
  have hmin : (noisyNativeScore xs out.selected : ℝ) ≤ (noisyNativeScore xs w : ℝ) := by
    exact_mod_cast hminQ
  have hsnoise := abs_le.mp (noisy_observed_error d xs hlen p δ hδ hdist out.selected hσ)
  have hwnoise := abs_le.mp (noisy_observed_error d xs hlen p δ hδ hdist w hwunit)
  have hdefσ := hdef σ hσ
  have hdefw := hdef (gaussianRatComplex w) hwunit
  have hlower := mul_le_mul_of_nonneg_right (hH σ hσ).1
    (pow_nonneg (norm_nonneg (σ - τ)) (2 * m))
  have hupper := mul_le_mul_of_nonneg_right (hH (gaussianRatComplex w) hwunit).2
    (pow_nonneg (norm_nonneg (gaussianRatComplex w - τ)) (2 * m))
  have hcomparison : (κ : ℝ) * ‖σ - τ‖ ^ (2 * m) ≤
      (B : ℝ) * ‖gaussianRatComplex w - τ‖ ^ (2 * m) + 2 * ν := by
    dsimp [σ, ν] at *
    nlinarith [hsnoise.1, hwnoise.2]
  have hν : ν ≤ (κ : ℝ) * (ρ : ℝ) ^ (2 * m) / 4 := by
    dsimp [ν]
    exact_mod_cast hbudget
  have hclose : ‖σ - τ‖ < (ρ : ℝ) :=
    noisy_locator_distance_lt ‖σ - τ‖ ‖gaussianRatComplex w - τ‖
      (κ : ℝ) (B : ℝ) (ρ : ℝ) ν m (norm_nonneg _)
      (by exact_mod_cast hκ) (by exact_mod_cast hκB) (by exact_mod_cast hρ) hm
      (hnear.trans hgrid.2) hcomparison hν
  have hcounts := noisy_circle_grid_scan_counts xs N
  refine ⟨rfl, hcounts.1, ?_, hσ, hclose⟩
  simpa only [N, countedNoisyContactLocator, hlen] using hcounts.2

/-- Original-polynomial wrapper: the theorem requires the coefficient-error and
degree-cap premises. The ghost source is never read or validated at runtime. -/
theorem counted_noisy_contact_locator_polynomial_correct
    (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0 < κ) (hκB : κ ≤ B) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hdegree : P.natDegree ≤ d) (hτ : ‖τ‖ = 1)
    (hdist : (∑ i : Fin (d + 1),
      ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ))
    (hdef : ∀ z : ℂ, ‖z‖ = 1 →
      ‖P.eval z‖ ^ 2 + ‖z - τ‖ ^ (2 * m) * H z = 1)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ H z ∧ H z ≤ (B : ℝ))
    (hbudget : (2 * (noisyPacketMass d xs + δ) + δ) * δ ≤ κ * ρ ^ (2 * m) / 4) :
    let N := noisyCircleGridSize κ B ρ
    let out := countedNoisyContactLocator xs κ B ρ
    out.gridSize = N ∧ out.sampleVisits = 4 * N + 2 ∧
      out.hornerCoefficientVisits = (d + 1) * (4 * N + 2) ∧
      ‖gaussianRatComplex out.selected‖ = 1 ∧
      ‖gaussianRatComplex out.selected - τ‖ < (ρ : ℝ) := by
  apply counted_noisy_contact_locator_correct d m xs κ B ρ δ
    (fun i => P.coeff i.val) τ H hlen hm hmd hκ hκB hρ hρ1 hδ hτ hdist
    ?_ hH hbudget
  simpa only [general_floor_input_of_coefficients d P hdegree] using hdef

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
