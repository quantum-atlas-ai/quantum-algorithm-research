import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalFrameCoordinates
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ScaledSqrt.SqrtBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! # Rational coordinates of the actual aligned Schmidt macro

The true positive-gain threshold is 25/32. Its wedge lower bound protects the
computed phase division. Inputs are rational raw vectors and the existing
nonfallback radius; no target-coordinate or operator-error certificate.
-/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalSchmidtCoordinates
open RationalDirectionIntervals PellRationalSelection UPMMacroPreparation WholeGraphMatchingEnergy

def mulPair (z w : GaussianRat) : GaussianRat := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def spinorData (x : Fin 3 → ℚ) (ρ ε : ℚ) : Fin 2 → GaussianRat :=
  RationalFrameCoordinates.spinorData x (RationalFrameCoordinates.radius x)
    (RationalFrameCoordinates.fuel ρ (RationalFrameCoordinates.radius x) ε)
def wedgeData (x y : Fin 3 → ℚ) (ρ ε : ℚ) : GaussianRat :=
  mulPair (spinorData x ρ ε 0) (spinorData y ρ ε 1) -
    mulPair (spinorData x ρ ε 1) (spinorData y ρ ε 0)
def phasePair (z : GaussianRat) : GaussianRat :=
  if z = (0, 0) then (1, 0) else
    ((z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2), 2 * z.1 * z.2 / (z.1 ^ 2 + z.2 ^ 2))
def phaseData (x y : Fin 3 → ℚ) (ρ δ : ℚ) : GaussianRat := phasePair (wedgeData x y ρ (δ / 2048))
def rootFuel (δ : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (128 / δ))
def rootUpper (δ : ℚ) : ℚ := (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket 50 8 (rootFuel δ)).2.1
def data (x y : Fin 3 → ℚ) (ρ δ : ℚ) : RationalQubit :=
  let z := phaseData x y ρ δ
  let s := rootUpper δ
  fun i j => if i = 0 then (if j = 0 then (7 / s, 0) else (-(z.1 / s), z.2 / s))
    else if j = 0 then (z.1 / s, z.2 / s) else (7 / s, 0)
def codes (ζ ρ : ℚ) (x y : Fin 3 → ℚ) : List FixedGateExecution.OneQubitOpcode :=
  PellGridTable.codes (PellGateParameters.precisionIndex ζ)
    (data x y ρ (RationalFrameCoordinates.coordinatePrecision ζ))

noncomputable section

def wedge (x y : Fin 3 → ℚ) : ℂ := spinorWedge
  (cartesianSpinor (exactDirection x)) (cartesianSpinor (exactDirection y))
def targetPhase (x y : Fin 3 → ℚ) : ℂ := alignedPhase (wedge x y)
def root : ℝ := Real.sqrt 50

theorem gaussianRatComplex_mul (z w : GaussianRat) :
    gaussianRatComplex (mulPair z w) = gaussianRatComplex z * gaussianRatComplex w := by
  apply Complex.ext <;> simp [mulPair, gaussianRatComplex, Complex.mul_re, Complex.mul_im]

theorem gaussianRatComplex_sub (z w : GaussianRat) :
    gaussianRatComplex (z - w) = gaussianRatComplex z - gaussianRatComplex w := by
  simp [gaussianRatComplex]
  ring

theorem gaussianRatComplex_eq_zero (z : GaussianRat) : gaussianRatComplex z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [gaussianRatComplex] at hr hi
    exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)
  · rintro rfl
    simp [gaussianRatComplex]

theorem phasePair_correct (z : GaussianRat) :
    gaussianRatComplex (phasePair z) = alignedPhase (gaussianRatComplex z) := by
  by_cases hz : z = (0, 0)
  · subst z
    simp [phasePair, gaussianRatComplex, alignedPhase]
  · have hc : gaussianRatComplex z ≠ 0 := fun h => hz ((gaussianRatComplex_eq_zero z).mp h)
    have hd : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≠ 0 := by
      intro he
      have h1 : (z.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (z.2 : ℝ)]
      have h2 : (z.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (z.1 : ℝ)]
      apply hz
      exact Prod.ext (by exact_mod_cast sq_eq_zero_iff.mp h1) (by exact_mod_cast sq_eq_zero_iff.mp h2)
    have hd' : (z.1 : ℝ) * z.1 + (z.2 : ℝ) * z.2 ≠ 0 := by simpa only [pow_two] using hd
    rw [phasePair, if_neg hz, alignedPhase, if_neg hc]
    apply Complex.ext <;> simp [gaussianRatComplex, Complex.div_re, Complex.div_im, Complex.normSq_apply, RCLike.star_def, pow_two]
    all_goals field_simp [hd', hd]
    all_goals ring

theorem phasePair_norm (z : GaussianRat) : ‖gaussianRatComplex (phasePair z)‖ = 1 := by
  rw [phasePair_correct]
  exact alignedPhase_norm _

theorem spinor_entry_norm (a : Fin 3 → ℝ) (ha : ∑ j, a j ^ 2 = 1) (i : Fin 2) :
    ‖cartesianSpinor a i‖ ≤ 1 := by
  have he : spinorFrame a i 0 = cartesianSpinor a i := by fin_cases i <;> rfl
  rw [← he]
  exact entry_norm_bound_of_unitary (spinorFrame_correct a ha).1 i 0

theorem spinorData_error (x : Fin 3 → ℚ) (ρ ε : ℚ) (hρ : 0 < ρ) (hε : 0 < ε)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (i : Fin 2) :
    ‖gaussianRatComplex (spinorData x ρ ε i) - cartesianSpinor (exactDirection x) i‖ ≤ 2 * (ε : ℝ) := by
  have h := RationalFrameCoordinates.spinorData_accuracy x ρ (RationalFrameCoordinates.radius x) ε
    hρ (RationalFrameCoordinates.radius_pos x) hε hlo (RationalFrameCoordinates.radius_bound x) i
  have ht := Complex.norm_le_abs_re_add_abs_im
    (gaussianRatComplex (spinorData x ρ ε i) - cartesianSpinor (exactDirection x) i)
  simp only [Complex.sub_re, Complex.sub_im] at ht
  have heR (z : GaussianRat) : (gaussianRatComplex z).re = (z.1 : ℝ) := by simp [gaussianRatComplex]
  have heI (z : GaussianRat) : (gaussianRatComplex z).im = (z.2 : ℝ) := by simp [gaussianRatComplex]
  rw [heR, heI] at ht
  change |((spinorData x ρ ε i).1 : ℝ) - _| ≤ _ ∧ |((spinorData x ρ ε i).2 : ℝ) - _| ≤ _ at h
  linarith

theorem product_error (a b c d : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a - c‖ ≤ 2 * ε) (hb : ‖b - d‖ ≤ 2 * ε) :
    ‖a * b - c * d‖ ≤ 4 * ε + 4 * ε ^ 2 := by
  have hn : ‖b‖ ≤ 1 + 2 * ε := by
    have ht := norm_add_le (b - d) d
    rw [sub_add_cancel] at ht
    linarith
  have he : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [he]
  have h := norm_add_le ((a - c) * b) (c * (b - d))
  rw [norm_mul, norm_mul] at h
  have h1 := mul_le_mul ha hn (norm_nonneg _) (by positivity : 0 ≤ 2 * ε)
  have h2 := mul_le_mul hc hb (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith

theorem wedgeData_error (x y : Fin 3 → ℚ) (ρ ε : ℚ) (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y) :
    ‖gaussianRatComplex (wedgeData x y ρ ε) - wedge x y‖ ≤ 16 * (ε : ℝ) := by
  have hεR : (0 : ℝ) ≤ ε := by exact_mod_cast hε.le
  have hεR1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have hprod (i j : Fin 2) := product_error
    (gaussianRatComplex (spinorData x ρ ε i)) (gaussianRatComplex (spinorData y ρ ε j))
    (cartesianSpinor (exactDirection x) i) (cartesianSpinor (exactDirection y) j) (ε : ℝ) hεR
    (spinor_entry_norm _ (exactDirection_unit x) i) (spinor_entry_norm _ (exactDirection_unit y) j)
    (spinorData_error x ρ ε hρ hε hx i) (spinorData_error y ρ ε hρ hε hy j)
  rw [wedgeData, gaussianRatComplex_sub, gaussianRatComplex_mul, gaussianRatComplex_mul, wedge, spinorWedge]
  have he (a b c d : ℂ) : a - b - (c - d) = (a - c) - (b - d) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (by nlinarith [hprod 0 1, hprod 1 0])

/-- This uses the real statement threshold 25/32, not a stronger 1/3 hypothesis. -/
theorem wedge_lower (x y : Fin 3 → ℚ)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y))) : 1 / 4 ≤ ‖wedge x y‖ := by
  have h := spinorWedge_norm_sq (exactDirection x) (exactDirection y) (exactDirection_unit x) (exactDirection_unit y)
  change ‖wedge x y‖ ^ 2 = _ at h
  unfold cardExcessGain blochInner at hg
  nlinarith [norm_nonneg (wedge x y)]

theorem alignedPhase_error (u w : ℂ) (hu : 1 / 8 ≤ ‖u‖) :
    ‖alignedPhase u - alignedPhase w‖ ≤ 16 * ‖u - w‖ := by
  have hupos : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp hupos.ne'
  have he : alignedPhase u - alignedPhase w = ((u - w) + alignedPhase w * (star w - star u)) / star u := by
    apply (eq_div_iff (star_ne_zero.mpr hu0)).mpr
    rw [sub_mul, alignedPhase_mul_star, mul_sub, alignedPhase_mul_star]
    ring
  rw [he, norm_div, norm_star]
  apply (div_le_iff₀ hupos).mpr
  have h := norm_add_le (u - w) (alignedPhase w * (star w - star u))
  rw [norm_mul, alignedPhase_norm, one_mul, ← star_sub, norm_star, norm_sub_rev w u] at h
  rw [← star_sub] at *
  nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (u - w))]

theorem phaseData_error (x y : Fin 3 → ℚ) (ρ δ : ℚ) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y))) :
    ‖gaussianRatComplex (phaseData x y ρ δ) - targetPhase x y‖ ≤ (δ : ℝ) / 8 := by
  have hε : (0 : ℚ) < δ / 2048 := by positivity
  have hε1 : δ / 2048 ≤ 1 := by linarith
  have he := wedgeData_error x y ρ (δ / 2048) hρ hε hε1 hx hy
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hlow := wedge_lower x y hg
  have ht := norm_add_le (wedge x y - gaussianRatComplex (wedgeData x y ρ (δ / 2048)))
    (gaussianRatComplex (wedgeData x y ρ (δ / 2048)))
  rw [sub_add_cancel, norm_sub_rev] at ht
  push_cast at he
  have hnum : 1 / 8 ≤ ‖gaussianRatComplex (wedgeData x y ρ (δ / 2048))‖ := by linarith
  rw [phaseData, phasePair_correct, targetPhase]
  exact (alignedPhase_error _ _ hnum).trans (by linarith)

theorem root_one_le : 1 ≤ root := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50)
  have hn := Real.sqrt_nonneg (50 : ℝ)
  dsimp [root]
  nlinarith

theorem rootUpper_error (δ : ℚ) (hδ : 0 < δ) :
    1 ≤ (rootUpper δ : ℝ) ∧ |(rootUpper δ : ℝ) - root| ≤ (δ : ℝ) / 16 := by
  have hceil : 128 / δ ≤ (Nat.ceil (128 / δ) : ℚ) := Nat.le_ceil _
  have hpow : (Nat.ceil (128 / δ) : ℚ) ≤ (2 : ℚ) ^ rootFuel δ := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (128 / δ))
  have hp := (div_le_iff₀ hδ).mp (hceil.trans hpow)
  have hprec : 8 / (2 : ℚ) ^ rootFuel δ ≤ δ / 16 := by
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ rootFuel δ)).mpr
    nlinarith
  obtain ⟨_, _, _, _, _, hw, _, hl, hu⟩ := Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 50 8 (rootFuel δ)
    (by norm_num) (by norm_num) (by norm_num)
  have hu' : root ≤ (rootUpper δ : ℝ) := hu
  have hl' : ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket 50 8 (rootFuel δ)).1 : ℝ) ≤ root := hl
  refine ⟨root_one_le.trans hu', ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu')]
  have hwR := congrArg (fun r : ℚ => (r : ℝ)) hw
  norm_num only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hwR
  have hprecR : ((8 / (2 : ℚ) ^ rootFuel δ : ℚ) : ℝ) ≤ ((δ / 16 : ℚ) : ℝ) := by exact_mod_cast hprec
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hprecR
  dsimp [rootUpper, root] at *
  linarith

/-- Certified coordinates of the original S_eta, not a replacement state. -/
theorem data_accuracy (x y : Fin 3 → ℚ) (ρ δ : ℚ) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y))) :
    Approximates (data x y ρ δ) (schmidtGate (targetPhase x y)) (δ : ℝ) := by
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have he := phaseData_error x y ρ δ hρ hδ hδ1 hx hy hg
  have hs := rootUpper_error δ hδ
  have hn : ‖targetPhase x y‖ = 1 := alignedPhase_norm _
  have hre := (Complex.abs_re_le_norm _).trans he
  have him := (Complex.abs_im_le_norm _).trans he
  simp only [Complex.sub_re, Complex.sub_im, gaussianRatComplex, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  have hquotR := RationalFrameCoordinates.quotient_error ((phaseData x y ρ δ).1 : ℝ)
    (targetPhase x y).re (rootUpper δ : ℝ) root hs.1 root_one_le
    ((Complex.abs_re_le_norm _).trans_eq hn)
  have hquotI := RationalFrameCoordinates.quotient_error ((phaseData x y ρ δ).2 : ℝ)
    (targetPhase x y).im (rootUpper δ : ℝ) root hs.1 root_one_le
    ((Complex.abs_im_le_norm _).trans_eq hn)
  have hR : |((phaseData x y ρ δ).1 / rootUpper δ : ℝ) - (targetPhase x y).re / root| ≤ (δ : ℝ) := by
    exact hquotR.trans (by linarith)
  have hI : |((phaseData x y ρ δ).2 / rootUpper δ : ℝ) - (targetPhase x y).im / root| ≤ (δ : ℝ) := by
    exact hquotI.trans (by linarith)
  have hInv := RationalFrameCoordinates.quotient_error 1 1 (rootUpper δ : ℝ) root hs.1 root_one_le (by norm_num)
  have hdiag : |7 / (rootUpper δ : ℝ) - 7 / root| ≤ (δ : ℝ) := by
    rw [show 7 / (rootUpper δ : ℝ) - 7 / root = 7 * (1 / (rootUpper δ : ℝ) - 1 / root) by ring, abs_mul]
    norm_num at hInv ⊢
    nlinarith
  have hneg (a b : ℝ) : |-a + b| = |a - b| := by rw [show -a + b = -(a - b) by ring, abs_neg]
  intro i j
  unfold schmidtGate frameFromSpinor schmidtSpinor
  rw [show Real.sqrt (50 : ℝ) = root from rfl]
  fin_cases i <;> fin_cases j
  · simpa [data] using And.intro hdiag hδR.le
  · simpa [data, hneg, neg_div] using And.intro hR hI
  · simpa [data] using And.intro hR hI
  · simpa [data] using And.intro hdiag hδR.le

theorem coordinatePrecision_le_one (ζ : ℚ) : RationalFrameCoordinates.coordinatePrecision ζ ≤ 1 := by
  have hq : (1 : ℚ) ≤ PellGateParameters.denominator (PellGateParameters.precisionIndex ζ) := by
    exact_mod_cast (PellGateParameters.positive_and_range (PellGateParameters.precisionIndex ζ)).1
  unfold RationalFrameCoordinates.coordinatePrecision
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 1000 *
    (PellGateParameters.denominator (PellGateParameters.precisionIndex ζ) : ℚ) ^ 2)).mpr
  nlinarith

def phase (ζ ρ : ℚ) (x y : Fin 3 → ℚ) : ℂ :=
  let k := PellGateParameters.precisionIndex ζ
  selectedPhase k (data x y ρ (RationalFrameCoordinates.coordinatePrecision ζ)) (PellGridTable.certifiedTable k)

/-- Actual Schmidt word from the two raw inputs. All target/grid coordinates
are generated; the gain condition is the one used by the retained-edge filter. -/
theorem compile_schmidt (x y : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y))) :
    ‖phase ζ ρ x y‖ = 1 ∧
      ‖LocalMacroCompiler.oneWordMatrix (codes ζ ρ x y) - phase ζ ρ x y • schmidtGate (targetPhase x y)‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x y).length : ℚ) < 288 / ζ := by
  have hA := data_accuracy x y ρ (RationalFrameCoordinates.coordinatePrecision ζ) hρ
    (RationalFrameCoordinates.coordinatePrecision_pos ζ) (coordinatePrecision_le_one ζ) hx hy hg
  rw [RationalFrameCoordinates.coordinatePrecision_cast] at hA
  exact PellGridTable.compile_precision ζ hζ hζ1 _ (schmidtGate_unitary _ (alignedPhase_norm _))
    (schmidtGate_det _ (alignedPhase_norm _)) (data x y ρ (RationalFrameCoordinates.coordinatePrecision ζ)) hA

theorem compile_wire_density {n : ℕ} (w : Fin n) (x y : Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (Run 1 (FixedGateExecution.fixedCircuit
      (LocalMacroCompiler.onWire w (codes ζ ρ x y))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w (schmidtGate (targetPhase x y))) ψ)).traceNorm <
        2 * (ζ : ℝ) := by
  have hA := data_accuracy x y ρ (RationalFrameCoordinates.coordinatePrecision ζ) hρ
    (RationalFrameCoordinates.coordinatePrecision_pos ζ) (coordinatePrecision_le_one ζ) hx hy hg
  rw [RationalFrameCoordinates.coordinatePrecision_cast] at hA
  exact PellGridTable.compile_wire_density w ζ hζ hζ1 _ (schmidtGate_unitary _ (alignedPhase_norm _))
    (schmidtGate_det _ (alignedPhase_norm _)) (data x y ρ (RationalFrameCoordinates.coordinatePrecision ζ)) hA ψ hψ

/-- Positivity is read from the actual natural-weight filter; no matching
optimality, coupling good event or desired phase-accuracy premise is needed. -/
theorem compile_selected_schmidt
    (T ρ ζ ω : ℚ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hω : 0 < ω)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin n) (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (hfallback : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat bits ρ = false)
    (upper : E → ℚ) (jSolver : GeneralGraphStateRounding.GraphMatchingIndex src dst)
    (hupper : ∀ e, blochInner (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (src e))
      (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (dst e)) ≤ (upper e : ℝ))
    (e : E) (he : e ∈ (ConservativeMatchingRounding.positiveIntegerMatching src dst upper ω jSolver).val) :
    let x := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits (src e)
    let y := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits (dst e)
    ‖phase ζ ρ x y‖ = 1 ∧
      ‖LocalMacroCompiler.oneWordMatrix (codes ζ ρ x y) - phase ζ ρ x y • schmidtGate
        (alignedPhase (spinorWedge
          (cartesianSpinor (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (src e)))
          (cartesianSpinor (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (dst e)))))‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x y).length : ℚ) < 288 / ζ := by
  intro x y
  have hnot := decide_eq_false_iff_not.mp hfallback
  have hx : ρ ^ 2 / 4 ≤ rationalNormSq x := le_of_not_gt (fun h => hnot ⟨src e, h⟩)
  have hy : ρ ^ 2 / 4 ≤ rationalNormSq y := le_of_not_gt (fun h => hnot ⟨dst e, h⟩)
  have hp : 0 < ConservativeMatchingRounding.conservativeGainWeight (upper e) ω := (Finset.mem_filter.mp he).2
  have hg := ConservativeMatchingRounding.conservativeGainWeight_pos_excess _ _ _ hω (hupper e) hp
  exact compile_schmidt x y ζ ρ hζ hζ1 hρ hx hy hg.le

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalSchmidtCoordinates
