import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoverage
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Finite rational selection of an actual Pell opcode word

The scan and squared-distance scores use rational arithmetic only. Numerical
target and grid enclosures are inputs to this stage; evaluating those enclosures
and charging their bit costs remain separate obligations.
-/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRationalSelection
open FixedGateExecution LocalMacroCompiler PellGateParameters PellAxisApproximation PellMeshCoverage

abbrev Triple (k : ℕ) := Fin (denominator k) × Fin (denominator k) × Fin (denominator k)
abbrev Index (k : ℕ) := Triple k × Bool
abbrev RationalQubit := Matrix (Fin 2) (Fin 2) (ℚ × ℚ)

def indices (k : ℕ) : List (Index k) :=
  (List.finRange (denominator k)).flatMap fun r =>
    (List.finRange (denominator k)).flatMap fun s =>
      (List.finRange (denominator k)).flatMap fun t => [((r, s, t), false), ((r, s, t), true)]

def initial (k : ℕ) : Index k :=
  ((⟨0, (positive_and_range k).1⟩, ⟨0, (positive_and_range k).1⟩,
    ⟨0, (positive_and_range k).1⟩), false)

/-- Strict comparison keeps the earlier index when rational scores tie. -/
def scan {α : Type} (score : α → ℚ) (a : α) : List α → α
  | [] => a
  | b :: bs => scan score (if score b < score a then b else a) bs

def rationalSquared (A B : RationalQubit) : ℚ :=
  ∑ i, ∑ j, (((A i j).1 - (B i j).1) ^ 2 + ((A i j).2 - (B i j).2) ^ 2)

def signedRational (b : Bool) (A : RationalQubit) : RationalQubit := if b then -A else A

def scores (k : ℕ) (A : RationalQubit) (G : Triple k → RationalQubit) (i : Index k) : ℚ :=
  rationalSquared A (signedRational i.2 (G i.1))

def selected (k : ℕ) (A : RationalQubit) (G : Triple k → RationalQubit) : Index k :=
  scan (scores k A G) (initial k) (indices k)

def selectedCodes (k : ℕ) (A : RationalQubit) (G : Triple k → RationalQubit) : List OneQubitOpcode :=
  let i := (selected k A G).1
  meshCodes k i.1 i.2.1 i.2.2

theorem mem_indices (k : ℕ) (i : Index k) : i ∈ indices k := by
  rcases i with ⟨⟨r, s, t⟩, b⟩
  cases b <;> simp [indices]

theorem indices_length (k : ℕ) : (indices k).length = 2 * denominator k ^ 3 := by
  simp [indices, List.length_flatMap, List.sum_replicate, Nat.pow_succ]
  ring

theorem scan_le_initial {α : Type} (score : α → ℚ) (xs : List α) (a : α) :
    score (scan score a xs) ≤ score a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [scan]
    split_ifs with h
    · exact (ih b).trans h.le
    · exact ih a

theorem scan_le_member {α : Type} (score : α → ℚ) (xs : List α) (a b : α) (hb : b ∈ xs) :
    score (scan score a xs) ≤ score b := by
  induction xs generalizing a with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · simp only [scan]
      split_ifs with h
      · exact scan_le_initial score cs b
      · exact (scan_le_initial score cs a).trans (le_of_not_gt h)
    · exact ih (if score c < score a then c else a) hb

theorem selected_min (k : ℕ) (A : RationalQubit) (G : Triple k → RationalQubit) (i : Index k) :
    scores k A G (selected k A G) ≤ scores k A G i :=
  scan_le_member _ _ _ _ (mem_indices k i)

noncomputable section

def sign (b : Bool) : ℂ := if b then -1 else 1
def grid (k : ℕ) (i : Triple k) : Matrix (Fin 2) (Fin 2) ℂ := gridMesh k i.1 i.2.1 i.2.2
def squared (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)
def trueScore (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (i : Index k) : ℝ :=
  squared (U - sign i.2 • grid k i.1)

theorem sign_norm (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]
theorem sign_square (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

def Approximates (A : RationalQubit) (U : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) : Prop :=
  ∀ i j, |((A i j).1 : ℝ) - (U i j).re| ≤ δ ∧ |((A i j).2 : ℝ) - (U i j).im| ≤ δ

theorem approximates_sign (A : RationalQubit) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (δ : ℝ) (h : Approximates A U δ) (b : Bool) :
    Approximates (signedRational b A) (sign b • U) δ := by
  intro i j
  have hn (x y : ℝ) : |-x + y| = |x - y| := by
    rw [show -x + y = -(x - y) by ring, abs_neg]
  cases b
  · simpa [signedRational, sign] using h i j
  · simpa [signedRational, sign, hn] using h i j

theorem real_square_error (x y a b δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ha : |a - x| ≤ δ) (hb : |b - y| ≤ δ) :
    |(a - b) ^ 2 - (x - y) ^ 2| ≤ 12 * δ := by
  have he : |a - b - (x - y)| ≤ 2 * δ := by
    calc
      |a - b - (x - y)| = |(a - x) - (b - y)| := by congr 1; ring
      _ ≤ |a - x| + |b - y| := abs_sub _ _
      _ ≤ 2 * δ := by linarith
  have hxy : |x - y| ≤ 2 := (abs_sub x y).trans (by linarith)
  have hab : |a - b| ≤ 2 + 2 * δ := by
    have h := abs_add_le (a - b - (x - y)) (x - y)
    rw [sub_add_cancel] at h
    linarith
  have hsum : |a - b + (x - y)| ≤ 4 + 2 * δ := (abs_add_le _ _).trans (by linarith)
  rw [show (a - b) ^ 2 - (x - y) ^ 2 = (a - b - (x - y)) * (a - b + (x - y)) by ring, abs_mul]
  calc
    |a - b - (x - y)| * |a - b + (x - y)| ≤ (2 * δ) * (4 + 2 * δ) :=
      mul_le_mul he hsum (abs_nonneg _) (by positivity)
    _ ≤ 12 * δ := by nlinarith

/-- Eight real coordinates, each with a certified rational enclosure error.
The bound includes the error from approximating both target and grid matrices. -/
theorem rationalSquared_error (A B : RationalQubit) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : Approximates A U δ) (hB : Approximates B V δ) :
    |(rationalSquared A B : ℝ) - squared (U - V)| ≤ 96 * δ := by
  have hentry (i j : Fin 2) :
      |(((A i j).1 : ℝ) - (B i j).1) ^ 2 + (((A i j).2 : ℝ) - (B i j).2) ^ 2 -
        ((U i j).re - (V i j).re) ^ 2 - ((U i j).im - (V i j).im) ^ 2| ≤ 24 * δ := by
    have hu := entry_norm_bound_of_unitary hU i j
    have hv := entry_norm_bound_of_unitary hV i j
    have hr := real_square_error (U i j).re (V i j).re (A i j).1 (B i j).1 δ hδ hδ1
      ((Complex.abs_re_le_norm _).trans hu) ((Complex.abs_re_le_norm _).trans hv) (hA i j).1 (hB i j).1
    have hi := real_square_error (U i j).im (V i j).im (A i j).2 (B i j).2 δ hδ hδ1
      ((Complex.abs_im_le_norm _).trans hu) ((Complex.abs_im_le_norm _).trans hv) (hA i j).2 (hB i j).2
    calc
      _ = |((((A i j).1 : ℝ) - (B i j).1) ^ 2 - ((U i j).re - (V i j).re) ^ 2) +
          ((((A i j).2 : ℝ) - (B i j).2) ^ 2 - ((U i j).im - (V i j).im) ^ 2)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 12 * δ + 12 * δ := add_le_add hr hi
      _ = 24 * δ := by ring
  have he : (rationalSquared A B : ℝ) - squared (U - V) = ∑ i, ∑ j,
      ((((A i j).1 : ℝ) - (B i j).1) ^ 2 + (((A i j).2 : ℝ) - (B i j).2) ^ 2 -
        ((U i j).re - (V i j).re) ^ 2 - ((U i j).im - (V i j).im) ^ 2) := by
    simp only [rationalSquared, squared, Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re,
      Complex.sub_im, Rat.cast_sum, Rat.cast_add, Rat.cast_pow, Rat.cast_sub]
    simp only [Fin.sum_univ_two]
    ring
  rw [he]
  calc
    |∑ i, ∑ j, _| ≤ ∑ i, ∑ j, |(((A i j).1 : ℝ) - (B i j).1) ^ 2 +
        (((A i j).2 : ℝ) - (B i j).2) ^ 2 - ((U i j).re - (V i j).re) ^ 2 -
        ((U i j).im - (V i j).im) ^ 2| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, 24 * δ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = 96 * δ := by simp; ring

/-- Squared Frobenius scoring and spectral error are explicitly distinguished. -/
theorem squared_norm_bounds (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ^ 2 ≤ squared A ∧ squared A ≤ 2 * ‖A‖ ^ 2 := by
  constructor
  · have h := (sq_le_sq₀ (norm_nonneg A) (spectralFrobenius_nonneg A)).mpr
      (spectral_operator_norm_le_frobenius A)
    simpa only [spectralFrobenius_sq, squared] using h
  · have hc (j : Fin 2) : (∑ i, Complex.normSq (A i j)) ≤ ‖A‖ ^ 2 := by
      have h := l2_norm_mulVec_fromVec_le A (Qatlib.Foundations.PureStateMath.Ket j)
      rw [(normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket j), mul_one] at h
      have he : A *ᵥ Qatlib.Foundations.PureStateMath.Ket j = fun i => A i j := by
        ext i
        simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
      rw [he] at h
      have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg A)).mpr h
      simpa only [norm_toEuclidean_fromVec_sq, Complex.sq_norm] using hs
    have h := add_le_add (hc 0) (hc 1)
    simpa [squared, Fin.sum_univ_two, add_assoc, add_left_comm, add_comm, two_mul] using h

theorem covering_score (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    ∃ i : Index k, trueScore k U i ≤ 8 * Real.pi ^ 2 / (denominator k : ℝ) ^ 2 := by
  obtain ⟨r, s, t, c, hc, he⟩ := grid_covers_su2 k U hU hdet
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * Real.pi / denominator k)).mpr he
  have hf := (squared_norm_bounds (U - c • gridMesh k r s t)).2
  have hb : squared (U - c • gridMesh k r s t) ≤ 8 * Real.pi ^ 2 / (denominator k : ℝ) ^ 2 := by
    convert hf.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) using 1
    ring
  rcases hc with rfl | rfl
  · exact ⟨((r, s, t), false), by simpa [trueScore, sign, grid] using hb⟩
  · exact ⟨((r, s, t), true), by simpa [trueScore, sign, grid] using hb⟩

def scoreTolerance (k : ℕ) : ℝ := 1 / (1000 * (denominator k : ℝ) ^ 2)

/-- Coordinate enclosures produce the score accuracy consumed by the scan;
there is no external argmin or operator-error certificate. -/
theorem scores_accuracy (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A : RationalQubit) (G : Triple k → RationalQubit)
    (hA : Approximates A U (scoreTolerance k))
    (hG : ∀ i, Approximates (G i) (grid k i) (scoreTolerance k)) (i : Index k) :
    |(scores k A G i : ℝ) - trueScore k U i| ≤ 1 / (denominator k : ℝ) ^ 2 := by
  have hq : (1 : ℝ) ≤ denominator k := by exact_mod_cast (positive_and_range k).1
  have hδ : 0 ≤ scoreTolerance k := by unfold scoreTolerance; positivity
  have hδ1 : scoreTolerance k ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1000 * (denominator k : ℝ) ^ 2)).mpr
    nlinarith
  have h := rationalSquared_error A (signedRational i.2 (G i.1)) U
    (sign i.2 • grid k i.1) (scoreTolerance k) hδ hδ1 hU
    (smul_mem_unitaryGroup (sign_norm _) (gridMesh_unitary k _ _ _)) hA
    (approximates_sign _ _ _ (hG i.1) i.2)
  change |(scores k A G i : ℝ) - trueScore k U i| ≤ _ at h
  refine h.trans ?_
  unfold scoreTolerance
  have hp : 0 < (denominator k : ℝ) ^ 2 := by positivity
  apply (le_div_iff₀ hp).mpr
  field_simp
  norm_num

theorem selected_grid_error (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (G : Triple k → RationalQubit)
    (hscore : ∀ i, |(scores k A G i : ℝ) - trueScore k U i| ≤ 1 / (denominator k : ℝ) ^ 2) :
    let i := selected k A G
    ‖U - sign i.2 • grid k i.1‖ < 12 / (denominator k : ℝ) := by
  intro i
  obtain ⟨w, hw⟩ := covering_score k U hU hdet
  have hmin : (scores k A G i : ℝ) ≤ (scores k A G w : ℝ) := by
    exact_mod_cast selected_min k A G w
  have hs := (abs_le.mp (hscore i)).1
  have ht := (abs_le.mp (hscore w)).2
  have hb : trueScore k U i ≤ (8 * Real.pi ^ 2 + 2) / (denominator k : ℝ) ^ 2 := by
    have h : trueScore k U i ≤ 8 * Real.pi ^ 2 / (denominator k : ℝ) ^ 2 +
        (1 / (denominator k : ℝ) ^ 2 + 1 / (denominator k : ℝ) ^ 2) := by linarith
    convert h using 1
    ring
  have hq : (0 : ℝ) < denominator k := by exact_mod_cast (positive_and_range k).1
  have hp : 8 * Real.pi ^ 2 + 2 < (144 : ℝ) := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hb' : trueScore k U i < (12 / (denominator k : ℝ)) ^ 2 := by
    have h := hb.trans_lt (div_lt_div_of_pos_right hp (by positivity : 0 < (denominator k : ℝ) ^ 2))
    convert h using 1
    ring
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 12 / (denominator k : ℝ))).mp
  exact (squared_norm_bounds _).1.trans_lt hb'

def selectedPhase (k : ℕ) (A : RationalQubit) (G : Triple k → RationalQubit) : ℂ :=
  let i := selected k A G
  meshPhase k i.1.1 i.1.2.1 i.1.2.2 * sign i.2

theorem selectedPhase_norm (k : ℕ) (A : RationalQubit) (G : Triple k → RationalQubit) :
    ‖selectedPhase k A G‖ = 1 := by simp [selectedPhase, meshPhase_norm, sign_norm]

/-- The output of the actual rational scan, rather than an existential choice,
has a certified local word error. -/
theorem selected_word_error (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (G : Triple k → RationalQubit)
    (hA : Approximates A U (scoreTolerance k))
    (hG : ∀ i, Approximates (G i) (grid k i) (scoreTolerance k)) :
    ‖oneWordMatrix (selectedCodes k A G) - selectedPhase k A G • U‖ <
      (12 + 4 * Real.pi) / (denominator k : ℝ) := by
  let i := selected k A G
  let m := meshPhase k i.1.1 i.1.2.1 i.1.2.2
  have he := selected_grid_error k U hU hdet A G (scores_accuracy k U hU A G hA hG)
  have hmc : ‖m * sign i.2‖ = 1 := by simp [m, meshPhase_norm, sign_norm]
  have hscale : (m * sign i.2) • (sign i.2 • grid k i.1) = m • grid k i.1 := by
    rw [smul_smul, mul_assoc, sign_square, mul_one]
  have ht : ‖m • grid k i.1 - (m * sign i.2) • U‖ < 12 / (denominator k : ℝ) := by
    rw [← hscale, ← smul_sub, norm_smul, hmc, one_mul, norm_sub_rev]
    exact he
  have h := norm_sub_le_norm_sub_add_norm_sub (oneWordMatrix (selectedCodes k A G))
    (m • grid k i.1) ((m * sign i.2) • U)
  have ha := (meshCodes_projective k i.1.1 i.1.2.1 i.1.2.2).2
  change ‖oneWordMatrix (selectedCodes k A G) - m • grid k i.1‖ < _ at ha
  change ‖oneWordMatrix (selectedCodes k A G) - (m * sign i.2) • U‖ <
    (12 + 4 * Real.pi) / (denominator k : ℝ)
  exact (h.trans_lt (add_lt_add ha ht)).trans_eq (by ring)

theorem selected_precision (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (G : Triple (precisionIndex ζ) → RationalQubit)
    (hA : Approximates A U (scoreTolerance (precisionIndex ζ)))
    (hG : ∀ i, Approximates (G i) (grid (precisionIndex ζ) i) (scoreTolerance (precisionIndex ζ))) :
    let k := precisionIndex ζ
    ‖selectedPhase k A G‖ = 1 ∧
      ‖oneWordMatrix (selectedCodes k A G) - selectedPhase k A G • U‖ < (ζ : ℝ) ∧
      ((selectedCodes k A G).length : ℚ) < 288 / ζ := by
  intro k
  refine ⟨selectedPhase_norm k A G, (selected_word_error k U hU hdet A G hA hG).trans ?_, ?_⟩
  · have hq : (0 : ℝ) < denominator k := by exact_mod_cast (positive_and_range k).1
    have hs : (32 : ℝ) ≤ (denominator k : ℝ) * (ζ : ℝ) := by
      exact_mod_cast (precision_scale ζ hζ hζ1).1
    apply (div_lt_iff₀ hq).mpr
    linarith [Real.pi_lt_four]
  · exact meshCodes_precision_length ζ hζ hζ1 _ _ _

theorem selected_wire_density {n : ℕ} (w : Fin n) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (G : Triple (precisionIndex ζ) → RationalQubit)
    (hA : Approximates A U (scoreTolerance (precisionIndex ζ)))
    (hG : ∀ i, Approximates (G i) (grid (precisionIndex ζ) i) (scoreTolerance (precisionIndex ζ)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    let k := precisionIndex ζ
    (outerProduct (Run 1 (fixedCircuit (onWire w (selectedCodes k A G))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm < 2 * (ζ : ℝ) := by
  intro k
  have hc := selected_precision ζ hζ hζ1 U hU hdet A G hA hG
  rw [run_onWire]
  have h := UPMDensityError.projective_output_traceNorm
    (MatchingAugmentedSDP.embedOneQubit w (oneWordMatrix (selectedCodes k A G)))
    (MatchingAugmentedSDP.embedOneQubit w U)
    (embedOneQubit_unitary _ _ (oneWordMatrix_unitary _)) (embedOneQubit_unitary _ _ hU)
    (selectedPhase k A G) hc.1 ψ hψ
  rw [← embedOneQubit_smul, embedOneQubit_norm_error] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left hc.2.1 (by norm_num))

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRationalSelection
