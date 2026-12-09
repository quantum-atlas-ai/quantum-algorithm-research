import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExp
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLoopLifetimeBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSquareLoopLifetimeBounds
set_option backward.isDefEq.respectTransparency false
/-! Exact whole-record identity and input/output coverage for the one live exp. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem sequence_last_covered (xs : List (ℕ × ℕ)) (out : ℕ) :
    out ≤ gaussianNumericSequencePeak (xs ++ [(out, out)]) := by
  induction xs with
  | nil => simp [gaussianNumericSequencePeak]
  | cons x xs ih => exact (ih.trans (Nat.le_add_left _ _)).trans (le_max_right _ _)

theorem gaussian_exp_setup_live_previous (a B b : ℕ) :
    (gaussianExpSetupLive a B b).previous = gaussianScanExpSetup a B b := rfl

theorem gaussian_exp_finish_live_previous (b n h : ℕ) (r : GaussianExpIntegerState) (q : GaussianIntegerSquareResult) :
    (gaussianExpFinishLive b n h r q).previous = gaussianScanExpFinish b n h r q := by
  simp only [gaussianExpFinishLive, gaussianScanExpFinish,
    gaussian_scan_int_mul_live_previous, gaussian_scan_int_div_live_previous]

theorem gaussian_exp_setup_live_certificate : ∀ (a B b : ℕ),
  let r := gaussianExpSetupLive a B b
  r.previous = gaussianScanExpSetup a B b ∧
  a.size + B.size + b.size + 8 ≤ r.peak ∧ gaussianExpSetupWords r.previous.value ≤ r.peak := by
  intro a B b
  refine ⟨gaussian_exp_setup_live_previous a B b, ?_, ?_⟩
  · exact Nat.le_add_right _ _
  · dsimp only [gaussianExpSetupLive]
    exact (sequence_last_covered _ _).trans (Nat.le_add_left _ _)

theorem gaussian_exp_finish_live_certificate : ∀ (b n h : ℕ) (r : GaussianExpIntegerState) (q : GaussianIntegerSquareResult),
  let f := gaussianExpFinishLive b n h r q
  f.previous = gaussianScanExpFinish b n h r q ∧
  b.size + n.size + h.size + gaussianExpStateWords r + gaussianSquareStateWords q + 8 ≤ f.peak ∧
  gaussianExpResultWords f.previous.value ≤ f.peak := by
  intro b n h r q
  refine ⟨gaussian_exp_finish_live_previous b n h r q, ?_, ?_⟩
  · exact Nat.le_add_right _ _
  · dsimp only [gaussianExpFinishLive]
    exact (sequence_last_covered _ _).trans (Nat.le_add_left _ _)

theorem gaussian_exp_lifetime_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianIntegerExpLive a x B b).previous = gaussianExtendedIntegerExp a x B b := by
  simp only [gaussianIntegerExpLive, gaussianExtendedIntegerExp, gaussian_exp_setup_live_previous,
    gaussian_exp_loop_live_previous, gaussian_square_loop_live_previous, gaussian_exp_finish_live_previous]

theorem gaussian_exp_lifetime_records : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianIntegerExpLive a x B b
  r.previous = gaussianExtendedIntegerExp a x B b ∧
  (⟨r.previous.previous.value, r.previous.previous.charge + r.previous.extraCharge⟩ :
    GaussianScanResult GaussianCountedExpResult) = gaussianScanIntegerExp a x B b := by
  intro a B b x
  refine ⟨gaussian_exp_lifetime_previous a B b x, ?_⟩
  rw [gaussian_exp_lifetime_previous, gaussian_extended_integer_exp_total]
  rfl

private theorem exp_sequence_output_le (base a ap b bp c cp d dp out : ℕ) :
    out ≤ base + gaussianNumericSequencePeak [(a, ap), (b, bp), (c, cp), (d, dp), (out, out)] := by
  dsimp only [gaussianNumericSequencePeak]
  omega

theorem gaussian_exp_lifetime_resident : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianIntegerExpLive a x B b
  a.size + x.1.natAbs.size + x.2.natAbs.size + B.size + b.size + 8 ≤ r.peak ∧
  gaussianExpResultWords r.previous.previous.value ≤ r.peak := by
  intro a B b x
  constructor
  · exact Nat.le_add_right _ _
  · dsimp only [gaussianIntegerExpLive]
    exact exp_sequence_output_le _ _ _ _ _ _ _ _ _ _

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
