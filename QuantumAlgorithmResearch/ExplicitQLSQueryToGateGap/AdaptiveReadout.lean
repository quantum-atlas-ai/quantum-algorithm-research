module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.GuardedRichardson
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.PhaseWindow
import Mathlib.Tactic.Linarith

/-!

Finite sequential readout with an outcome law evaluated at the current
history, allowing the input to a later multiplication to depend on earlier
measurements. Gates that abort are represented by a failed terminal outcome.
-/

@[expose] public section

open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.AdaptiveReadout

variable {H Ω : Type} [Fintype Ω]

/-- The mass of an output predicate under the actual sequence of conditional
outcome laws. The transition records whether the path stayed in its good window. -/
noncomputable def mass (law : ℕ → H → Ω → ℝ) (next : ℕ → H → Ω → H)
    (event : H → ℝ) : ℕ → ℕ → H → ℝ
  | 0, _, x => event x
  | n + 1, k, x => ∑ o, law k x o * mass law next event n (k + 1) (next k x o)

/-- The sublaw that keeps precisely the outcomes accepted by the proof event.
It can be used for a lower bound even when the device does not observe that event. -/
noncomputable def goodLaw (law : ℕ → H → Ω → ℝ) (good : ℕ → H → Ω → Bool) :
    ℕ → H → Ω → ℝ :=
  fun k x o => if good k x o then law k x o else 0


/-- The sequential execution has total mass one when each conditional law is normalized. -/
theorem mass_total (law : ℕ → H → Ω → ℝ) (next : ℕ → H → Ω → H)
    (hnorm : ∀ k x, ∑ o, law k x o = 1) (n k : ℕ) (x : H) :
    mass law next (fun _ => 1) n k x = 1 := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    simp only [mass, ih, mul_one]
    exact hnorm k x

/-- Restricting the transition law and terminal event can only decrease the
mass, so the good-window calculation bounds the actual success event. -/
theorem mass_mono (law law' : ℕ → H → Ω → ℝ) (next : ℕ → H → Ω → H)
    (event event' : H → ℝ) (h0 : ∀ k x o, 0 ≤ law k x o)
    (hlaw : ∀ k x o, law k x o ≤ law' k x o)
    (hev0 : ∀ x, 0 ≤ event' x) (hev : ∀ x, event x ≤ event' x)
    (n k : ℕ) (x : H) :
    mass law next event n k x ≤ mass law' next event' n k x := by
  have h' (n k : ℕ) (x : H) : 0 ≤ mass law' next event' n k x := by
    induction n generalizing k x with
    | zero => exact hev0 x
    | succ n ih =>
      exact Finset.sum_nonneg fun o _ => mul_nonneg ((h0 k x o).trans (hlaw k x o)) (ih _ _)
  induction n generalizing k x with
  | zero => exact hev x
  | succ n ih =>
    exact Finset.sum_le_sum fun o _ =>
      (mul_le_mul_of_nonneg_left (ih _ _) (h0 k x o)).trans
        (mul_le_mul_of_nonneg_right (hlaw k x o) (h' _ _ _))

/-- On histories that remain admissible, conditional good mass at least
(1-δ) at each call gives joint good mass at least ((1-δ)^n). The
transition can update the argument of the next multiplication. -/
theorem adaptive_good_mass (law : ℕ → H → Ω → ℝ) (next : ℕ → H → Ω → H)
    (good : ℕ → H → Ω → Bool) (admissible : ℕ → H → Prop)
    (event : H → ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    (h0 : ∀ k x o, 0 ≤ law k x o)
    (hgood : ∀ k x, admissible k x → 1 - δ ≤ ∑ o, goodLaw law good k x o)
    (hnext : ∀ k x o, admissible k x → good k x o = true → admissible (k + 1) (next k x o))
    (n k : ℕ) (x : H) (hx : admissible k x)
    (hev : ∀ y, admissible (k + n) y → 1 ≤ event y) :
    (1 - δ) ^ n ≤ mass (goodLaw law good) next event n k x := by
  induction n generalizing k x with
  | zero => simpa only [pow_zero, mass] using hev x (by simpa using hx)
  | succ n ih =>
    calc
      _ ≤ (∑ o, goodLaw law good k x o) * (1 - δ) ^ n := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right (hgood k x hx) (pow_nonneg (sub_nonneg.mpr hδ) _)
      _ = ∑ o, goodLaw law good k x o * (1 - δ) ^ n := Finset.sum_mul _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro o _
        by_cases ho : good k x o = true
        · simp only [goodLaw, ho, ite_true]
          apply mul_le_mul_of_nonneg_left (ih _ _ (hnext k x o hx ho) ?_) (h0 k x o)
          intro y hy
          apply hev y
          rwa [show k + (n + 1) = k + 1 + n by omega]
        · simp [goodLaw, ho]

/-- An actual terminal success event inherits the joint bound. Each conditional
law is evaluated at the state reached by the preceding measured outcomes. -/
theorem adaptive_success_mass (law : ℕ → H → Ω → ℝ) (next : ℕ → H → Ω → H)
    (good : ℕ → H → Ω → Bool) (admissible : ℕ → H → Prop) (succeeds : H → Bool)
    {δ : ℝ} (hδ1 : δ ≤ 1) (h0 : ∀ k x o, 0 ≤ law k x o)
    (hgood : ∀ k x, admissible k x → 1 - δ ≤ ∑ o, goodLaw law good k x o)
    (hnext : ∀ k x o, admissible k x → good k x o = true → admissible (k + 1) (next k x o))
    (n k : ℕ) (x : H) (hx : admissible k x)
    (hev : ∀ y, admissible (k + n) y → succeeds y = true) :
    1 - n * δ ≤ mass law next (fun h => if succeeds h then 1 else 0) n k x := by
  let event : H → ℝ := fun h => if succeeds h then 1 else 0
  have hgood0 (k : ℕ) (x : H) (o : Ω) : 0 ≤ goodLaw law good k x o := by
    unfold goodLaw
    split <;> simp [h0]
  have hdom (k : ℕ) (x : H) (o : Ω) : goodLaw law good k x o ≤ law k x o := by
    unfold goodLaw
    split <;> simp [h0]
  have hev0 (x : H) : 0 ≤ event x := by unfold event; split <;> norm_num
  have hevgood (y : H) (hy : admissible (k + n) y) : 1 ≤ event y := by
    simp [event, hev y hy]
  have hbern : 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
    clear hev hevgood
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hp := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ1)
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg δ)]
  exact hbern.trans ((adaptive_good_mass law next good admissible event hδ1 h0 hgood hnext
    n k x hx hevgood).trans (mass_mono _ _ _ _ _ hgood0 hdom hev0 (fun _ => le_rfl) n k x))


/-- The finite readout law obtained by marginalizing the actual QPE state
at the history that supplied its current input state and walk. -/
noncomputable def qpeLaw {I : Type} [Fintype I] [DecidableEq I] (M : ℕ)
    (U : ℕ → H → Matrix I I ℂ) (input : ℕ → H → QState I) (k : ℕ) (x : H) (z : Fin M) : ℝ :=
  MarginalProbLeft (qpeOutput M (U k x) (input k x)) {z}

/-- The probability that every conditional QPE invocation hits its folded
window. The history transition can change the walk and the preparation. -/
theorem qpe_joint_windows {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : ℕ) (hM : 2 ≤ M) (U : ℕ → H → Matrix I I ℂ)
    (v : ℕ → H → J → QState I) (c : ℕ → H → J → ℂ) (φ : ℕ → H → J → ℝ) (θ : ℕ → H → ℝ)
    (next : ℕ → H → Fin M → H) (ok : ℕ → H → Prop)
    (hθ0 : ∀ k x, ok k x → 0 ≤ θ k x) (hθπ : ∀ k x, ok k x → θ k x ≤ Real.pi / 2)
    (hφ : ∀ k x, ok k x → ∀ j, φ k x j = θ k x / Real.pi ∨ φ k x j = -(θ k x / Real.pi))
    (hc : ∀ k x, ok k x → ∑ j, ‖c k x j‖ ^ 2 = 1)
    (hv : ∀ k x, ok k x → ∀ j l, Inner (v k x j) (v k x l) = if j = l then 1 else 0)
    (heig : ∀ k x, ok k x → ∀ j,
      ApplyGate (U k x) (v k x j) = Complex.exp (2 * Real.pi * Complex.I * φ k x j) • v k x j)
    (hnext : ∀ k x z, ok k x → PhaseWindow.good (θ k x) z → ok (k + 1) (next k x z))
    (n k : ℕ) (x : H) (hx : ok k x) :
    let law := qpeLaw M U (fun k x => ∑ j, c k x j • v k x j)
    let windows := fun k x z => decide (PhaseWindow.good (θ k x) z)
    (8 / Real.pi ^ 2) ^ n ≤ mass (goodLaw law windows) next (fun _ => 1) n k x := by
  let p : ℝ := 8 / Real.pi ^ 2
  dsimp only
  have hp : 0 ≤ p := by positivity
  have he : 1 - (1 - p) = p := by ring
  change p ^ n ≤ _
  rw [← he]
  apply adaptive_good_mass _ _ _ ok _ (by linarith) _ _ _ _ _ _ hx (fun _ _ => le_rfl)
  · intro t y z
    exact measureProb_nonneg _ _
  · intro t y hy
    rw [he]
    simp only [goodLaw, decide_eq_true_eq, ← Finset.sum_filter]
    exact PhaseWindow.decoder_actual_mass M hM (U t y) (v t y) (c t y) (φ t y) (θ t y)
      (hθ0 t y hy) (hθπ t y hy) (hφ t y hy) (hc t y hy) (hv t y hy) (heig t y hy)
  · intro t y z hy hz
    exact hnext t y z hy (of_decide_eq_true hz)

end ExplicitQLS.AdaptiveReadout
