module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.InverseFourier
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Synthesis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The measured event discards the singular direction and the phase sign.
The two signs are exactly equivalent after the device's folded readout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.FourierOutcome

open scoped BigOperators
open Real PhaseEstimation InverseFourier

noncomputable section


/-- Public Hadamards on the initialized zero row of the phase register. -/
def preparation : ℕ → List InverseFourier.Gate
  | 0 => []
  | k+1 => (preparation k).map InverseFourier.Gate.shift ++ [.hadamard 0]

def zeroAmplitude : (k : ℕ) → Bits k → ℂ
  | 0, _ => 1
  | k+1, (b,r) => if b then 0 else zeroAmplitude k r

theorem zero_execution (k : ℕ) (r : Bits k) :
    execute (preparation k) (zeroAmplitude k) r = (↑((1 : ℝ)/√2) : ℂ)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    rw [preparation, execute_append]
    change (execute ((preparation k).map Gate.shift) (zeroAmplitude (k+1)) (false,r) +
      sign b * execute ((preparation k).map Gate.shift) (zeroAmplitude (k+1)) (true,r)) *
      (↑((1 : ℝ)/√2) : ℂ) = _
    rw [execute_shift, execute_shift]
    have h₀ : (fun a => zeroAmplitude (k+1) (false,a)) = zeroAmplitude k := rfl
    have h₁ : (fun a => zeroAmplitude (k+1) (true,a)) = (fun _ : Bits k => 0) := rfl
    have he (p : List Gate) : execute p (fun _ : Bits k => 0) = (fun _ => 0) := by
      induction p with
      | nil => rfl
      | cons g gs ih =>
        have hg : g.apply (fun _ : Bits k => 0) = (fun _ => 0) := by
          funext r
          cases g <;> simp [Gate.apply]
        change execute gs (g.apply (fun _ : Bits k => 0)) = _
        rw [hg, ih]
    rw [h₀, h₁, he, ih, mul_zero, add_zero, pow_succ]

/-- List the controlling phase wire of every paid double reflection. -/
def controls : ℕ → List ℕ
  | 0 => []
  | k+1 => 0 :: (controls k).flatMap (fun i => [i+1,i+1])

theorem controls_length (k : ℕ) : (controls k).length+1 = 2^k := by
  have hd (l : List ℕ) : (l.flatMap fun i => [i+1,i+1]).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons i rest ih => simp [ih]; omega
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [controls, List.length_cons, hd, pow_succ]
    omega

/-- On a single eigenphase, each controlled reflection applies its phase
    exactly when the declared control wire is set. -/
def controlledGain {k : ℕ} (θ : ℝ) (r : Bits k) (wire : ℕ) : ℂ :=
  phasor ((bit (readBit k r wire) : ℝ)*θ)

theorem controls_powers (k : ℕ) (θ : ℝ) (r : Bits k) :
    ((controls k).map (controlledGain θ r)).prod =
      phasor ((inputIndex k r).val*θ) := by
  have hd {m : ℕ} (b : Bool) (a : Bits m) (wires : List ℕ) :
      (((wires.flatMap fun i => [i+1,i+1]).map (controlledGain (k := m+1) θ (b,a))).prod) =
        ((wires.map (controlledGain θ a)).prod)^2 := by
    induction wires with
    | nil => simp
    | cons i rest ih =>
      change controlledGain (k := m+1) θ (b,a) (i+1) * (controlledGain (k := m+1) θ (b,a) (i+1) *
        ((rest.flatMap fun j => [j+1,j+1]).map (controlledGain (k := m+1) θ (b,a))).prod) =
        (controlledGain θ a i * (rest.map (controlledGain θ a)).prod)^2
      rw [ih]
      change controlledGain θ a i * (controlledGain θ a i *
        ((rest.map (controlledGain θ a)).prod)^2) = _
      ring
  induction k with
  | zero => cases r; simp [controls, inputIndex, finOneEquiv, phasor_zero]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    rw [controls, List.map_cons, List.prod_cons, hd, ih, inputIndex_succ]
    change phasor ((bit b : ℝ)*θ) * phasor ((inputIndex k r).val*θ)^2 = _
    rw [pow_two, ← phasor_add, ← phasor_add]
    push_cast
    congr 1
    ring

/-- The finite phase clock executes preparation and repeated controlled
    operations before the inverse Fourier tape. -/
def clockState (k : ℕ) (θ : ℝ) (r : Bits k) : ℂ :=
  execute (preparation k) (zeroAmplitude k) r * ((controls k).map (controlledGain θ r)).prod

theorem clockState_eq (k : ℕ) (θ : ℝ) : clockState k θ = phaseInput k θ := by
  funext r
  rw [clockState, zero_execution, controls_powers]
  rfl

/-- Sign reversal of a measured phase in the original finite register. -/
def reflectBin {M : ℕ} (r : Fin M) : Fin M :=
  if h : r.val = 0 then r else ⟨M-r.val, by omega⟩

theorem reflectBin_val {M : ℕ} (r : Fin M) (h : r.val ≠ 0) :
    (reflectBin r).val = M-r.val := by simp [reflectBin, h]

theorem reflectBin_involutive {M : ℕ} : Function.Involutive (@reflectBin M) := by
  intro r
  by_cases h : r.val = 0
  · simp [reflectBin,h]
  · have hv := reflectBin_val r h
    have hn : (reflectBin r).val ≠ 0 := by omega
    apply Fin.ext
    rw [reflectBin_val _ hn, hv]
    omega

theorem wrap_reflect {t : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    |wrap (1-t)| = |wrap t| := by
  have hA : ¬ t < -(1/2 : ℝ) := by linarith
  have hB : ¬ 1-t < -(1/2 : ℝ) := by linarith
  simp only [wrap, ite_eq_right hA, ite_eq_right hB]
  rcases lt_trichotomy t (1/2 : ℝ) with h | h | h
  · rw [ite_eq_left (by linarith : 1/2 < 1-t), ite_eq_right (by linarith : ¬ 1/2 < t),
      show 1-t-1 = -t by ring, abs_neg]
  · rw [h, show (1 : ℝ)-1/2 = 1/2 by ring]
  · rw [ite_eq_right (by linarith : ¬ 1/2 < 1-t), ite_eq_left h,
      show 1-t = -(t-1) by ring, abs_neg]

theorem reflectBin_report {M : ℕ} (r : Fin M) :
    publicEstimate M (reflectBin r) = publicEstimate M r := by
  by_cases h : r.val = 0
  · simp [reflectBin,h]
  · unfold publicEstimate
    rw [reflectBin_val _ h, Nat.cast_sub r.isLt.le]
    have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt r.isLt
    rw [sub_div, div_self hM.ne', wrap_reflect]
    · positivity
    · apply (div_le_iff₀ hM).2
      rw [one_mul]
      exact_mod_cast r.isLt.le

theorem reflectBin_probability {M : ℕ} (θ : ℝ) (r : Fin M) :
    probability M (-θ-((reflectBin r).val : ℝ)/M) = probability M (θ-(r.val : ℝ)/M) := by
  by_cases h : r.val = 0
  · simpa [reflectBin, h] using probability_neg M θ
  · rw [reflectBin_val _ h]
    exact mirrored_bin (Nat.zero_lt_of_lt r.isLt) r.isLt.le θ

/-- The event used on the physical measured bits. -/
def accepts {I : Type*} (k : ℕ) (τ : ℝ) (label : I × (Bool × Bits k)) : Bool :=
  decide (publicEstimate (2^k) (outputIndex k label.2.2) < 3*τ/4)

/-- A rotated singular plane contributes its two conjugate phase modes.
    The encoded right direction uses the actual prepared uniform amplitude. -/
def modeOutput {V I : Type*} [Fintype V]
    (k : ℕ) (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ)
    (label : I × (Bool × Bits k)) : ℂ :=
  let θ := if label.2.1 then -singularTurn (σ label.1) else singularTurn (σ label.1)
  basis uniform label.1 * (↑((1 : ℝ)/√2) : ℂ) *
    execute (tape k) (clockState k θ) label.2.2

theorem modeOutput_weight {V I : Type*} [Fintype V]
    (k : ℕ) (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ) (i : I) (b : Bool)
    (r : Bits k) :
    Complex.normSq (modeOutput k basis σ (i,b,r)) =
      singularMass basis i/2 *
        probability (2^k) ((if b then -singularTurn (σ i) else singularTurn (σ i))-
          ((outputIndex k r).val : ℝ)/(2 : ℝ)^k) := by
  rw [modeOutput, clockState_eq, execute_tape, inverse_phaseInput, map_mul, map_mul, Complex.normSq_ofReal]
  rw [← pow_two, div_pow, one_pow, sq_sqrt (by norm_num)]
  simp only [probability, Complex.normSq_eq_norm_sq, singularMass]
  ring

/-- The acceptance probability of the actual inverse Fourier gates on
    conjugate eigenphases equals the population-weighted folded report. -/
theorem modeOutput_chance {V I : Type*} [Fintype V] [Fintype I]
    (k : ℕ) (τ : ℝ) (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ) :
    Synthesis.chance (accepts k τ) (WithLp.toLp 2 (modeOutput k basis σ)) =
      lowProbability (singularMass basis) (fun i =>
        acceptance τ (publicEstimate (2^k))
          (fun r => probability (2^k) (singularTurn (σ i)-(r.val : ℝ)/((2^k : ℕ) : ℝ)))) := by
  rw [Synthesis.chance_eq_sum, Fintype.sum_prod_type, lowProbability]
  refine Finset.sum_congr rfl fun i _ => ?_
  let M := 2^k
  let θ := singularTurn (σ i)
  let weight := singularMass basis i
  let p (a : ℝ) (r : Fin M) := if publicEstimate M r < 3*τ/4 then
    probability M (a-(r.val : ℝ)/(M : ℝ)) else 0
  let R : Equiv.Perm (Fin M) := ⟨reflectBin, reflectBin, reflectBin_involutive, reflectBin_involutive⟩
  have hR (r : Fin M) : p (-θ) (R r) = p θ r := by
    change p (-θ) (reflectBin r) = _
    simp only [p, reflectBin_report, reflectBin_probability]
  have hp : (∑ r, p (-θ) r) = ∑ r, p θ r := by
    simpa only [hR] using (Equiv.sum_comp R (p (-θ))).symm
  have branch (b : Bool) :
      (∑ r : Bits k, if accepts k τ (i,b,r) then
        Complex.normSq (modeOutput k basis σ (i,b,r)) else 0) =
        weight/2 * ∑ r : Fin M, p (if b then -θ else θ) r := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (outputIndex k)
      (fun r : Fin M => weight/2 * p (if b then -θ else θ) r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [modeOutput_weight]
    simp only [accepts, decide_eq_true_eq, p, weight, θ, M, Nat.cast_pow, Nat.cast_ofNat]
    split <;> simp
  change (∑ rb : Bool × Bits k, if accepts k τ (i,rb) then
    Complex.normSq (modeOutput k basis σ (i,rb)) else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, branch, branch]
  simp only [Bool.false_eq_true, ite_false, ite_true, hp]
  have he : acceptance τ (publicEstimate M) (fun r =>
      probability M (θ-(r.val : ℝ)/(M : ℝ))) = ∑ r, p θ r := by
    simp only [acceptance, Finset.sum_filter, p]
  change _ = weight * acceptance τ (publicEstimate M)
    (fun r => probability M (θ-(r.val : ℝ)/(M : ℝ)))
  rw [he]
  ring

/-- Sum of actual mode amplitudes over both conjugate phases and all bins. -/
theorem modeOutput_total {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]
    (k : ℕ) (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ)
    (hiso : ∀ f, coeffNorm (basis f) = coeffNorm f) :
    (∑ label, Complex.normSq (modeOutput k basis σ label)) = 1 := by
  rw [← singularMass_total basis hiso, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have branch (b : Bool) :
      (∑ r : Bits k, Complex.normSq (modeOutput k basis σ (i,b,r))) =
        singularMass basis i/2 := by
    let M := 2^k
    let θ := if b then -singularTurn (σ i) else singularTurn (σ i)
    have hM : 0 < M := by dsimp [M]; positivity
    simp only [modeOutput_weight, ← Finset.mul_sum]
    rw [show (2 : ℝ)^k = (M : ℝ) by simp [M]]
    change singularMass basis i/2 * (∑ r : Bits k,
      probability M (θ-((outputIndex k r).val : ℝ)/(M : ℝ))) = _
    rw [Equiv.sum_comp (outputIndex k)
      (fun r : Fin M => probability M (θ-(r.val : ℝ)/(M : ℝ)))]
    rw [probability_total hM θ, mul_one]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, branch, branch]
  ring

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.FourierOutcome
