import QuantumAlgorithmResearch.DenseHistory.PauliClockPhysicalSignal
import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeSignal
import QuantumAlgorithmResearch.DenseHistory.PauliClockSignalBound
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
The three real means below are signed Born probabilities of the actual
full-zero readout circuits. Each pulse table retains its own actual work
pool and its own environment-prefix rotation count. All three use the same
supplied finite preparation Pprep and hence the same actual data marginal.

Their scalar combination is compared first to the clipped threshold
combination and then to its rational-weight ideal combination. Only the
second comparison requires Odd d. The scalar unit bounds are proved from
the same legal paid Pprep; no density or signal-success law is supplied.
The primitive negative weight is already present in the true coefficient.
This is a combination of exact Born means, not a statistical estimate, a
single combined circuit, amplitude estimation, or a full-Hamiltonian tail
bound. Physical words and fees remain those of PaidPauliClockReadout.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockThreeReadout

open Matrix TaylorFiniteInstructions
open DyadicClockPulses PauliClockThreeSignal FilteredEvolution
open scoped Classical Matrix.Norms.L2Operator

/-- An actual readout mean, retaining its table-dependent physical layout. -/
noncomputable def pulseMean (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (ps : List (Pulse q)) (primitive : Bool) : ℝ :=
  PaidPauliClockReadout.mean n R hRn q s m d bw e br h J ps primitive Pprep

/-- Actual finite native error ledger; the rotation count is that of Cenv
for this table, not a common ideal time or a different layout. -/
noncomputable def pulseError (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : ℝ :=
  2*((ps.length : ℝ)/(2 : ℝ)^s)+
    16*(FiniteKnownControlWhole.rotationCount
      (PaidPauliClockReadout.signal n R hRn q s m d bw e h J ps primitive) : ℝ)/(2 : ℝ)^br

theorem pulseMean_logical_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (ps : List (Pulse q)) (primitive : Bool) :
    |pulseMean n R hRn q s m d bw e br h J Pprep ps primitive-
      logicalMean R q m d bw h J Pprep ps primitive| ≤
      pulseError n R hRn q s m d bw e br h J ps primitive := by
  have hh := PauliClockPhysicalSignal.physical_signal_error n R hRn q s m d bw e br
    h J ps primitive Pprep hP
  rw [← PauliClockSignalExpectation.weighted_signal (n:=n) (e:=e)
    R q m d bw h J Pprep ps primitive] at hh
  simpa only [pulseMean,logicalMean,pulseError,PauliClockWeightedSignal.error] using hh

/-- Static mean: the second clock is summed out by the exact signal theorem. -/
theorem static_mean_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (S : ℚ) :
    |pulseMean n R hRn q s m d bw e br h J Pprep (staticPulses q S) false-
      staticSignal R q m d bw h J Pprep S| ≤
      pulseError n R hRn q s m d bw e br h J (staticPulses q S) false := by
  rw [← logicalMean_static R q m d bw h J Pprep S]
  exact pulseMean_logical_error n R hRn q s m d bw e br h J Pprep hP _ false

theorem primitive_mean_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (S : ℚ) :
    |pulseMean n R hRn q s m d bw e br h J Pprep (primitivePulses q S) true-
      primitiveSignal R q m d bw h J Pprep S| ≤
      pulseError n R hRn q s m d bw e br h J (primitivePulses q S) true := by
  rw [← logicalMean_primitive R q m d bw h J Pprep S]
  exact pulseMean_logical_error n R hRn q s m d bw e br h J Pprep hP _ true

theorem shifted_mean_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (S T : ℚ) :
    |pulseMean n R hRn q s m d bw e br h J Pprep (shiftedPulses q S T) true-
      shiftedSignal R q m d bw h J Pprep S T| ≤
      pulseError n R hRn q s m d bw e br h J (shiftedPulses q S T) true := by
  rw [← logicalMean_shifted R q m d bw h J Pprep S T]
  exact pulseMean_logical_error n R hRn q s m d bw e br h J Pprep hP _ true

/-- Three scalar errors, with no assumption about sampling independence. -/
theorem combination_abs_error (g T S D P Q d p q εD εP εQ : ℝ)
    (hg : 0≤g) (hT : 0≤T) (hS : 0≤S)
    (hD : |D-d|≤εD) (hP : |P-p|≤εP) (hQ : |Q-q|≤εQ) :
    |g*(T*D+S*(Q-P))-g*(T*d+S*(q-p))| ≤ g*(T*εD+S*(εQ+εP)) := by
  have he : g*(T*D+S*(Q-P))-g*(T*d+S*(q-p))=
      g*(T*(D-d)+S*((Q-q)-(P-p))) := by ring
  have hdiff : |(Q-q)-(P-p)|≤|Q-q|+|P-p| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (Q-q) (P-p)
  rw [he,abs_mul,abs_of_nonneg hg]
  apply mul_le_mul_of_nonneg_left _ hg
  calc
    _ ≤ |T*(D-d)|+|S*((Q-q)-(P-p))| := by
      simpa only [Real.norm_eq_abs] using norm_add_le (T*(D-d)) (S*((Q-q)-(P-p)))
    _ = T*|D-d|+S*|(Q-q)-(P-p)| := by
      rw [abs_mul,abs_of_nonneg hT,abs_mul,abs_of_nonneg hS]
    _ ≤ T*εD+S*(εQ+εP) := add_le_add
      (mul_le_mul_of_nonneg_left hD hT)
      (mul_le_mul_of_nonneg_left (hdiff.trans (add_le_add hQ hP)) hS)

noncomputable def actualCombination (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e))) (g : ℝ) (S T : ℚ) : ℝ :=
  g*((T : ℝ)*pulseMean n R hRn q s m d bw e br h J Pprep (staticPulses q S) false+
    (S : ℝ)*(pulseMean n R hRn q s m d bw e br h J Pprep (shiftedPulses q S T) true-
      pulseMean n R hRn q s m d bw e br h J Pprep (primitivePulses q S) true))

noncomputable def combinationError (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (g : ℝ) (S T : ℚ) : ℝ :=
  g*((T : ℝ)*pulseError n R hRn q s m d bw e br h J (staticPulses q S) false+
    (S : ℝ)*(pulseError n R hRn q s m d bw e br h J (shiftedPulses q S T) true+
      pulseError n R hRn q s m d bw e br h J (primitivePulses q S) true))

noncomputable def clippedCombination {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (g : ℝ) (S T : ℚ) : ℝ :=
  Clock.thresholdActualCombination q m d bw g (T : ℝ) (S : ℝ)
    (staticFamily R q h J Pprep S) (primitiveFamily R q h J Pprep S)
    (shiftedFamily R q h J Pprep S T)

noncomputable def idealCombination {n e : ℕ} (R q m d : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (g : ℝ) (S T : ℚ) : ℝ :=
  Clock.thresholdIdealCombination q m d g (T : ℝ) (S : ℝ)
    (staticFamily R q h J Pprep S) (primitiveFamily R q h J Pprep S)
    (shiftedFamily R q h J Pprep S T)

/-- Actual exact Born means to the same three clipped signals. Each error
contains its actual pulse length and actual environment-prefix rotation count. -/
theorem actual_clipped_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (g : ℝ) (S T : ℚ)
    (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) :
    |actualCombination n R hRn q s m d bw e br h J Pprep g S T-
      clippedCombination R q m d bw h J Pprep g S T| ≤
      combinationError n R hRn q s m d bw e br h J g S T := by
  have hs : (0 : ℝ)≤(S : ℝ) := by exact_mod_cast hS
  have ht : (0 : ℝ)≤(T : ℝ) := by exact_mod_cast hT
  simpa only [actualCombination,clippedCombination,combinationError,
    Clock.thresholdActualCombination,Clock.thresholdCombination,
    staticSignal,primitiveSignal,shiftedSignal,smul_eq_mul] using
    combination_abs_error g (T : ℝ) (S : ℝ)
      (pulseMean n R hRn q s m d bw e br h J Pprep (staticPulses q S) false)
      (pulseMean n R hRn q s m d bw e br h J Pprep (primitivePulses q S) true)
      (pulseMean n R hRn q s m d bw e br h J Pprep (shiftedPulses q S T) true)
      (staticSignal R q m d bw h J Pprep S)
      (primitiveSignal R q m d bw h J Pprep S)
      (shiftedSignal R q m d bw h J Pprep S T)
      (pulseError n R hRn q s m d bw e br h J (staticPulses q S) false)
      (pulseError n R hRn q s m d bw e br h J (primitivePulses q S) true)
      (pulseError n R hRn q s m d bw e br h J (shiftedPulses q S T) true)
      hg ht hs
      (static_mean_error n R hRn q s m d bw e br h J Pprep hP S)
      (primitive_mean_error n R hRn q s m d bw e br h J Pprep hP S)
      (shifted_mean_error n R hRn q s m d bw e br h J Pprep hP S T)

/-- The threshold comparison is paid once at each of gT/gS/gS. The unit
bounds are actual consequences of this same Pprep's marginal. -/
theorem ideal_clipped_error {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret))
    (hd : Odd d) (g : ℝ) (S T : ℚ) (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) :
    |idealCombination R q m d h J Pprep g S T-
      clippedCombination R q m d bw h J Pprep g S T| ≤
      g*((T : ℝ)+2*(S : ℝ))*(2/(2 : ℝ)^bw) := by
  have hs : (0 : ℝ)≤(S : ℝ) := by exact_mod_cast hS
  have ht : (0 : ℝ)≤(T : ℝ) := by exact_mod_cast hT
  have hD : ∀ x, ‖staticFamily R q h J Pprep S x‖≤1 := by
    intro x
    exact PauliClockSignalBound.scalarObservable_norm_le_one R h J Pprep hP _
  have hP' : ∀ xy, ‖primitiveFamily R q h J Pprep S xy‖≤1 := by
    intro xy
    exact PauliClockSignalBound.scalarObservable_norm_le_one R h J Pprep hP _
  have hQ : ∀ xy, ‖shiftedFamily R q h J Pprep S T xy‖≤1 := by
    intro xy
    exact PauliClockSignalBound.scalarObservable_norm_le_one R h J Pprep hP _
  simpa only [idealCombination,clippedCombination,Real.norm_eq_abs,mul_one] using
    Clock.thresholdCombination_error q m d bw hd g (T : ℝ) (S : ℝ) 1 hg ht hs
      (staticFamily R q h J Pprep S) (primitiveFamily R q h J Pprep S)
      (shiftedFamily R q h J Pprep S T) hD hP' hQ

/-- Full current scalar ledger: actual means to rational-weight ideal means.
Odd d is used only for the additional coefficient approximation term. -/
theorem actual_ideal_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (hd : Odd d)
    (g : ℝ) (S T : ℚ) (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) :
    |actualCombination n R hRn q s m d bw e br h J Pprep g S T-
      idealCombination R q m d h J Pprep g S T| ≤
      combinationError n R hRn q s m d bw e br h J g S T+
        g*((T : ℝ)+2*(S : ℝ))*(2/(2 : ℝ)^bw) := by
  have hc := actual_clipped_error n R hRn q s m d bw e br h J Pprep hP g S T hg hS hT
  have hi := ideal_clipped_error R q m d bw h J Pprep hP hd g S T hg hS hT
  calc
    _ ≤ |actualCombination n R hRn q s m d bw e br h J Pprep g S T-
          clippedCombination R q m d bw h J Pprep g S T|+
        |clippedCombination R q m d bw h J Pprep g S T-
          idealCombination R q m d h J Pprep g S T| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hc (by rw [abs_sub_comm]; exact hi)

end QuantumAlgorithmResearch.DenseHistory.PauliClockThreeReadout
