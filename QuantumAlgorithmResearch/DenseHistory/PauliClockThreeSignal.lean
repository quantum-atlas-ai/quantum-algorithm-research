import QuantumAlgorithmResearch.DenseHistory.PauliClockSignalExpectation
import QuantumAlgorithmResearch.DenseHistory.ClockThresholdBudget
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
The three actual clipped clock expectations of the same finite paid Pprep
are exactly the three signals in ClockThresholdBudget. The reindexing is
through the actual low/high raw-bit reader. The static second-clock sum is
performed once and cancels one clock cardinality. The primitive and shifted
signals retain both clocks and their squared cardinality denominator.

These finite sums and the register equivalence are proof specifications;
no constructor enumerates clock labels or adds a physical routing word.
The primitive coefficient already contains its negative factor. No second
sign, normalization of environment branches, replacement density or state
preparation input is introduced. Width zero has its ordinary singleton Reg
and needs no exceptional pseudo-index. Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockThreeSignal

open Matrix TaylorFiniteInstructions
open PaidClockPurifierPreparation DyadicClockPulses FilteredEvolution
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The actual low/high reader is a genuine finite equivalence, including q=0.
It changes proof coordinates and executes no permutation. -/
def clockReadEquiv (q : ℕ) : Reg (2*q) ≃ Reg q × Reg q :=
  (Equiv.arrowCongr (finCongr (by omega : 2*q=q+q)) (Equiv.refl Bool)).trans
    (regAppendEquiv q q)

theorem clockReadEquiv_apply (q : ℕ) (z : Reg (2*q)) :
    clockReadEquiv q z=DyadicClockPulseFlow.clockRead q z := rfl

/-- Both existing modules address the same physical low clock wires. -/
theorem firstClock_eq_read (q : ℕ) (z : Reg (2*q)) :
    ClockCoefficientSharedFrame.firstClock q z=(DyadicClockPulseFlow.clockRead q z).1 := by
  funext i
  change z (ClockCoefficientSharedFrame.firstWire i)=z (DyadicClockPulseFlow.firstWire i)
  exact congrArg z (Fin.ext (by rfl))

/-- Exact finite uniform reindexing, with the cardinality transported by the
same actual reader as the clock summation. -/
theorem signal_clockRead (q : ℕ) (w F : Reg q × Reg q → ℝ) :
    Clock.signal (fun z => w (DyadicClockPulseFlow.clockRead q z))
        (fun z => F (DyadicClockPulseFlow.clockRead q z))=
      Clock.signal w F := by
  simp only [Clock.signal,smul_eq_mul]
  rw [Fintype.card_congr (clockReadEquiv q)]
  congr 1
  exact (clockReadEquiv q).sum_comp (fun xy => w xy*F xy)

/-- The second clock is a spectator only in the static scalar family.
The sum contributes its actual cardinality, including card(Reg 0)=1. -/
theorem signal_first_clock (q : ℕ) (w F : Reg q → ℝ) :
    Clock.signal (fun xy : Reg q × Reg q => w xy.1) (fun xy => F xy.1)=
      Clock.signal w F := by
  have hc : (Fintype.card (Reg q) : ℝ)≠0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Reg q)≠0)
  simp only [Clock.signal,smul_eq_mul,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp [hc]

/-- A short name for exactly the logical expectation in weighted_signal.
Pprep is the same actual finite data/purifier preparation throughout. -/
noncomputable def logicalMean {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (ps : List (Pulse q)) (primitive : Bool) : ℝ :=
  (Inner (logicalState (n:=n) (e:=e) q Pprep)
    (TensorGate (PauliClockWeightedSignal.target n R q m d bw h J ps primitive)
      (1 : Matrix (Reg e) (Reg e) ℂ)*ᵥlogicalState (n:=n) (e:=e) q Pprep)).re

theorem logicalMean_eq_pair_signal {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (ps : List (Pulse q)) (primitive : Bool) :
    logicalMean R q m d bw h J Pprep ps primitive=
      Clock.signal (fun xy : Reg q × Reg q => Clock.thresholdActualWeight q m d bw primitive xy.1)
        (fun xy => PauliClockSignalExpectation.scalarObservable R h J Pprep
          (DyadicClockPulses.activeTime ps xy.1 xy.2 : ℝ)) := by
  unfold logicalMean
  rw [PauliClockSignalExpectation.weighted_signal]
  simp only [PauliClockSignalExpectation.actualWeight,firstClock_eq_read,
    PauliClockSignalExpectation.activeTime]
  exact signal_clockRead q
        (fun xy => Clock.thresholdActualWeight q m d bw primitive xy.1)
        (fun xy => PauliClockSignalExpectation.scalarObservable R h J Pprep
          (DyadicClockPulses.activeTime ps xy.1 xy.2 : ℝ))

noncomputable def staticFamily {n e : ℕ} (R q : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) (x : Reg q) : ℝ :=
  PauliClockSignalExpectation.scalarObservable R h J Pprep
    (Clock.staticTime (2^q) (S : ℝ) (Clock.clockLabel q x))

noncomputable def primitiveFamily {n e : ℕ} (R q : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) (xy : Reg q × Reg q) : ℝ :=
  PauliClockSignalExpectation.scalarObservable R h J Pprep
    (Clock.primitiveTime (2^q) (S : ℝ) (Clock.clockLabel q xy.1,Clock.clockLabel q xy.2))

noncomputable def shiftedFamily {n e : ℕ} (R q : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S T : ℚ) (xy : Reg q × Reg q) : ℝ :=
  PauliClockSignalExpectation.scalarObservable R h J Pprep
    ((T : ℝ)+Clock.primitiveTime (2^q) (S : ℝ)
      (Clock.clockLabel q xy.1,Clock.clockLabel q xy.2))

noncomputable def staticSignal {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) : ℝ :=
  Clock.signal (Clock.thresholdActualWeight q m d bw false) (staticFamily R q h J Pprep S)

/-- The negative primitive coefficient is already in thresholdActualWeight true. -/
noncomputable def primitiveSignal {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) : ℝ :=
  Clock.signal (fun xy : Reg q × Reg q => Clock.thresholdActualWeight q m d bw true xy.1)
    (primitiveFamily R q h J Pprep S)

noncomputable def shiftedSignal {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S T : ℚ) : ℝ :=
  Clock.signal (fun xy : Reg q × Reg q => Clock.thresholdActualWeight q m d bw true xy.1)
    (shiftedFamily R q h J Pprep S T)

/-- Static expectation: the unused second uniform clock is genuinely summed out. -/
theorem logicalMean_static {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) :
    logicalMean R q m d bw h J Pprep (staticPulses q S) false=
      staticSignal R q m d bw h J Pprep S := by
  rw [logicalMean_eq_pair_signal]
  simp only [DyadicClockPulses.static_activeTime,staticSignal]
  exact signal_first_clock q (Clock.thresholdActualWeight q m d bw false)
    (fun x => PauliClockSignalExpectation.scalarObservable R h J Pprep
      (Clock.staticTime (2^q) (S : ℝ) (Clock.clockLabel q x)))

theorem logicalMean_primitive {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) :
    logicalMean R q m d bw h J Pprep (primitivePulses q S) true=
      primitiveSignal R q m d bw h J Pprep S := by
  rw [logicalMean_eq_pair_signal]
  simp only [DyadicClockPulses.primitive_activeTime,primitiveSignal]
  rfl

theorem logicalMean_shifted {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S T : ℚ) :
    logicalMean R q m d bw h J Pprep (shiftedPulses q S T) true=
      shiftedSignal R q m d bw h J Pprep S T := by
  rw [logicalMean_eq_pair_signal]
  simp only [DyadicClockPulses.shifted_activeTime,shiftedSignal]
  rfl

/-- The exact one-clock denominator, with no data or environment divisor. -/
theorem staticSignal_eq_sum {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) :
    staticSignal R q m d bw h J Pprep S=
      (Fintype.card (Reg q) : ℝ)⁻¹ * ∑ x : Reg q,
        Clock.thresholdActualWeight q m d bw false x*staticFamily R q h J Pprep S x := rfl

/-- The primitive denominator is card(Reg q)^2, not a second branch normalization. -/
theorem primitiveSignal_eq_sum {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) :
    primitiveSignal R q m d bw h J Pprep S=
      ((Fintype.card (Reg q) : ℝ)^2)⁻¹ * ∑ x : Reg q, ∑ y : Reg q,
        Clock.thresholdActualWeight q m d bw true x*primitiveFamily R q h J Pprep S (x,y) := by
  simp only [primitiveSignal,Clock.signal,smul_eq_mul,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,pow_two]

theorem shiftedSignal_eq_sum {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S T : ℚ) :
    shiftedSignal R q m d bw h J Pprep S T=
      ((Fintype.card (Reg q) : ℝ)^2)⁻¹ * ∑ x : Reg q, ∑ y : Reg q,
        Clock.thresholdActualWeight q m d bw true x*shiftedFamily R q h J Pprep S T (x,y) := by
  simp only [shiftedSignal,Clock.signal,smul_eq_mul,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,pow_two]

/-- The exact gT/gS/gS combination consumed by ClockThresholdBudget.
All three families use the marginal of the same actual Pprep. -/
theorem logicalCombination_eq_thresholdActualCombination {n e : ℕ}
    (R q m d bw : ℕ) (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e))) (g : ℝ) (S T : ℚ) :
    g*((T : ℝ)*logicalMean R q m d bw h J Pprep (staticPulses q S) false+
      (S : ℝ)*(logicalMean R q m d bw h J Pprep (shiftedPulses q S T) true-
        logicalMean R q m d bw h J Pprep (primitivePulses q S) true))=
      Clock.thresholdActualCombination q m d bw g (T : ℝ) (S : ℝ)
        (staticFamily R q h J Pprep S) (primitiveFamily R q h J Pprep S)
        (shiftedFamily R q h J Pprep S T) := by
  rw [logicalMean_static,logicalMean_shifted,logicalMean_primitive]
  rfl

end QuantumAlgorithmResearch.DenseHistory.PauliClockThreeSignal
