import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseFinePrecision
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # One actual fresh experiment for multiscale and highest-power phase estimation

The two classical records come from one fresh register family. Its full Born
mass is defined before factorization. The previous estimate affects only the
final classical report, not the quantum preparation of the second batch.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev FiveCombinedSlot (L n : ℕ) := RamseyScheduleSlot L ⊕ (Bool × Fin n)
abbrev FiveCombinedRecord (L n : ℕ) := RamseyScheduleRecord L × FiveFineRecord n
noncomputable def fiveCombinedSize (L n : ℕ) : ℕ := Fintype.card (FiveCombinedSlot L n)
noncomputable def fiveCombinedIndex (L n : ℕ) :
    FiveCombinedSlot L n ≃ Fin (fiveCombinedSize L n) := Fintype.equivFin _

def fiveCombinedSlotPower {L n : ℕ} : FiveCombinedSlot L n → ℕ :=
  Sum.elim (fun t => 2^t.1.1.val) (fun _ => 2^L)
def fiveCombinedSlotAxis {L n : ℕ} : FiveCombinedSlot L n → Bool :=
  Sum.elim (fun t => t.1.2) Prod.fst
noncomputable def fiveCombinedPower (L n : ℕ) (i : Fin (fiveCombinedSize L n)) : ℕ :=
  fiveCombinedSlotPower ((fiveCombinedIndex L n).symm i)
noncomputable def fiveCombinedAxis (L n : ℕ) (i : Fin (fiveCombinedSize L n)) : Bool :=
  fiveCombinedSlotAxis ((fiveCombinedIndex L n).symm i)
def fiveCombinedSlotBit {L n : ℕ} (omega : FiveCombinedRecord L n) :
    FiveCombinedSlot L n → Bool :=
  Sum.elim (fun t => omega.1 t.1 t.2) (fun t => omega.2 t.1 t.2)

/-- Every old/new bit record is retained, including impossible records. -/
noncomputable def fiveCombinedRecordsEquiv (L n : ℕ) :
    FiveCombinedRecord L n ≃ (Fin (fiveCombinedSize L n) → Bool) where
  toFun omega i := fiveCombinedSlotBit omega ((fiveCombinedIndex L n).symm i)
  invFun omega :=
    (fun b k => omega (fiveCombinedIndex L n (.inl ⟨b,k⟩)),
     fun b k => omega (fiveCombinedIndex L n (.inr (b,k))))
  left_inv omega := by
    apply Prod.ext <;> funext b k <;> simp [fiveCombinedSlotBit]
  right_inv omega := by
    funext i
    have he (t : FiveCombinedSlot L n) :
        fiveCombinedSlotBit
          (fun b k => omega (fiveCombinedIndex L n (.inl ⟨b,k⟩)),
           fun b k => omega (fiveCombinedIndex L n (.inr (b,k)))) t =
            omega (fiveCombinedIndex L n t) := by cases t <;> rfl
    dsimp only
    rw [he, Equiv.apply_symm_apply]

noncomputable def fiveCombinedProgram {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (L n : ℕ) (r : FiveFreshCoins (fiveCombinedPower L n)) :=
  fiveFreshProgram (fun _ => B) U0 p m zero (fiveCombinedPower L n) r

/-- The single full-register Kraus/Born execution supplies this joint mass. -/
noncomputable def fiveCombinedMass {d : ℕ} (B U U0 : Operator d) (p m zero : Fin d)
    (hpm : p ≠ m) (L n : ℕ) (omega : FiveCombinedRecord L n) : ℝ :=
  fiveFreshMass (fun _ => B) U U0 p m zero hpm (fiveCombinedPower L n)
    (fiveCombinedAxis L n) (fiveCombinedRecordsEquiv L n omega)

/-- Independence of the two observed records follows from the actual fresh execution. -/
theorem five_combined_mass_product {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (L n : ℕ) (omega : FiveCombinedRecord L n) :
    fiveCombinedMass B U U0 p m zero hpm L n omega =
      fiveScheduledMass B U U0 p m zero hpm L omega.1 *
        fiveFineMass B U U0 p m zero hpm (2^L) n omega.2 := by
  rw [fiveCombinedMass, five_fresh_mass_law (fun _ => B) U U0 (fun _ => hB) hU hU0]
  change (∏ i, (fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm
    (fiveCombinedSlotPower ((fiveCombinedIndex L n).symm i))
    (fiveCombinedSlotAxis ((fiveCombinedIndex L n).symm i))).prob
    (fiveCombinedSlotBit omega ((fiveCombinedIndex L n).symm i))) = _
  rw [(fiveCombinedIndex L n).symm.prod_comp (fun t =>
    (fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm
      (fiveCombinedSlotPower t) (fiveCombinedSlotAxis t)).prob (fiveCombinedSlotBit omega t)),
    Fintype.prod_sum_type]
  rw [five_scheduled_mass_product B U U0 hB hU hU0 p m zero hpm,
    five_fine_mass_product B U U0 hB hU hU0 p m zero hpm]
  simp only [fiveCombinedSlotPower, fiveCombinedSlotAxis, fiveCombinedSlotBit,
    Sum.elim_inl, Sum.elim_inr, Fintype.prod_sigma, Fintype.prod_prod_type,
    fiveScheduleBlockLaw, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf]

theorem five_combined_mass_nonneg {d : ℕ} (B U U0 : Operator d) (p m zero : Fin d)
    (hpm : p ≠ m) (L n : ℕ) (omega : FiveCombinedRecord L n) :
    0 ≤ fiveCombinedMass B U U0 p m zero hpm L n omega :=
  five_fresh_mass_nonneg _ _ _ _ _ _ _ _ _ _

theorem five_combined_mass_sum {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (L n : ℕ) :
    (∑ omega, fiveCombinedMass B U U0 p m zero hpm L n omega) = 1 := by
  simp_rw [five_combined_mass_product B U U0 hB hU hU0 p m zero hpm]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, five_fine_mass_sum B U U0 hB hU hU0 p m zero hpm,
    mul_one, five_scheduled_mass_sum B U U0 hB hU hU0 p m zero hpm]

/-- The final half marginal is its actual fixed-depth experiment, not a resampled batch. -/
theorem five_combined_fine_marginal {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (L n : ℕ) (y : FiveFineRecord n) :
    (∑ x, fiveCombinedMass B U U0 p m zero hpm L n (x,y)) =
      fiveFineMass B U U0 p m zero hpm (2^L) n y := by
  simp_rw [five_combined_mass_product B U U0 hB hU hU0 p m zero hpm]
  rw [← Finset.sum_mul, five_scheduled_mass_sum B U U0 hB hU hU0 p m zero hpm, one_mul]

/-- The whole known Kraus family is complete, including every complementary-space branch. -/
theorem five_combined_readout_complete {d : ℕ} (p m : Fin d) (hpm : p ≠ m) (L n : ℕ) :
    (∑ os, (freshFamilyKraus (fiveCombinedSize L n)
      (fun i => fiveFreshKraus p m hpm (fiveCombinedAxis L n i)) os).conjTranspose *
      freshFamilyKraus (fiveCombinedSize L n)
        (fun i => fiveFreshKraus p m hpm (fiveCombinedAxis L n i)) os) = 1 :=
  five_fresh_readout_complete p m hpm _ _

/-- Known input preparation is explicit; no unknown input oracle supplies copies. -/
theorem five_combined_input_queries {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (L n : ℕ) (r : FiveFreshCoins (fiveCombinedPower L n)) :
    freshInputQueries (fiveCombinedProgram B U0 p m zero L n r) = 0 :=
  (five_fresh_program_counts _ _ _ _ _ _ _).2

/-- Every random path pays the complete multiscale and highest-power ledgers. -/
theorem five_combined_queries {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (L n : ℕ) (r : FiveFreshCoins (fiveCombinedPower L n)) :
    freshDataQueries (fiveCombinedProgram B U0 p m zero L n r) =
      2*(∑ j ∈ Finset.range (L+1), ramseyShotCount L j*2^j) + 2*n*2^L := by
  rw [fiveCombinedProgram, (five_fresh_program_counts _ _ _ _ _ _ _).1]
  change (∑ i, fiveCombinedSlotPower ((fiveCombinedIndex L n).symm i)) = _
  rw [(fiveCombinedIndex L n).symm.sum_comp (fun t => fiveCombinedSlotPower t),
    Fintype.sum_sum_type]
  simp only [fiveCombinedSlotPower, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_id]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ramseyShotCount L j * (2 : ℕ)^j)]

theorem five_combined_forward {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (L n : ℕ) (r : FiveFreshCoins (fiveCombinedPower L n)) :
    ∀ s ∈ fiveCombinedProgram B U0 p m zero L n r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V :=
  five_fresh_program_forward _ _ _ _ _ _ _

theorem five_combined_unitary {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (L n : ℕ)
    (r : FiveFreshCoins (fiveCombinedPower L n)) :
    evaluateFresh U 1 (fiveCombinedProgram B U0 p m zero L n r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (fiveCombinedSize L n)) ℂ :=
  five_fresh_program_unitary _ _ _ (fun _ => hB) hU hU0 p m zero hpm _ _

/-- Unknown phase and visibility do not occur in the observable report. -/
noncomputable def fiveCombinedEstimate {n : ℕ} (L : ℕ) (omega : FiveCombinedRecord L n) : ℝ :=
  fiveFineEstimate (2^L) (fiveScheduledEstimate L omega.1) omega.2

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
