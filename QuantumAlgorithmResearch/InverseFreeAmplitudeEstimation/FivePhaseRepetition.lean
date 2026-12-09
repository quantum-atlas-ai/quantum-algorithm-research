import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseProtocol
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # Executed repetitions of the complete bounded-depth phase protocol

Each repetition contains every multiscale and highest-power shot. The joint
law is obtained from one larger fresh Born experiment, not supplied as free
independent copies of a protocol's output distribution.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A concrete known coin path for comparing path-independent query ledgers. -/
def fiveZeroRecord : (q : ℕ) → FivePhaseRecord q
  | 0 => PUnit.unit
  | q+1 => (0, fiveZeroRecord q)

abbrev FiveRepeatedRecord (K : ℕ) (delta tau : ℝ) := Fin K → FivePrecisionRecord delta tau
noncomputable def fiveLocalSize (delta tau : ℝ) : ℕ :=
  fiveCombinedSize (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)
noncomputable def fiveRepeatedSize (K : ℕ) (delta tau : ℝ) : ℕ :=
  Fintype.card (Fin K × Fin (fiveLocalSize delta tau))
noncomputable def fiveRepeatedIndex (K : ℕ) (delta tau : ℝ) :
    (Fin K × Fin (fiveLocalSize delta tau)) ≃ Fin (fiveRepeatedSize K delta tau) := Fintype.equivFin _
noncomputable def fiveRepeatedPower (K : ℕ) (delta tau : ℝ)
    (i : Fin (fiveRepeatedSize K delta tau)) : ℕ :=
  fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)
    ((fiveRepeatedIndex K delta tau).symm i).2
noncomputable def fiveRepeatedAxis (K : ℕ) (delta tau : ℝ)
    (i : Fin (fiveRepeatedSize K delta tau)) : Bool :=
  fiveCombinedAxis (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)
    ((fiveRepeatedIndex K delta tau).symm i).2

noncomputable def fiveRepeatedRecordsEquiv (K : ℕ) (delta tau : ℝ) :
    FiveRepeatedRecord K delta tau ≃ (Fin (fiveRepeatedSize K delta tau) → Bool) where
  toFun omega i := fiveCombinedRecordsEquiv (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)
    (omega ((fiveRepeatedIndex K delta tau).symm i).1) ((fiveRepeatedIndex K delta tau).symm i).2
  invFun omega k := (fiveCombinedRecordsEquiv (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)).symm
    (fun j => omega (fiveRepeatedIndex K delta tau (k,j)))
  left_inv omega := by funext k; simp
  right_inv omega := by
    funext i
    simp only [Equiv.apply_symm_apply]
    exact congrArg omega ((fiveRepeatedIndex K delta tau).apply_symm_apply i)

noncomputable def fiveRepeatedProgram {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (K : ℕ) (delta tau : ℝ) (r : FiveFreshCoins (fiveRepeatedPower K delta tau)) :=
  fiveFreshProgram (fun _ => B) U0 p m zero (fiveRepeatedPower K delta tau) r
noncomputable def fiveRepeatedMass {d : ℕ} (B U U0 : Operator d) (p m zero : Fin d)
    (hpm : p ≠ m) (K : ℕ) (delta tau : ℝ) (omega : FiveRepeatedRecord K delta tau) : ℝ :=
  fiveFreshMass (fun _ => B) U U0 p m zero hpm (fiveRepeatedPower K delta tau)
    (fiveRepeatedAxis K delta tau) (fiveRepeatedRecordsEquiv K delta tau omega)

/-- Fresh execution, including each preparation and oracle call, proves independence. -/
theorem five_repeated_mass_product {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (K : ℕ) (delta tau : ℝ)
    (omega : FiveRepeatedRecord K delta tau) :
    fiveRepeatedMass B U U0 p m zero hpm K delta tau omega =
      ∏ k, fivePrecisionMass B U U0 p m zero hpm delta tau (omega k) := by
  rw [fiveRepeatedMass, five_fresh_mass_law (fun _ => B) U U0 (fun _ => hB) hU hU0]
  let law := fun j => fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm
    (fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau) j)
    (fiveCombinedAxis (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau) j)
  change (∏ i, (law ((fiveRepeatedIndex K delta tau).symm i).2).prob
    (fiveCombinedRecordsEquiv _ _ (omega ((fiveRepeatedIndex K delta tau).symm i).1)
      ((fiveRepeatedIndex K delta tau).symm i).2)) = _
  rw [(fiveRepeatedIndex K delta tau).symm.prod_comp (fun t =>
    (law t.2).prob (fiveCombinedRecordsEquiv _ _ (omega t.1) t.2)), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro k _
  rw [fivePrecisionMass, fiveCombinedMass, five_fresh_mass_law (fun _ => B) U U0 (fun _ => hB) hU hU0]
  rfl

noncomputable def fivePrecisionLaw {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) : FinDist (FivePrecisionRecord delta tau) where
  prob := fivePrecisionMass B U U0 p m zero hpm delta tau
  nonneg := fun omega => five_combined_mass_nonneg _ _ _ _ _ _ _ _ _ omega
  sum_one := five_combined_mass_sum _ _ _ hB hU hU0 _ _ _ hpm _ _

theorem five_repeated_mass_sum {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (K : ℕ) (delta tau : ℝ) :
    (∑ omega, fiveRepeatedMass B U U0 p m zero hpm K delta tau omega) = 1 := by
  simp_rw [five_repeated_mass_product B U U0 hB hU hU0 p m zero hpm]
  exact (fivePrecisionLaw B U U0 hB hU hU0 p m zero hpm delta tau).sum_probOf K

/-- A complete repetition is paid for, not a free sample of its final classical law. -/
theorem five_repeated_queries {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (K : ℕ) (delta tau : ℝ) (r : FiveFreshCoins (fiveRepeatedPower K delta tau)) :
    freshDataQueries (fiveRepeatedProgram B U0 p m zero K delta tau r) =
      K * (2*(∑ j ∈ Finset.range (fiveCoherenceLevel delta tau+1),
        ramseyShotCount (fiveCoherenceLevel delta tau) j*2^j)+
          2*fivePrecisionShots delta tau*2^(fiveCoherenceLevel delta tau)) := by
  rw [fiveRepeatedProgram, (five_fresh_program_counts _ _ _ _ _ _ _).1]
  change (∑ i, fiveCombinedPower _ _ ((fiveRepeatedIndex K delta tau).symm i).2) = _
  rw [(fiveRepeatedIndex K delta tau).symm.sum_comp (fun t => fiveCombinedPower _ _ t.2),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have h := five_combined_queries B U0 p m zero (fiveCoherenceLevel delta tau)
    (fivePrecisionShots delta tau) (fun _ => fiveZeroRecord _)
  rw [fiveCombinedProgram, (five_fresh_program_counts _ _ _ _ _ _ _).1] at h
  exact congrArg (fun x : ℕ => K*x) h

/-- All repeated readout outcomes constitute one complete known Kraus measurement. -/
theorem five_repeated_readout_complete {d : ℕ} (p m : Fin d) (hpm : p ≠ m)
    (K : ℕ) (delta tau : ℝ) :
    (∑ os, (freshFamilyKraus (fiveRepeatedSize K delta tau)
      (fun i => fiveFreshKraus p m hpm (fiveRepeatedAxis K delta tau i)) os).conjTranspose *
      freshFamilyKraus (fiveRepeatedSize K delta tau)
        (fun i => fiveFreshKraus p m hpm (fiveRepeatedAxis K delta tau i)) os) = 1 :=
  five_fresh_readout_complete p m hpm _ _

theorem five_repeated_input_queries {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (K : ℕ) (delta tau : ℝ) (r : FiveFreshCoins (fiveRepeatedPower K delta tau)) :
    freshInputQueries (fiveRepeatedProgram B U0 p m zero K delta tau r) = 0 :=
  (five_fresh_program_counts _ _ _ _ _ _ _).2

theorem five_repeated_forward {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (K : ℕ) (delta tau : ℝ) (r : FiveFreshCoins (fiveRepeatedPower K delta tau)) :
    ∀ s ∈ fiveRepeatedProgram B U0 p m zero K delta tau r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V :=
  five_fresh_program_forward _ _ _ _ _ _ _

theorem five_repeated_unitary {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (K : ℕ) (delta tau : ℝ)
    (r : FiveFreshCoins (fiveRepeatedPower K delta tau)) :
    evaluateFresh U 1 (fiveRepeatedProgram B U0 p m zero K delta tau r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (fiveRepeatedSize K delta tau)) ℂ :=
  five_fresh_program_unitary _ _ _ (fun _ => hB) hU hU0 p m zero hpm _ _

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
