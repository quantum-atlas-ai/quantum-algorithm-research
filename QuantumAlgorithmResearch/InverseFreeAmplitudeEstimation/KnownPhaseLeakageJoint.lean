import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageStatistics
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # One actual experiment for three phases and five leakage frequencies

All phase shots and projective shots share one compiled fresh register family.
Only the phase shots use known coins. The full mixed Kraus/Born mass is defined
first; factorization, success and costs are subsequent theorems about it.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

abbrev KnownPhaseLeakageCoins (delta tau : ℝ) :=
  Fin 3 → FiveFreshCoins (fiveRepeatedPower 3 delta tau)
abbrev KnownPhaseLeakageRecord (delta tau : ℝ) (N : ℕ) :=
  (Fin 3 → FiveRepeatedRecord 3 delta tau) × (Fin 5 → Fin N → Bool)
abbrev KnownPhaseLeakageSlot (delta tau : ℝ) (N : ℕ) :=
  (Fin 3 × Fin (fiveRepeatedSize 3 delta tau)) ⊕ Fin (5*N)
noncomputable def knownPhaseLeakageSize (delta tau : ℝ) (N : ℕ) : ℕ :=
  3*(fiveRepeatedSize 3 delta tau)+5*N
noncomputable def knownPhaseLeakageIndex (delta tau : ℝ) (N : ℕ) :
    KnownPhaseLeakageSlot delta tau N ≃ Fin (knownPhaseLeakageSize delta tau N) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin (5*N)))).trans finSumFinEquiv

noncomputable def knownPhaseLeakageSlotBit {delta tau : ℝ} {N : ℕ}
    (omega : KnownPhaseLeakageRecord delta tau N) : KnownPhaseLeakageSlot delta tau N → Bool :=
  Sum.elim (fun t => fiveRepeatedRecordsEquiv 3 delta tau (omega.1 t.1) t.2)
    (knownLeakageRecordsEquiv N omega.2)

/-- All mixed records are covered exactly, including failed and zero-weight records. -/
noncomputable def knownPhaseLeakageRecordsEquiv (delta tau : ℝ) (N : ℕ) :
    KnownPhaseLeakageRecord delta tau N ≃ (Fin (knownPhaseLeakageSize delta tau N) → Bool) where
  toFun omega i := knownPhaseLeakageSlotBit omega ((knownPhaseLeakageIndex delta tau N).symm i)
  invFun omega :=
    (fun j => (fiveRepeatedRecordsEquiv 3 delta tau).symm
      (fun i => omega (knownPhaseLeakageIndex delta tau N (.inl (j,i)))),
     (knownLeakageRecordsEquiv N).symm
      (fun i => omega (knownPhaseLeakageIndex delta tau N (.inr i))))
  left_inv omega := by
    apply Prod.ext
    · funext j
      simp [knownPhaseLeakageSlotBit]
    · simp [knownPhaseLeakageSlotBit]
  right_inv omega := by
    funext i
    have he (t : KnownPhaseLeakageSlot delta tau N) :
        knownPhaseLeakageSlotBit
          (fun j => (fiveRepeatedRecordsEquiv 3 delta tau).symm
            (fun l => omega (knownPhaseLeakageIndex delta tau N (.inl (j,l)))),
           (knownLeakageRecordsEquiv N).symm
            (fun l => omega (knownPhaseLeakageIndex delta tau N (.inr l)))) t =
          omega (knownPhaseLeakageIndex delta tau N t) := by
      cases t <;> simp [knownPhaseLeakageSlotBit]
    dsimp only
    rw [he, Equiv.apply_symm_apply]

/-- Each slot selects its expanded, original-U preparation word. -/
noncomputable def knownPhaseLeakageSlotTrial (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    KnownPhaseLeakageSlot delta tau N → List (PreparedStep (Fin d)) :=
  Sum.elim
    (fun t => fiveFreshTrials (fun _ => knownTargetAxisBasis Pi U0 v p m t.1) U0 p m zero
      (fiveRepeatedPower 3 delta tau) (r t.1) t.2)
    (polarLeakageFreshTrials U0 (knownTargetFrame Pi U0 v) zero
      (fun i : Fin (5*N) => knownLeakageProbeIndex (finProdFinEquiv.symm i).1))

noncomputable def knownPhaseLeakageTrials (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    Fin (knownPhaseLeakageSize delta tau N) → List (PreparedStep (Fin d)) :=
  fun i => knownPhaseLeakageSlotTrial Pi U0 v p m zero delta tau N r
    ((knownPhaseLeakageIndex delta tau N).symm i)

noncomputable def knownPhaseLeakageProgram (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :=
  compileFreshFamily (knownPhaseLeakageSize delta tau N)
    (knownPhaseLeakageTrials Pi U0 v p m zero delta tau N r)

/-- The physical readout is Ramsey on phase slots and a known projection on rare slots. -/
noncomputable def knownPhaseLeakageSlotKraus (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ) :
    KnownPhaseLeakageSlot delta tau N → Bool → Operator d :=
  Sum.elim (fun t => fiveFreshKraus p m hpm (fiveRepeatedAxis 3 delta tau t.2))
    (fun i => leakageKraus (knownLeakageProjector Pi U0 v (finProdFinEquiv.symm i).1))
noncomputable def knownPhaseLeakageKraus (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ) :
    Fin (knownPhaseLeakageSize delta tau N) → Bool → Operator d :=
  fun i => knownPhaseLeakageSlotKraus Pi U0 v p m hpm delta tau N
    ((knownPhaseLeakageIndex delta tau N).symm i)

noncomputable def knownPhaseLeakageCoinWeight (delta tau : ℝ) : ℝ :=
  ∏ _j : Fin 3, ∏ i : Fin (fiveRepeatedSize 3 delta tau),
    ((5 : ℝ)⁻¹)^(fiveRepeatedPower 3 delta tau i)

/-- At fixed observed coins this is one full mixed-instrument execution. -/
noncomputable def knownPhaseLeakageJointMass (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) (omega : KnownPhaseLeakageRecord delta tau N) : ℝ :=
  knownPhaseLeakageCoinWeight delta tau *
    freshFamilyMass (n := knownPhaseLeakageSize delta tau N) U 1
      (knownPhaseLeakageTrials Pi U0 v p m zero delta tau N r) zero
      (knownPhaseLeakageKraus Pi U0 v p m hpm delta tau N)
      (encodeFreshOutcomes (knownPhaseLeakageSize delta tau N)
        (knownPhaseLeakageRecordsEquiv delta tau N omega))

/-- All known coin paths are marginalized; neither failed records nor branches are removed. -/
noncomputable def knownPhaseLeakageMass (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau N) : ℝ :=
  ∑ r, knownPhaseLeakageJointMass Pi U U0 v p m zero hpm delta tau N r omega

/-- Physical tensor execution at fixed coins supplies the three phase and five rare records. -/
theorem known_phase_leakage_joint_product (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) (omega : KnownPhaseLeakageRecord delta tau N) :
    knownPhaseLeakageJointMass Pi U U0 v p m zero hpm delta tau N r omega =
      (∏ j : Fin 3, fiveFreshJointMass (fun _ => knownTargetAxisBasis Pi U0 v p m j)
        U U0 p m zero hpm (fiveRepeatedPower 3 delta tau) (fiveRepeatedAxis 3 delta tau)
        (r j) (fiveRepeatedRecordsEquiv 3 delta tau (omega.1 j))) *
      knownLeakageBatchMass Pi U U0 v zero N omega.2 := by
  rw [knownPhaseLeakageJointMass, freshFamilyMass_eq_prod]
  simp only [freshOutcomeAt_encode, knownPhaseLeakageTrials, knownPhaseLeakageKraus]
  change knownPhaseLeakageCoinWeight delta tau *
    (∏ i, Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate
      (knownPhaseLeakageSlotKraus Pi U0 v p m hpm delta tau N
        ((knownPhaseLeakageIndex delta tau N).symm i)
        (knownPhaseLeakageSlotBit omega ((knownPhaseLeakageIndex delta tau N).symm i)))
      (ApplyGate (evaluatePrepared U 1 (knownPhaseLeakageSlotTrial Pi U0 v p m zero delta tau N r
        ((knownPhaseLeakageIndex delta tau N).symm i))) (Qatlib.Foundations.PureStateMath.Ket zero))) Finset.univ) = _
  rw [(knownPhaseLeakageIndex delta tau N).symm.prod_comp (fun t =>
    Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (knownPhaseLeakageSlotKraus Pi U0 v p m hpm delta tau N t
      (knownPhaseLeakageSlotBit omega t))
      (ApplyGate (evaluatePrepared U 1 (knownPhaseLeakageSlotTrial Pi U0 v p m zero delta tau N r t))
        (Qatlib.Foundations.PureStateMath.Ket zero))) Finset.univ), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [knownPhaseLeakageSlotTrial, knownPhaseLeakageSlotKraus, knownPhaseLeakageSlotBit,
    Sum.elim_inl, Sum.elim_inr]
  simp only [fiveFreshJointMass, knownLeakageBatchMass, polarLeakageFreshMass,
    freshFamilyMass_eq_prod, freshOutcomeAt_encode]
  rw [knownPhaseLeakageCoinWeight, ← mul_assoc, Finset.prod_mul_distrib]

/-- Averaging the actual independent known coins gives precisely the original experiment marginals. -/
theorem known_phase_leakage_mass_product (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau N) :
    knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega =
      (∏ j : Fin 3, fiveRepeatedMass (knownTargetAxisBasis Pi U0 v p m j)
        U U0 p m zero hpm 3 delta tau (omega.1 j)) *
      knownLeakageBatchMass Pi U U0 v zero N omega.2 := by
  simp only [knownPhaseLeakageMass, known_phase_leakage_joint_product, ← Finset.sum_mul]
  apply congrArg (fun x : ℝ => x * knownLeakageBatchMass Pi U U0 v zero N omega.2)
  exact (Fintype.prod_sum (fun (j : Fin 3) (rj : FiveFreshCoins (fiveRepeatedPower 3 delta tau)) =>
    fiveFreshJointMass (fun _ => knownTargetAxisBasis Pi U0 v p m j) U U0 p m zero hpm
      (fiveRepeatedPower 3 delta tau) (fiveRepeatedAxis 3 delta tau) rj
      (fiveRepeatedRecordsEquiv 3 delta tau (omega.1 j)))).symm

/-- The mixed full-record mass is nonnegative without any postselection. -/
theorem known_phase_leakage_mass_nonneg (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau N) :
    0 ≤ knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega := by
  unfold knownPhaseLeakageMass
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => by positivity) (freshFamilyMass_nonneg _ _ _ _ _ _)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
