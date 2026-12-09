import QuantumAlgorithmResearch.DenseHistory.LocalPauliReadout
import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedInstrument
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Foundations.BornMetrics.EventProbability
import Mathlib.Data.List.OfFn
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! One actually observed local Pauli trial. A fresh coin is Hadamard-prepared,
measured, and used for classical feed-forward to the center gates. The last
partition reads only the center and local sector and preserves coherence in the
unmeasured environment. Data preparation and repeated fresh trials are separate
obligations; the counts here are program-constructor counts. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical

abbrev TrialData (S E : Type*) := Bool × (S × E)
abbrev TrialSpace (S E : Type*) := Bool × TrialData S E

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

noncomputable def trialRegEquiv : TrialSpace S E ≃ Fin (Fintype.card (TrialSpace S E)) :=
  Fintype.equivFin _

noncomputable def trialLocalEquiv : (Bool × S) ≃ Fin (Fintype.card (Bool × S)) :=
  Fintype.equivFin _

noncomputable def trialCoinGate :
    Matrix (Fin (Fintype.card (TrialSpace S E))) (Fin (Fintype.card (TrialSpace S E))) ℂ :=
  relabelGate trialRegEquiv (TensorGate Hadamard (1 : Matrix (TrialData S E) (TrialData S E) ℂ))

noncomputable def trialCenterGate (V : Matrix Bool Bool ℂ) :
    Matrix (Fin (Fintype.card (TrialSpace S E))) (Fin (Fintype.card (TrialSpace S E))) ℂ :=
  relabelGate trialRegEquiv
    (TensorGate (1 : Matrix Bool Bool ℂ) (TensorGate V (1 : Matrix (S × E) (S × E) ℂ)))

noncomputable def trialCoinLabel (i : Fin (Fintype.card (TrialSpace S E))) : Fin 2 :=
  boolEquivFin2 (trialRegEquiv.symm i).1

noncomputable def trialLocalLabel (i : Fin (Fintype.card (TrialSpace S E))) :
    Fin (Fintype.card (Bool × S)) :=
  trialLocalEquiv ((trialRegEquiv.symm i).2.1, (trialRegEquiv.symm i).2.2.1)

noncomputable def trialLocalReadout : ObservedCircuit (Fin (Fintype.card (TrialSpace S E))) :=
  .measure (Fintype.card (Bool × S)) trialLocalLabel (fun _ => .halt true)

noncomputable def trialAxisReadout (a : Bool) :
    ObservedCircuit (Fin (Fintype.card (TrialSpace S E))) :=
  if a then
    .step (.gate (trialCenterGate phaseSdag))
      (.step (.gate (trialCenterGate Hadamard)) trialLocalReadout)
  else .step (.gate (trialCenterGate Hadamard)) trialLocalReadout

noncomputable def localPauliTrial : ObservedCircuit (Fin (Fintype.card (TrialSpace S E))) :=
  .step (.gate trialCoinGate)
    (.measure 2 trialCoinLabel (fun a => trialAxisReadout (boolEquivFin2.symm a)))

noncomputable def trialInput (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) :
    Qatlib.Foundations.PureStateMath.QState (Fin (Fintype.card (TrialSpace S E))) :=
  relabelState trialRegEquiv (TensorState (Qatlib.Foundations.PureStateMath.Ket false) φ)

private theorem trial_phase_unitary : phaseSdag ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;> simp [phaseSdag, Matrix.mul_apply, Matrix.diagonal_apply]

theorem trial_coin_gate_unitary :
    (trialCoinGate (S := S) (E := E)) ∈
      Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace S E))) ℂ := by
  exact (relabelGate_mem_unitaryGroup trialRegEquiv _).mpr
    (tensorGate_unitary hadamard_unitary (Submonoid.one_mem _))

theorem trial_center_gate_unitary (V : Matrix Bool Bool ℂ)
    (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    (trialCenterGate (S := S) (E := E) V) ∈
      Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace S E))) ℂ := by
  exact (relabelGate_mem_unitaryGroup trialRegEquiv _).mpr
    (tensorGate_unitary (Submonoid.one_mem _)
      (tensorGate_unitary hV (Submonoid.one_mem _)))

theorem local_pauli_trial_wellFormed :
    observedWellFormed (localPauliTrial (S := S) (E := E)) := by
  refine ⟨trial_coin_gate_unitary, ?_⟩
  intro a
  have haxis (b : Bool) : observedWellFormed (trialAxisReadout (S := S) (E := E) b) := by
    cases b
    · exact ⟨trial_center_gate_unitary Hadamard hadamard_unitary, fun _ => trivial⟩
    · exact ⟨trial_center_gate_unitary phaseSdag trial_phase_unitary,
        trial_center_gate_unitary Hadamard hadamard_unitary, fun _ => trivial⟩
  exact haxis _

theorem local_pauli_trial_leaf_count :
    observedLeafCount (localPauliTrial (S := S) (E := E)) =
      2 * Fintype.card (Bool × S) := by
  have hlocal : observedLeafCount (trialLocalReadout (S := S) (E := E)) =
      Fintype.card (Bool × S) := by
    simp only [trialLocalReadout, observedLeafCount, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have haxis (a : Bool) : observedLeafCount (trialAxisReadout (S := S) (E := E) a) =
      Fintype.card (Bool × S) := by
    cases a <;> simpa only [trialAxisReadout, Bool.false_eq_true, if_false, if_true,
      observedLeafCount] using hlocal
  change (∑ a : Fin 2, observedLeafCount (trialAxisReadout (boolEquivFin2.symm a))) = _
  simp_rw [haxis]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

noncomputable def trialOutcomeEquiv :
    (Bool × (Bool × S)) ≃
      Fin (observedLeafCount (localPauliTrial (S := S) (E := E))) :=
  ((Equiv.prodCongr boolEquivFin2 trialLocalEquiv).trans finProdFinEquiv).trans
    (finCongr local_pauli_trial_leaf_count.symm)

noncomputable def localPauliTrialInstrument :
    Instrument (Bool × (Bool × S)) (Fintype.card (TrialSpace S E))
      (Fintype.card (TrialSpace S E)) :=
  (observedInstrument 1 (Submonoid.one_mem _) localPauliTrial
    local_pauli_trial_wellFormed).coarsen trialOutcomeEquiv.symm

noncomputable def trialDataEvent (z : Bool) (s : S) : Finset (TrialData S E) :=
  Finset.univ.filter (fun p => p.1 = z ∧ p.2.1 = s)

noncomputable def trialBranchState (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (o : Bool × (Bool × S)) :
    Qatlib.Foundations.PureStateMath.QState (Fin (Fintype.card (TrialSpace S E))) :=
  relabelState trialRegEquiv (((Real.sqrt 2 : ℂ)⁻¹) •
    TensorState (Qatlib.Foundations.PureStateMath.Ket o.1)
      (Collapse (fairPauliState o.1 φ) (trialDataEvent o.2.1 o.2.2)))

private noncomputable def trialCoinProjector (a : Fin 2) :
    Matrix (Fin (Fintype.card (TrialSpace S E))) (Fin (Fintype.card (TrialSpace S E))) ℂ :=
  Projector (Finset.univ.filter (fun i => trialCoinLabel i = a))

private noncomputable def trialLocalProjector (u : Fin (Fintype.card (Bool × S))) :
    Matrix (Fin (Fintype.card (TrialSpace S E))) (Fin (Fintype.card (TrialSpace S E))) ℂ :=
  Projector (Finset.univ.filter (fun i => trialLocalLabel i = u))

private noncomputable def trialExpectedLeaf (a : Fin 2) (u : Fin (Fintype.card (Bool × S))) :
    ObservedKrausLeaf (Fintype.card (TrialSpace S E)) where
  operator := trialLocalProjector u * trialCenterGate Hadamard *
    (if boolEquivFin2.symm a then trialCenterGate phaseSdag else 1) *
      trialCoinProjector a * trialCoinGate
  accepted := true
  queries := 0
  gates := 2 + (if boolEquivFin2.symm a then 1 else 0)
  measurements := 2
  outcomes := [(2, a.val), (Fintype.card (Bool × S), u.val)]

private theorem trial_flatten_singletons {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  change (List.ofFn ((fun x : α => [x]) ∘ f)).flatten = List.ofFn f
  rw [← List.map_ofFn]
  have h (xs : List α) : (xs.map (fun x => [x])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  exact h _

private theorem trial_local_leaves :
    observedKrausLeaves 1 (trialLocalReadout (S := S) (E := E)) =
      List.ofFn (fun u : Fin (Fintype.card (Bool × S)) =>
        (⟨trialLocalProjector u, true, 0, 0, 1,
          [(Fintype.card (Bool × S), u.val)]⟩ :
          ObservedKrausLeaf (Fintype.card (TrialSpace S E)))) := by
  simp only [trialLocalReadout, observedKrausLeaves, List.map_cons, List.map_nil,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, Matrix.one_mul, Nat.zero_add]
  exact trial_flatten_singletons _

private theorem trial_expected_leaves :
    observedKrausLeaves 1 (localPauliTrial (S := S) (E := E)) =
      (List.ofFn (fun a : Fin 2 =>
        List.ofFn (fun u : Fin (Fintype.card (Bool × S)) => trialExpectedLeaf a u))).flatten := by
  simp only [localPauliTrial, observedKrausLeaves, List.map_flatten, List.map_ofFn,
    List.map_map, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext a
  cases ha : boolEquivFin2.symm a <;>
    simp only [trialAxisReadout, ha, Bool.false_eq_true, if_false, if_true,
      observedKrausLeaves, trial_local_leaves, List.map_ofFn, List.map_map,
      Function.comp_def]
  all_goals
    apply congrArg List.ofFn
    funext u
    simp only [trialExpectedLeaf, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, ha, Bool.false_eq_true,
      if_false, if_true, trialCoinProjector, Matrix.mul_one, Matrix.mul_assoc,
      Nat.zero_add, Nat.add_zero, List.cons_append, List.nil_append]

private theorem trial_flatten_product {α : Type*} {m n : ℕ}
    (f : Fin m → Fin n → α) :
    (List.ofFn (fun a => List.ofFn (f a))).flatten =
      List.ofFn (fun i : Fin (m*n) =>
        f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
  symm
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  have hi : (⟨a.val*n+b.val, by nlinarith [a.isLt, b.isLt]⟩ : Fin (m*n)) =
      finProdFinEquiv (a,b) := by
    apply Fin.ext
    change a.val*n+b.val = b.val+n*a.val
    ac_rfl
  simp only [hi, Equiv.symm_apply_apply]

private theorem trial_leaf_eq (o : Bool × (Bool × S)) :
    observedLeaf 1 localPauliTrial (trialOutcomeEquiv (E := E) o) =
      trialExpectedLeaf (boolEquivFin2 o.1) (trialLocalEquiv o.2) := by
  have hl := observedLeaf_ofFn 1 (localPauliTrial (S := S) (E := E))
  rw [trial_expected_leaves, trial_flatten_product] at hl
  have hc := List.ofFn_congr (local_pauli_trial_leaf_count (S := S) (E := E)).symm
    (fun i : Fin (2 * Fintype.card (Bool × S)) =>
      trialExpectedLeaf (S := S) (E := E) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  rw [hc] at hl
  have hf := List.ofFn_injective hl
  have hp := congrFun hf (trialOutcomeEquiv (E := E) o)
  simpa [trialOutcomeEquiv, finCongr] using hp

theorem local_pauli_trial_leaf_counts (o : Bool × (Bool × S)) :
    let l := observedLeaf 1 localPauliTrial (trialOutcomeEquiv (E := E) o)
    l.accepted = true ∧ l.queries = 0 ∧ l.gates = 2 + (if o.1 then 1 else 0) ∧
      l.measurements = 2 ∧
      l.outcomes = [(2, (boolEquivFin2 o.1).val),
        (Fintype.card (Bool × S), (trialLocalEquiv o.2).val)] := by
  dsimp only
  rw [trial_leaf_eq]
  simp only [trialExpectedLeaf, Equiv.symm_apply_apply, and_self]

private theorem trial_projector_relabel {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (p : I → Prop) [DecidablePred p] :
    Projector (Finset.univ.filter (fun j => p (e.symm j))) =
      relabelGate e (Projector (Finset.univ.filter p)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Projector, relabelGate]
  · have hs : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [Projector, relabelGate, hij, hs]

private theorem trial_coin_projector_relabel (a : Bool) :
    trialCoinProjector (S := S) (E := E) (boolEquivFin2 a) =
      relabelGate trialRegEquiv
        (TensorGate (Projector {a}) (1 : Matrix (TrialData S E) (TrialData S E) ℂ)) := by
  have he : trialCoinProjector (S := S) (E := E) (boolEquivFin2 a) =
      relabelGate trialRegEquiv
        (Projector (Finset.univ.filter (fun p : TrialSpace S E => p.1 = a))) := by
    simpa [trialCoinProjector, trialCoinLabel] using
      trial_projector_relabel (trialRegEquiv (S := S) (E := E)) (fun p => p.1 = a)
  rw [he]
  apply congrArg (relabelGate trialRegEquiv)
  ext ⟨b,p⟩ ⟨c,q⟩
  by_cases hbc : b = c <;> by_cases hpq : p = q <;>
    simp [Projector, TensorGate, Prod.mk.injEq, hbc, hpq]

private theorem trial_local_projector_relabel (u : Bool × S) :
    trialLocalProjector (E := E) (trialLocalEquiv u) =
      relabelGate trialRegEquiv
        (TensorGate (1 : Matrix Bool Bool ℂ) (Projector (trialDataEvent u.1 u.2))) := by
  have he : trialLocalProjector (E := E) (trialLocalEquiv u) =
      relabelGate trialRegEquiv (Projector (Finset.univ.filter
        (fun p : TrialSpace S E => p.2.1 = u.1 ∧ p.2.2.1 = u.2))) := by
    simpa [trialLocalProjector, trialLocalLabel, Prod.ext_iff] using
      trial_projector_relabel (trialRegEquiv (S := S) (E := E))
        (fun p => p.2.1 = u.1 ∧ p.2.2.1 = u.2)
  rw [he]
  apply congrArg (relabelGate trialRegEquiv)
  ext ⟨a,p⟩ ⟨b,q⟩
  by_cases hab : a = b <;> by_cases hpq : p = q <;>
    simp [Projector, TensorGate, trialDataEvent, Prod.mk.injEq, hab, hpq]

/-- The actual data partition is a local Lüders projector with the identity
on the entire environment, after only the stated associativity relabeling. -/
theorem trial_data_projector_environment (z : Bool) (s : S) :
    relabelGate (Equiv.prodAssoc Bool S E).symm (Projector (trialDataEvent z s)) =
      TensorGate (Projector {(z,s)}) (1 : Matrix E E ℂ) := by
  ext ⟨⟨b,t⟩,e⟩ ⟨⟨c,u⟩,f⟩
  by_cases hbc : b = c <;> by_cases htu : t = u <;> by_cases hef : e = f <;>
    simp [relabelGate, Projector, trialDataEvent, TensorGate,
      Prod.mk.injEq, hbc, htu, hef]

private theorem trial_leaf_operator (o : Bool × (Bool × S)) :
    (observedLeaf 1 localPauliTrial (trialOutcomeEquiv (E := E) o)).operator =
      relabelGate trialRegEquiv
        (TensorGate (Projector {o.1} * Hadamard)
          (Projector (trialDataEvent o.2.1 o.2.2) *
            TensorGate (fairPauliBasis o.1) (1 : Matrix (S × E) (S × E) ℂ))) := by
  rw [trial_leaf_eq]
  simp only [trialExpectedLeaf, Equiv.symm_apply_apply]
  rw [trial_coin_projector_relabel, trial_local_projector_relabel]
  rcases o with ⟨a,z,s⟩
  cases a <;>
    simp [trialCenterGate, trialCoinGate, fairPauliBasis,
      ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, tensorGate_mul, Matrix.mul_assoc]

private theorem trial_coin_branch (a : Bool) :
    ApplyGate (Projector {a} * Hadamard) (Qatlib.Foundations.PureStateMath.Ket false) =
      (Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket a := by
  rw [applyGate_mul, applyGate_hadamard_ket_false]
  change Collapse Plus {a} = _
  funext b
  rw [collapse_apply]
  cases a <;> cases b <;> simp [Plus, Hadamard, Qatlib.Foundations.PureStateMath.Ket]

/-- The selected actual program leaf preserves all environment coherence
inside its local partition, including when the leaf has zero mass. -/
theorem local_pauli_trial_leaf_state (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E))
    (o : Bool × (Bool × S)) :
    ((observedLeaf 1 localPauliTrial (trialOutcomeEquiv o)).toTrace (trialInput φ)).state =
      trialBranchState φ o := by
  change ApplyGate (observedLeaf 1 localPauliTrial (trialOutcomeEquiv o)).operator
    (trialInput φ) = _
  rw [trial_leaf_operator, trialInput, applyGate_relabelGate, applyGate_tensorGate,
    trial_coin_branch, applyGate_mul]
  change relabelState trialRegEquiv
    (TensorState ((Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket o.1)
      (Collapse (fairPauliState o.1 φ) (trialDataEvent o.2.1 o.2.2))) = _
  funext i
  simp only [trialBranchState, relabelState, Function.comp_apply, TensorState,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem trial_leaf_fiber (o : Bool × (Bool × S)) :
    (Finset.univ.filter (fun i => (trialOutcomeEquiv (E := E)).symm i = o)) =
      {trialOutcomeEquiv o} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using
      congrArg (trialOutcomeEquiv (S := S) (E := E)) h
  · intro h
    rw [h]
    exact Equiv.symm_apply_apply _ _

theorem local_pauli_trial_instrument_branch (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E))
    (o : Bool × (Bool × S)) :
    localPauliTrialInstrument.branch o (outerProduct (trialInput φ)) =
      outerProduct (trialBranchState φ o) := by
  simp only [localPauliTrialInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen, LinearMap.sum_apply]
  rw [trial_leaf_fiber, Finset.sum_singleton, observedInstrument_branch_outerProduct,
    local_pauli_trial_leaf_state]

private theorem trial_measure_relabel {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (χ : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.MeasureProb (relabelState e χ) Finset.univ = Qatlib.Foundations.PureStateMath.MeasureProb χ Finset.univ := by
  simp only [Qatlib.Foundations.PureStateMath.MeasureProb, bornProb_relabelState]
  exact e.symm.sum_comp (fun i => BornProb χ i)

theorem local_pauli_trial_probability (φ : Qatlib.Foundations.PureStateMath.QState (TrialData S E)) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (o : Bool × (Bool × S)) :
    instrumentProb localPauliTrialInstrument (outerProduct (trialInput φ)) o =
      (localPauliLaw φ hφ).prob o := by
  rw [instrumentProb, local_pauli_trial_instrument_branch, trace_outerProduct]
  simp only [Complex.ofReal_re]
  change Qatlib.Foundations.PureStateMath.MeasureProb (trialBranchState φ o) Finset.univ = _
  rw [trialBranchState, trial_measure_relabel, measureProb_smul,
    ← Finset.univ_product_univ, measureProb_tensorState_prod,
    measureProb_univ (normalized_ket o.1), one_mul]
  have hc : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1/2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hm : Qatlib.Foundations.PureStateMath.MeasureProb (Collapse (fairPauliState o.1 φ)
      (trialDataEvent o.2.1 o.2.2)) Finset.univ =
      ∑ p : (Bool × S) × E,
        ‖Collapse (localMeasuredState o.1 φ)
          (({o.2} : Finset (Bool × S)) ×ˢ (Finset.univ : Finset E)) p‖ ^ 2 := by
    simp only [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, collapse_apply, trialDataEvent, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton, and_true,
      Prod.ext_iff, localMeasuredState, Fintype.sum_prod_type]
  rw [hc, hm, local_pauli_projector_mass φ hφ o.1 o.2.1 o.2.2]
  ring

end QuantumAlgorithmResearch.DenseHistory
