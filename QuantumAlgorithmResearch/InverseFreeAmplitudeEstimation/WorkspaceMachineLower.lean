import Qatlib.Concepts.AdversaryBounds.AdvDuality.WorkspaceMachine
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentCircuitObservedSimulation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FinitePoissonSeedChallenge
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentTwoPointConfidence
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeLowerProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockModel
import Mathlib.Algebra.Order.Floor.Semiring
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual growing-workspace infinite expected lower bounds
A finite prefix is physically compiled before finite mixed simulation. Its common
ambient workspace depends on the known trees, never on the actual unknown oracle.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator

/-- Compile actual dynamic prefixes, including seed-dependent initial widths,
into one physical observed family. The decoder and all witnesses precede U. -/
theorem workspace_machine_finite_observed {d r : ℕ} {C : ℕ → Type*}
    (k : Fin r → ℕ) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (T : ℕ)
    (c : (j : Fin r) → C (k j)) (sigma : (j : Fin r) → Operator (d*k j))
    (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (tau : Fin r → Operator (d*l)) (out : Fin r → List (ℕ×ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧ (∀ j, IsDensityOperator (tau j)) ∧
      ∀ U : Operator d,
        (∀ j a epsilon, workspaceMachineHaltMass (M j) U T (c j) (sigma j)
          (fun l e z rec => decide (|decode j l e z rec-a| ≤ epsilon)) ≤
          mixedObservedEventMass (amplitudeOracleLift l U) (R j) (tau j)
            (fun _ rec => decide (|out j rec-a| ≤ epsilon))) ∧
        (∀ j, mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j) =
          workspaceMachineExpectedQueries (M j) U T (c j) (sigma j)) := by
  let P := fun j => unrollWorkspaceMachine (M j) T (c j)
  let K := (Finset.univ.sup fun j : Fin r => workspaceCapacity (P j))+1
  have hfit (j : Fin r) : workspaceFits K (P j) :=
    workspaceFits_of_capacity_le (P j) K
      ((Finset.le_sup (f := fun j : Fin r => workspaceCapacity (P j))
        (Finset.mem_univ j)).trans (Nat.le_succ _))
  let Q := fun j => compileWorkspaceCircuit K (P j) (hfit j)
  let rho := fun j => conjBranch (workspaceEmbedding (d := d)
    (workspaceFits_input_le (P j) (hfit j))) (sigma j)
  let report := fun j rec => workspaceMachineDecode (M j) T (c j) (decode j)
    (restoreWorkspaceRecord (P j) rec)
  have hQ : ∀ j, instrumentCircuitWellFormed (Q j) := fun j =>
    compileWorkspaceCircuit_wellFormed K (P j) (hfit j)
      (unrollWorkspaceMachine_wellFormed (M j) (hM j) T (c j))
  have hrho : ∀ j, IsDensityOperator (rho j) := fun j =>
    workspaceEmbedding_density _ (sigma j) (hsigma j)
  obtain ⟨l,R,tau,out,hR,htau,hsim⟩ :=
    instrument_circuit_observed_simulation K Q hQ rho hrho report
  refine ⟨l,R,tau,out,hR,htau,fun U => ⟨?_,?_⟩⟩
  · intro j a epsilon
    rw [(hsim U).1 j a epsilon]
    apply (workspaceMachineHaltMass_le_unroll_scalar (M j) U T (c j) (sigma j)
      (hsigma j).1 (decode j) a epsilon).trans_eq
    have h := workspaceCircuit_compile_statistic U K (P j) (hfit j) (sigma j)
      (fun _ rec => if |workspaceMachineDecode (M j) T (c j) (decode j) rec-a| ≤ epsilon then 1 else 0)
    symm
    simpa only [instrumentCircuitEventMass, Q, rho, report, forwardWorkspaceOracle,
      amplitudeOracleLift, mul_ite, mul_one, mul_zero,
      decide_eq_true_eq] using h
  · intro j
    rw [(hsim U).2 j]
    exact (workspaceCircuit_compile_expected U K (P j) (hfit j) (sigma j)).trans
      (unrollWorkspaceMachine_expected (M j) U T (c j) (sigma j))

/-- Actual infinite growing-workspace queries satisfy the conditional Poisson
bound, without a global finite quantum-space bound or AST premise. -/
theorem workspace_machine_expected_poisson_lower {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e b rec => decide (|decode j l e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    (2*(5/8:ℝ)*(23/24)-1)^2/(96*rho^2) ≤ Q := by
  let N := Nat.floor (24*Q)
  have hfloor : (N:ℝ) ≤ 24*Q := Nat.floor_le (by positivity)
  have hnext : 24*Q < (N:ℝ)+1 := Nat.lt_floor_add_one (24*Q)
  have hloss : Q/((N+1:ℕ):ℝ) < (1/24:ℝ) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < ((N+1:ℕ):ℝ))).2
    push_cast
    linarith
  let confidence : ℝ := 5/8
  let threshold : ℝ := confidence + Q/((N+1:ℕ):ℝ)
  have hthreshold0 : 0 ≤ threshold := by dsimp [threshold, confidence]; positivity
  have hthreshold : threshold < (2/3:ℝ) := by dsimp [threshold, confidence]; linarith
  obtain ⟨U,good,hU,hpromise,hhard⟩ := exists_finite_poisson_seed_challenge
    Pi hPi h0 h1 N alpha beta epsilon rho ha hab hb he hr hr1 hsep hwidth hsize v hv
  let J := {i : Bool × (Fin (d-Matrix.rank Pi) → Fin (N+2)) // good i}
  let O : J → Operator d := fun i => U i.val
  let E := fun (i : J) j l e b rec =>
    decide (|decode j l e b rec-poissonBlockAmplitude Pi v (U i.val)| ≤ epsilon)
  have hthresholds (i : J) : ENNReal.ofReal threshold <
      workspaceMachineSeedInfiniteHaltMass p M (O i) k c sigma (E i) := by
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2/3)).2 hthreshold)
    exact hsuccess (U i.val) (hU i.val) (hpromise i.val i.property).1
      (hpromise i.val i.property).2
  obtain ⟨T,hT⟩ := workspaceMachineSeedHaltMass_finite_approx p M O k c sigma
    (fun j => (hsigma j).1) E (fun _ => ENNReal.ofReal threshold) hthresholds
  obtain ⟨l,R,tau,out,hR,htau,hsim⟩ :=
    workspace_machine_finite_observed k M hM T c sigma hsigma decode
  have haccuracy : ∀ i, good i → threshold ≤ ∑ j, p.prob j *
      mixedObservedEventMass (amplitudeOracleLift l (U i)) (R j) (tau j)
        (fun _ rec => decide (|out j rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) := by
    intro i hi
    have ht := hT (⟨i,hi⟩ : J)
    have htReal : threshold < workspaceMachineSeedHaltMass p M (U i) T k c sigma
        (fun j l e b rec => decide (|decode j l e b rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hthreshold0).mp ht
    apply htReal.le.trans
    unfold workspaceMachineSeedHaltMass
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((hsim (U i)).1 j (poissonBlockAmplitude Pi v (U i)) epsilon) (p.nonneg j)
  have hcost : ∀ i, good i → (∑ j, p.prob j *
      mixedExpectedQueries (amplitudeOracleLift l (U i)) (R j) (tau j)) ≤ Q := by
    intro i hi
    have hprefix := (workspaceMachineSeedExpectedQueries_le_infinite p M (U i) T k c sigma
      (fun j => (hsigma j).1)).trans
      (hQ (U i) (hU i) (hpromise i hi).1 (hpromise i hi).2)
    have hpReal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hprefix
    rw [ENNReal.toReal_ofReal hQ0] at hpReal
    have heq : (∑ j, p.prob j * mixedExpectedQueries
        (amplitudeOracleLift l (U i)) (R j) (tau j)) =
        workspaceMachineSeedExpectedQueries p M (U i) T k c sigma := by
      unfold workspaceMachineSeedExpectedQueries
      apply Finset.sum_congr rfl
      intro j _
      rw [(hsim (U i)).2 j]
    rw [heq]
    exact hpReal
  have hlower := hhard l r p R hR tau htau out confidence Q
    (by norm_num [confidence]) (by norm_num [confidence]) haccuracy hcost
  have hbound : (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) ≤ 24*Q :=
    hlower.trans hfloor
  calc
    _ = ((2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2))/24 := by ring
    _ ≤ Q := (div_le_iff₀ (by norm_num : (0:ℝ) < 24)).2 (by nlinarith only [hbound])

private theorem workspace_pair_finite_observed {d r : ℕ} {C : ℕ → Type*}
    (k : Fin r → ℕ) (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ)
    (U V : Operator d) (a b epsilon Q confidence : ℝ) (hQ0 : 0 ≤ Q)
    (hc0 : 0 ≤ confidence) (hc : confidence < 2/3)
    (hsuccess : ∀ s : Bool, ENNReal.ofReal (2/3:ℝ) ≤
      workspaceMachineSeedInfiniteHaltMass p M (if s then V else U) k c sigma (fun j l e z rec => decide (|decode j l e z rec-(if s then b else a)| ≤ epsilon)))
    (hQ : ∀ s : Bool, workspaceMachineSeedInfiniteExpectedQueries p M (if s then V else U) k c sigma ≤ ENNReal.ofReal Q) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (tau : Fin r → Operator (d*l)) (out : Fin r → List (ℕ×ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧ (∀ j, IsDensityOperator (tau j)) ∧
      (∀ s : Bool, confidence ≤ ∑ j, p.prob j * mixedObservedEventMass
        (amplitudeOracleLift l (if s then V else U)) (R j) (tau j)
        (fun _ rec => decide (|out j rec-(if s then b else a)| ≤ epsilon))) ∧
      (∀ s : Bool, (∑ j, p.prob j * mixedExpectedQueries
        (amplitudeOracleLift l (if s then V else U)) (R j) (tau j)) ≤ Q) := by
  let O := fun s : Bool => if s then V else U
  let E := fun (s : Bool) j l e z rec => decide (|decode j l e z rec-(if s then b else a)| ≤ epsilon)
  have hthreshold (s : Bool) : ENNReal.ofReal confidence <
      workspaceMachineSeedInfiniteHaltMass p M (O s) k c sigma (E s) :=
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2/3)).2 hc).trans_le (hsuccess s)
  obtain ⟨T,hT⟩ := workspaceMachineSeedHaltMass_finite_approx p M O k c sigma
    (fun j => (hsigma j).1) E (fun _ => ENNReal.ofReal confidence) hthreshold
  obtain ⟨l,R,tau,out,hR,htau,hsim⟩ :=
    workspace_machine_finite_observed k M hM T c sigma hsigma decode
  refine ⟨l,R,tau,out,hR,htau,?_,?_⟩
  · intro s
    have htReal : confidence < workspaceMachineSeedHaltMass p M (O s) T k c sigma (E s) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp (hT s)
    apply htReal.le.trans
    unfold workspaceMachineSeedHaltMass
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((hsim (if s then V else U)).1 j (if s then b else a) epsilon) (p.nonneg j)
  · intro s
    have hprefix := (workspaceMachineSeedExpectedQueries_le_infinite p M
      (O s) T k c sigma (fun j => (hsigma j).1)).trans (hQ s)
    have hpReal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hprefix
    rw [ENNReal.toReal_ofReal hQ0] at hpReal
    have heq : (∑ j, p.prob j * mixedExpectedQueries
        (amplitudeOracleLift l (if s then V else U)) (R j) (tau j)) =
        workspaceMachineSeedExpectedQueries p M (O s) T k c sigma := by
      unfold workspaceMachineSeedExpectedQueries
      apply Finset.sum_congr rfl
      intro j _
      rw [(hsim (if s then V else U)).2 j]
    rw [heq]
    exact hpReal

/-- A real separated oracle pair forces the full expected discrimination gap
on the actual infinite executions, with no bound on their quantum-space growth. -/
theorem workspace_machine_two_point_expected_lower {d r : ℕ} {C : ℕ → Type*}
    (k : Fin r → ℕ) (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ)
    (U V : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (a b epsilon Q : ℝ) (hsep : 2*epsilon < b-a) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ s : Bool, ENNReal.ofReal (2/3:ℝ) ≤
      workspaceMachineSeedInfiniteHaltMass p M (if s then V else U) k c sigma (fun j l e z rec => decide (|decode j l e z rec-(if s then b else a)| ≤ epsilon)))
    (hQ : ∀ s : Bool, workspaceMachineSeedInfiniteExpectedQueries p M (if s then V else U) k c sigma ≤ ENNReal.ofReal Q) :
    (1/3:ℝ) ≤ ‖U-V‖*Q := by
  by_contra hbad
  have hlt : ‖U-V‖*Q < (1/3:ℝ) := lt_of_not_ge hbad
  let confidence := (7/12:ℝ) + ‖U-V‖*Q/4
  have hc0 : 0 ≤ confidence := by dsimp [confidence]; positivity
  have hc : confidence < (2/3:ℝ) := by dsimp [confidence]; linarith
  obtain ⟨l,R,tau,out,hR,htau,haccuracy,hcost⟩ := workspace_pair_finite_observed
    k p M hM c sigma hsigma decode U V a b epsilon Q confidence hQ0 hc0 hc hsuccess hQ
  have hgap := seed_dependent_two_point_confidence_lower p R hR
    (amplitudeOracleLift l U) (amplitudeOracleLift l V)
    (amplitude_oracle_lift_unitary l U hU) (amplitude_oracle_lift_unitary l V hV)
    tau htau out a b epsilon confidence hsep
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using haccuracy false)
    (by simpa only [↓reduceIte] using haccuracy true)
  have hnonneg : 0 ≤ ∑ j, p.prob j *
      mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (p.nonneg j)
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_expected_queries_nonneg _ (R j) (tau j) (htau j).1)
  have hcostU : (∑ j, p.prob j *
      mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j)) ≤ Q := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hcost false
  have hbound := hgap.trans (mul_le_mul (amplitude_oracle_lift_distance l U V)
    hcostU hnonneg (norm_nonneg _))
  dsimp [confidence] at hbound
  linarith

private theorem workspace_block_amplitude_local {d : ℕ}
    (Pi U : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

/-- Original nontrivial projectors of every rank obey inverse-precision and
positive expected native query bounds; no nullity-size premise is supplied. -/
theorem workspace_machine_expected_precision_lower {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon)) (1/6:ℝ) ≤ Q := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hdist⟩ :=
    amplitude_original_hard_pair Pi v ⟨0,hd⟩ hPi h0 h1 hv alpha beta epsilon ha hab hb he hew
  have hsep : 2*epsilon < localBaseAmplitude Pi V v-localBaseAmplitude Pi U v := by
    rw [hgap]; linarith
  have hpU : alpha ≤ poissonBlockAmplitude Pi v U ∧ poissonBlockAmplitude Pi v U ≤ beta := by
    simpa only [workspace_block_amplitude_local] using And.intro hlU huU
  have hpV : alpha ≤ poissonBlockAmplitude Pi v V ∧ poissonBlockAmplitude Pi v V ≤ beta := by
    simpa only [workspace_block_amplitude_local] using And.intro hlV huV
  have ht := workspace_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    U V hU hV (localBaseAmplitude Pi U v) (localBaseAmplitude Pi V v) epsilon Q hsep hQ0
    (by intro s; cases s with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte, workspace_block_amplitude_local] using
            hsuccess U hU hpU.1 hpU.2
        | true => simpa only [↓reduceIte, workspace_block_amplitude_local] using
            hsuccess V hV hpV.1 hpV.2)
    (by intro s; cases s with
        | false => exact hQ U hU hpU.1 hpU.2
        | true => exact hQ V hV hpV.1 hpV.2)
  apply max_le
  · have hbound := ht.trans (mul_le_mul_of_nonneg_right hdist hQ0)
    have hmult : (1/3:ℝ) ≤ Q*(4*epsilon)/(1-beta) := by
      calc
        _ ≤ (4*epsilon/(1-beta))*Q := hbound
        _ = _ := by ring
    have hc := (le_div_iff₀ (by linarith : 0 < 1-beta)).mp hmult
    apply (div_le_iff₀ (by positivity : 0 < 12*epsilon)).mpr
    nlinarith
  · have hnorm : ‖U-V‖ ≤ 2 := (norm_sub_le _ _).trans (by
      have hUn := l2_norm_unitary_le_one hU
      have hVn := l2_norm_unitary_le_one hV
      linarith)
    have hbound := ht.trans (mul_le_mul_of_nonneg_right hnorm hQ0)
    linarith


end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
