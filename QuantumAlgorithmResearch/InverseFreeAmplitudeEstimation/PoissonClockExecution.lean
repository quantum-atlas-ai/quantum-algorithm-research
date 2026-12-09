import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSpectralSource
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTableBasis
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedEnvironmentStatistics
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.Amplification

/-! # Actual selected clock and fixed-table execution

The selector is controlled coherently by the visible basis, and `none` is a
fixed reference coordinate. All environment data are produced together from
the literal clock's spectral decomposition. No degree or depth restriction is
needed for this exact finite representation; small-defect bounds are separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

noncomputable def poissonSelectorAction {m n : ℕ} (C : Operator m)
    (select : Option (Fin n)) : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  match select with
  | none => 1
  | some j => FactorGate j C

noncomputable def poissonSelectedClock {d m n : ℕ}
    (select : Fin d → Option (Fin n)) (C : Operator m) :
    Matrix (Fin d × (Fin n → Fin m)) (Fin d × (Fin n → Fin m)) ℂ :=
  fun x y => if x.1 = y.1 then poissonSelectorAction C (select x.1) x.2 y.2 else 0

noncomputable def poissonSelectedPhase {d m n : ℕ}
    (select : Fin d → Option (Fin n)) (z : Fin m → ℂ) (omega : Fin n → Fin m) :
    Operator d := Matrix.diagonal (fun i => match select i with
      | none => 1
      | some j => z (omega j))

/-- Every fixed hidden phase table is a physical visible oracle. -/
theorem poisson_selected_phase_unitary {d m n : ℕ}
    (select : Fin d → Option (Fin n)) (z : Fin m → ℂ)
    (hz : ∀ j, ‖z j‖=1) (omega : Fin n → Fin m) :
    poissonSelectedPhase select z omega ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hu (i : Fin d) :
      star (match select i with | none => 1 | some j => z (omega j)) *
      (match select i with | none => 1 | some j => z (omega j)) = (1 : ℂ) := by
    cases h : select i with
    | none => simp
    | some k =>
      simp only
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
      norm_num
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [poissonSelectedPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Complex.star_def] at hu
  simp [Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply, hu]

/-- Coherent selection of a literal unitary clock is a physical joint oracle. -/
theorem poisson_selected_clock_unitary {d m n : ℕ}
    (select : Fin d → Option (Fin n)) (C : Operator m)
    (hC : C ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    poissonSelectedClock select C ∈ Matrix.unitaryGroup (Fin d × (Fin n → Fin m)) ℂ := by
  have ha (i : Fin d) : poissonSelectorAction C (select i) ∈
      Matrix.unitaryGroup (Fin n → Fin m) ℂ := by
    cases h : select i with
    | none => exact Submonoid.one_mem _
    | some k => exact factorGate_unitary k hC
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  by_cases hij : i=j
  · subst j
    have h : (poissonSelectorAction C (select i)).conjTranspose *
        poissonSelectorAction C (select i) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (ha i)
    have he := congrArg (fun M => M a b) h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, poissonSelectedClock,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, ite_mul, mul_ite] using he
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, poissonSelectedClock,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, hij, Ne.symm hij, ite_mul, mul_ite]

private theorem selected_phase_block_diagonal {d m n : ℕ}
    (select : Fin d → Option (Fin n)) (z : Fin m → ℂ) :
    hiddenTableOracle (poissonSelectedPhase select z) =
      Matrix.diagonal (fun x : Fin d × (Fin n → Fin m) => match select x.1 with
        | none => 1
        | some j => z (x.2 j)) := by
  ext x y
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  by_cases hij : i=j <;> by_cases hab : a=b <;>
    simp [hiddenTableOracle, poissonSelectedPhase, Matrix.diagonal_apply,
      Prod.mk.injEq, hij, hab]

/-- The actual selected oracle, not an assumed correctness certificate, intertwines. -/
theorem poisson_selected_clock_intertwining {d m n : ℕ}
    (select : Fin d → Option (Fin n)) (C W : Operator m) (z : Fin m → ℂ)
    (hCW : C * W = W * Matrix.diagonal z) :
    poissonSelectedClock select C * TensorGate (1 : Operator d) (poissonTableBasis n W) =
      TensorGate (1 : Operator d) (poissonTableBasis n W) *
        hiddenTableOracle (poissonSelectedPhase select z) := by
  rw [selected_phase_block_diagonal]
  ext x y
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  have hleft :
      (poissonSelectedClock select C *
        TensorGate (1 : Operator d) (poissonTableBasis n W)) (i,a) (j,b) =
      if i=j then (poissonSelectorAction C (select i) * poissonTableBasis n W) a b else 0 := by
    simp [Matrix.mul_apply, poissonSelectedClock, TensorGate, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
  rw [hleft, Matrix.mul_diagonal]
  by_cases hij : i=j
  · subst j
    simp only [if_pos rfl, tensorGate_apply, Matrix.one_apply_eq, one_mul]
    cases hsel : select i with
    | none => simp [hsel, poissonSelectorAction]
    | some k =>
      have h := congrArg (fun M => M a b) (poisson_table_factor_intertwining n C W z hCW k)
      simpa only [hsel, poissonSelectorAction, Matrix.mul_diagonal, ite_true] using h
  · simp [hij, tensorGate_apply, Matrix.one_apply]

/-- The tensor initial amplitudes realize the very same once-sampled table law. -/
theorem poisson_table_source_weights {m : ℕ} (n : ℕ)
    (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) (p : FinDist (Fin m))
    (hp : ∀ j, p.prob j=Complex.normSq (gamma j)) (omega : Fin n → Fin m) :
    BornProb (poissonTableState n gamma) omega = p.probOf omega := by
  simp only [BornProb, poissonTableState, piTensorState_apply, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf]
  rw [Complex.norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => by rw [hp, Complex.normSq_eq_norm_sq]

/-- The same jointly produced source serves every visible tree and every depth. -/
theorem poisson_spectral_execution_source (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (W : Operator (N+2)) (z : Fin (N+2) → ℂ)
      (gamma : Qatlib.Foundations.PureStateMath.QState (Fin (N+2))) (p : FinDist (Fin (N+2))),
      W ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ ∧
      (∀ j, ‖z j‖=1) ∧ (∀ j, gamma j=star (W 0 j)) ∧
      (∀ j, p.prob j=Complex.normSq (gamma j)) ∧ Qatlib.Foundations.PureStateMath.Normalized gamma ∧
      W *ᵥ gamma=Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2)) ∧
      poissonClock N s * W=W * Matrix.diagonal z ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j:ℂ)*star (z j^a)*z j^b)=(s:ℂ)^(a-b+(b-a))) ∧
      (∀ (n : ℕ) (omega : Fin n → Fin (N+2)),
        BornProb (poissonTableState n gamma) omega=p.probOf omega) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)),
        observedTraces (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) =
        (observedTraces (hiddenTableOracle (poissonSelectedPhase select z))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (poissonTableState n gamma))).map
          (environmentTrace (poissonTableBasis n W)) ∧
        expectedObservedQueries (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) =
        expectedObservedQueries (hiddenTableOracle (poissonSelectedPhase select z))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (poissonTableState n gamma)) := by
  obtain ⟨W,z,gamma,p,hW,hz,hgamma,hp,hnorm,hprep,hCW,hm⟩ :=
    poisson_joint_spectral_source N s hs
  refine ⟨W,z,gamma,p,hW,hz,hgamma,hp,hnorm,hprep,hCW,hm,(fun n omega => poisson_table_source_weights n gamma p hp omega),?_⟩
  intro n d select P psi
  have htab : ApplyGate (poissonTableBasis n W) (poissonTableState n gamma) =
      Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))) := by
    rw [poisson_table_basis_state]
    change PiTensorState (fun _ : Fin n => W *ᵥ gamma) = _
    rw [hprep]
    exact piTensorState_const_ket 0
  have hstart : ApplyGate (TensorGate (1 : Operator d) (poissonTableBasis n W))
      (TensorState psi (poissonTableState n gamma)) =
      TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))) := by
    rw [applyGate_tensorGate, applyGate_one, htab]
  have h := observed_environment_intertwining (poissonTableBasis n W)
    (poissonSelectedClock select (poissonClock N s))
    (hiddenTableOracle (poissonSelectedPhase select z))
    (poisson_selected_clock_intertwining select _ W z hCW) P
    (TensorState psi (poissonTableState n gamma))
  refine ⟨?_, ?_⟩
  · rwa [hstart] at h
  · have hc := observed_environment_expected_queries_general (poissonTableBasis n W)
      (poisson_table_basis_unitary n W hW)
      (poissonSelectedClock select (poissonClock N s))
      (hiddenTableOracle (poissonSelectedPhase select z))
      (poisson_selected_clock_intertwining select _ W z hCW) P
      (TensorState psi (poissonTableState n gamma))
    rwa [hstart] at hc
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
