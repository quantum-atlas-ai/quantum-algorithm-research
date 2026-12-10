import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseData
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseOrbit
set_option backward.isDefEq.respectTransparency false
/-!
Accuracy of the actual matrix-free stored sparse-action integral producer.
The complete OLD u invariant is established first; the finite M*sigma bound
then proves the local old-vector norm bound required by the actual Step.
Only thereafter are the two finite-horizon numerical recurrences instantiated.
No caller iteration, solver-success, coefficient or original-integral law
is supplied. The references are the genuine exponential and integral orbit.

The stored v already accumulates signed local integrals. Its final error is
therefore transported directly, with NO additional final multiplication by T.
The actual output packet/array is the same SparseData.produce consumed by the
tail compiler. The positive-spin endpoint is the original full-H/Y0 integral
with error eps/16; the empty coefficient array is not the n=0 T*I branch.
No physical-readout eps/8, sampling, CPU/bit-cost or fixed-alphabet claim is
asserted. Actual local and complete verification are recorded with the source version.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAccuracy

open Matrix
open BoundaryMajoranaSparseGenerator (Input n realMatrix realSource fieldsReal bondsReal)
open BoundaryMajoranaODEParameters (smallTime)
open BoundaryMajoranaSparseBootstrap (steps precision sigma sigmaReal)
open BoundaryMajoranaSparseStep (State realU realV)
open BoundaryMajoranaDoublingStability (vectorNorm vectorNorm_add_le vectorNorm_sub_triangle
  vectorNorm_smul vectorNorm_nonneg)
open BoundaryMajoranaExactDoubling (evolution average)
open scoped Classical Matrix.Norms.L2Operator

variable {d : ℕ}

/-- Linearity of the actual normalized Bochner average, for arbitrary times. -/
theorem average_sub (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (u v : Fin d → ℝ) :
    average L t (u-v)=average L t u-average L t v := by
  unfold BoundaryMajoranaExactDoubling.average
  rw [← intervalIntegral.integral_sub
    (BoundaryMajoranaExactDoubling.orbit_intervalIntegrable L t u 0 1)
    (BoundaryMajoranaExactDoubling.orbit_intervalIntegrable L t v 0 1)]
  apply intervalIntegral.integral_congr
  intro s _
  exact Matrix.mulVec_sub (evolution L (s*t)) u v

theorem average_difference_norm (x : Input) (t : ℝ) (u v : Fin (2*n x) → ℝ) :
    vectorNorm (average (realMatrix x) t u-average (realMatrix x) t v) ≤ vectorNorm (u-v) := by
  rw [← average_sub]
  exact BoundaryMajoranaSparseFlowNorm.average_norm x t (u-v)

theorem evolution_difference_norm (x : Input) (t : ℝ) (u v : Fin (2*n x) → ℝ) :
    vectorNorm (evolution (realMatrix x) t*ᵥu-evolution (realMatrix x) t*ᵥv)=vectorNorm (u-v) := by
  rw [← Matrix.mulVec_sub]
  exact BoundaryMajoranaSparseFlowNorm.evolution_norm x t (u-v)

private theorem vectorNorm_le_sub_add (u v : Fin d → ℝ) :
    vectorNorm u ≤ vectorNorm (u-v)+vectorNorm v := by
  simpa only [sub_zero] using vectorNorm_sub_triangle u v 0

theorem one_u_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (U : Fin (2*n x) → ℝ)
    (hL : ‖(τ : ℝ) • realMatrix x‖ ≤ 1/2) (hu : vectorNorm (realU p old) ≤ 2) :
    vectorNorm (realU p (BoundaryMajoranaSparseStep.step x τ p old)-
      evolution (realMatrix x) (τ : ℝ)*ᵥU) ≤ vectorNorm (realU p old-U)+sigma (2*n x) p := by
  have hl := BoundaryMajoranaSparseStep.step_u_error x τ p old hL hu
  calc
    _ ≤ vectorNorm (realU p (BoundaryMajoranaSparseStep.step x τ p old)-
        evolution (realMatrix x) (τ : ℝ)*ᵥrealU p old)+
        vectorNorm (evolution (realMatrix x) (τ : ℝ)*ᵥrealU p old-
          evolution (realMatrix x) (τ : ℝ)*ᵥU) := vectorNorm_sub_triangle _ _ _
    _ ≤ ((((2*n x : ℕ) : ℝ)+1)/(2 : ℝ)^p+1/(2 : ℝ)^p)+
        vectorNorm (realU p old-U) := by
      rw [evolution_difference_norm]
      exact add_le_add hl le_rfl
    _ = vectorNorm (realU p old-U)+sigma (2*n x) p := by unfold sigma; ring

theorem one_v_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (U V : Fin (2*n x) → ℝ)
    (hL : ‖(τ : ℝ) • realMatrix x‖ ≤ 1/2) (hu : vectorNorm (realU p old) ≤ 2) :
    vectorNorm (realV p (BoundaryMajoranaSparseStep.step x τ p old)-
      (V+(τ : ℝ) • average (realMatrix x) (τ : ℝ) U)) ≤
        vectorNorm (realV p old-V)+|(τ : ℝ)| * vectorNorm (realU p old-U)+
          |(τ : ℝ)|/(2 : ℝ)^p+BoundaryMajoranaDoublingStability.rho (2*n x) p := by
  have hl := BoundaryMajoranaSparseStep.step_v_error x τ p old hL hu
  have he : (realV p old+(τ : ℝ) • average (realMatrix x) (τ : ℝ) (realU p old))-
      (V+(τ : ℝ) • average (realMatrix x) (τ : ℝ) U)=
      (realV p old-V)+(τ : ℝ) •
        (average (realMatrix x) (τ : ℝ) (realU p old)-average (realMatrix x) (τ : ℝ) U) := by
    rw [smul_sub]
    abel
  have ht : vectorNorm ((realV p old+(τ : ℝ) • average (realMatrix x) (τ : ℝ) (realU p old))-
      (V+(τ : ℝ) • average (realMatrix x) (τ : ℝ) U)) ≤
      vectorNorm (realV p old-V)+|(τ : ℝ)| * vectorNorm (realU p old-U) := by
    rw [he]
    exact (vectorNorm_add_le _ _).trans (add_le_add le_rfl (by
      rw [vectorNorm_smul]
      exact mul_le_mul_of_nonneg_left (average_difference_norm x (τ : ℝ) (realU p old) U)
        (abs_nonneg (τ : ℝ))))
  calc
    _ ≤ vectorNorm (realV p (BoundaryMajoranaSparseStep.step x τ p old)-
        (realV p old+(τ : ℝ) • average (realMatrix x) (τ : ℝ) (realU p old)))+
        vectorNorm ((realV p old+(τ : ℝ) • average (realMatrix x) (τ : ℝ) (realU p old))-
          (V+(τ : ℝ) • average (realMatrix x) (τ : ℝ) U)) := vectorNorm_sub_triangle _ _ _
    _ ≤ ((((2*n x : ℕ) : ℝ)+1)/(2 : ℝ)^p+|(τ : ℝ)|/(2 : ℝ)^p)+
        (vectorNorm (realV p old-V)+|(τ : ℝ)| * vectorNorm (realU p old-U)) := add_le_add hl ht
    _ = _ := by unfold BoundaryMajoranaDoublingStability.rho; ring

noncomputable def referenceU (x : Input) (T : ℚ) (j : ℕ) : Fin (2*n x) → ℝ :=
  BoundaryMajoranaSparseOrbit.exactU (realMatrix x) (smallTime x T : ℝ) (realSource x) j

noncomputable def referenceV (x : Input) (T : ℚ) (j : ℕ) : Fin (2*n x) → ℝ :=
  BoundaryMajoranaSparseOrbit.exactV (realMatrix x) (smallTime x T : ℝ) (realSource x) j

noncomputable def uError (x : Input) (T eps : ℚ) (j : ℕ) : ℝ :=
  vectorNorm (realU (precision x T eps)
    (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j)-referenceU x T j)

noncomputable def vError (x : Input) (T eps : ℚ) (j : ℕ) : ℝ :=
  vectorNorm (realV (precision x T eps)
    (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j)-referenceV x T j)

theorem referenceU_succ (x : Input) (T : ℚ) (j : ℕ) :
    referenceU x T (j+1)=evolution (realMatrix x) (smallTime x T : ℝ)*ᵥreferenceU x T j :=
  BoundaryMajoranaSparseOrbit.exactU_succ _ _ _ j

theorem referenceV_succ (x : Input) (T : ℚ) (j : ℕ) :
    referenceV x T (j+1)=referenceV x T j+(smallTime x T : ℝ) •
      average (realMatrix x) (smallTime x T : ℝ) (referenceU x T j) :=
  BoundaryMajoranaSparseOrbit.exactV_succ _ _ _ j

theorem uError_zero (x : Input) (T eps : ℚ) : uError x T eps 0=0 := by
  simp only [uError,BoundaryMajoranaSparseData.run,BoundaryMajoranaSparseData.seed_realU,
    referenceU,BoundaryMajoranaSparseOrbit.exactU_zero,sub_self,vectorNorm,WithLp.toLp_zero,norm_zero]

theorem vError_zero (x : Input) (T eps : ℚ) : vError x T eps 0=0 := by
  simp only [vError,BoundaryMajoranaSparseData.run,BoundaryMajoranaSparseData.seed_realV,
    referenceV,BoundaryMajoranaSparseOrbit.exactV_zero,sub_self,vectorNorm,WithLp.toLp_zero,norm_zero]

theorem referenceU_norm (x : Input) (T : ℚ) (hn : 0 < n x) (j : ℕ) :
    vectorNorm (referenceU x T j)=1 := by
  have hh := BoundaryMajoranaSparseFlowNorm.evolution_norm x
    (BoundaryMajoranaSparseOrbit.time (smallTime x T : ℝ) j) (realSource x)
  have hs := BoundaryMajoranaSparseFlowNorm.source_norm x hn
  exact hh.trans hs

theorem old_u_norm_le_two (x : Input) (T eps : ℚ) (hn : 0 < n x) (j : ℕ)
    (he : uError x T eps j ≤ 1) :
    vectorNorm (realU (precision x T eps)
      (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j)) ≤ 2 := by
  have hh := vectorNorm_le_sub_add
    (realU (precision x T eps) (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j))
    (referenceU x T j)
  rw [referenceU_norm x T hn j] at hh
  change _ ≤ uError x T eps j+1 at hh
  linarith

theorem uError_step (x : Input) (T eps : ℚ) (j : ℕ)
    (hu : vectorNorm (realU (precision x T eps)
      (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j)) ≤ 2) :
    uError x T eps (j+1) ≤ uError x T eps j+sigmaReal x T eps := by
  unfold uError
  rw [BoundaryMajoranaSparseData.run,referenceU_succ]
  exact one_u_error x (smallTime x T) (precision x T eps) _ _
    (BoundaryMajoranaSparseBootstrap.small_step_norm x T) hu

theorem vError_step (x : Input) (T eps : ℚ) (j : ℕ)
    (hu : vectorNorm (realU (precision x T eps)
      (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j)) ≤ 2) :
    vError x T eps (j+1) ≤ vError x T eps j+
      |(smallTime x T : ℝ)| * uError x T eps j+|(smallTime x T : ℝ)|/(2 : ℝ)^(precision x T eps)+
      BoundaryMajoranaDoublingStability.rho (2*n x) (precision x T eps) := by
  unfold vError
  rw [BoundaryMajoranaSparseData.run,referenceV_succ]
  exact one_v_error x (smallTime x T) (precision x T eps) _ _ _
    (BoundaryMajoranaSparseBootstrap.small_step_norm x T) hu

private theorem linear_budget (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (j : ℕ) (hj : j ≤ steps x T) : (j : ℝ)*sigmaReal x T eps ≤ 1/16 := by
  have hjR : (j : ℝ) ≤ (steps x T : ℝ) := by exact_mod_cast hj
  exact (mul_le_mul_of_nonneg_right hjR (BoundaryMajoranaSparseBootstrap.sigma_nonneg _ _)).trans
    (BoundaryMajoranaSparseBootstrap.sigmaReal_budget x T eps heps)

/-- Actual OLD u error invariant first: it discharges the local norm bound
without assuming a successful recurrence at unbounded time indices. -/
theorem actual_u_bounds (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    ∀ j, j ≤ steps x T → uError x T eps j ≤ (j : ℝ)*sigmaReal x T eps := by
  intro j
  induction j with
  | zero => intro _; rw [uError_zero]; simp
  | succ j ih =>
    intro hj
    have hjM : j ≤ steps x T := by omega
    have he := ih hjM
    have hone : uError x T eps j ≤ 1 := he.trans
      ((linear_budget x T eps heps j hjM).trans (by norm_num))
    have hu := old_u_norm_le_two x T eps hn j hone
    calc
      _ ≤ uError x T eps j+sigmaReal x T eps := uError_step x T eps j hu
      _ ≤ (j : ℝ)*sigmaReal x T eps+sigmaReal x T eps :=
        add_le_add he le_rfl
      _ = ((j+1 : ℕ) : ℝ)*sigmaReal x T eps := by push_cast; ring

/-- Both finite-horizon numerical inequalities follow from the actual step
and the preceding actual OLD-u invariant, rather than being caller laws. -/
theorem actual_recurrences (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    (∀ j, j < steps x T → uError x T eps (j+1) ≤ uError x T eps j+sigmaReal x T eps) ∧
    (∀ j, j < steps x T → vError x T eps (j+1) ≤ vError x T eps j+
      |(smallTime x T : ℝ)| * uError x T eps j+|(smallTime x T : ℝ)|/(2 : ℝ)^(precision x T eps)+
      BoundaryMajoranaDoublingStability.rho (2*n x) (precision x T eps)) := by
  have hu (j : ℕ) (hj : j < steps x T) : vectorNorm (realU (precision x T eps)
      (BoundaryMajoranaSparseData.run x (smallTime x T) (precision x T eps) j)) ≤ 2 := by
    have he := actual_u_bounds x T eps heps hn j (le_of_lt hj)
    exact old_u_norm_le_two x T eps hn j (he.trans
      ((linear_budget x T eps heps j (le_of_lt hj)).trans (by norm_num)))
  exact ⟨fun j hj => uError_step x T eps j (hu j hj),
    fun j hj => vError_step x T eps j (hu j hj)⟩

theorem endpoint_time (x : Input) (T : ℚ) :
    BoundaryMajoranaSparseOrbit.time (smallTime x T : ℝ) (steps x T)=(T : ℝ) := by
  exact (mul_comm _ _).trans (BoundaryMajoranaSparseBootstrap.time_steps x T)

/-- Same actual stored Packet, with every local error premise discharged.
Its v already contains the integral, so there is no extra final time factor. -/
theorem state_error (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    vectorNorm (realU (precision x T eps) (BoundaryMajoranaSparseData.produce x T eps).state-
      evolution (realMatrix x) (T : ℝ)*ᵥrealSource x) ≤ 1/16 ∧
    vectorNorm (realV (precision x T eps) (BoundaryMajoranaSparseData.produce x T eps).state-
      (T : ℝ) • average (realMatrix x) (T : ℝ) (realSource x)) ≤ (eps : ℝ)/16 := by
  obtain ⟨hu,hv⟩ := actual_recurrences x T eps heps hn
  have hh := BoundaryMajoranaSparseBootstrap.parameter_recurrence_budget x T eps heps
    (uError x T eps) (vError x T eps) (uError_zero x T eps) (vError_zero x T eps) hu hv
  simpa only [uError,vError,BoundaryMajoranaSparseData.produce_state,referenceU,referenceV,
    BoundaryMajoranaSparseOrbit.exactU,BoundaryMajoranaSparseOrbit.exactV,endpoint_time] using hh

theorem coefficient_integral_error (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    ‖(WithLp.toLp 2
      (BoundaryMajoranaArrayNorm.arrayCoefficients (BoundaryMajoranaSparseData.tailInput x T eps)-
        BoundaryMajoranaIntegral.integratedCoefficients (n x) (fieldsReal x) (bondsReal x)
          (BoundaryMajoranaIntegral.boundarySeed (n x) hn) (T : ℝ)) :
        EuclideanSpace ℝ (BoundaryMajoranaAlgebra.MajoranaIndex (n x)))‖ ≤ (eps : ℝ)/16 := by
  let v := realV (precision x T eps) (BoundaryMajoranaSparseData.produce x T eps).state
  let a := (T : ℝ) • average (realMatrix x) (T : ℝ) (realSource x)
  have hv : vectorNorm (v-a) ≤ (eps : ℝ)/16 := (state_error x T eps heps hn).2
  have hcoeff :
      BoundaryMajoranaArrayNorm.arrayCoefficients (BoundaryMajoranaSparseData.tailInput x T eps)-
        BoundaryMajoranaSparseFlowNorm.read x a=BoundaryMajoranaSparseFlowNorm.read x (v-a) := by
    rw [BoundaryMajoranaSparseData.tailInput_coefficients,BoundaryMajoranaSparseData.produce_bits]
    rfl
  rw [← BoundaryMajoranaSparseFlowNorm.source_time_mul_average x hn (T : ℝ)]
  change ‖(WithLp.toLp 2
    (BoundaryMajoranaArrayNorm.arrayCoefficients (BoundaryMajoranaSparseData.tailInput x T eps)-
      BoundaryMajoranaSparseFlowNorm.read x a) :
        EuclideanSpace ℝ (BoundaryMajoranaAlgebra.MajoranaIndex (n x)))‖ ≤ _
  rw [hcoeff,BoundaryMajoranaSparseFlowNorm.read_norm]
  exact hv

/-- Original full-chain Hamiltonian and original boundary Y, from the actual
finite sparse packet and with no caller coefficient or accuracy certificate. -/
theorem observable_integral_error (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    ‖BoundaryMajoranaLinear.observable
        (BoundaryMajoranaArrayNorm.arrayCoefficients (BoundaryMajoranaSparseData.tailInput x T eps))-
      (FilteredEvolution.hamiltonianDynamics
        (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
        (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).timeIntegral
          (T : ℝ) (PaidLocalY.localTarget (n x))‖ ≤ (eps : ℝ)/16 := by
  rw [BoundaryMajoranaIntegral.boundary_timeIntegral (n x) hn (fieldsReal x) (bondsReal x) (T : ℝ),
    BoundaryMajoranaLinear.observable_sub,BoundaryMajoranaLinear.observable_norm_euclidean]
  exact coefficient_integral_error x T eps heps hn

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAccuracy
