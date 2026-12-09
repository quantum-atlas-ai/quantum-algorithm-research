import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseGenerator
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlowNorm
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaExactDoubling
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Reindex
set_option backward.isDefEq.respectTransparency false
/-!
The actual rational sparse-generator table has an exactly isometric real
coefficient evolution. Its complete interleaved reindex is the original
full-H coefficientGenerator, and the exponential is transported through the
actual reindex algebra equivalence. No orthogonality/isometry law is supplied
by a numerical caller.

The true normalized average is bounded in Euclidean norm, by first commuting
its Bochner integral through the actual Pi-to-WithLp continuous linear map.
The signed-time integral/source identities below concern exact analytic
objects. They do not prove numerical initialization, rounded iteration,
bootstrap, finite precision selection, bit cost or a quantum implementation.
Zero-dimensional coefficient spaces are included in the norm bounds, without
asserting norm(I)=1 there. The original n=0 boundary Y=I remains a separate
scalar-integral branch; only n>0 has the actual b0/e1 source consumer.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseFlowNorm

open Matrix
open MeasureTheory hiding average
open BoundaryMajoranaAlgebra BoundaryMajoranaSparseGenerator BoundaryMajoranaExactDoubling
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

/-- All 2n coefficients are read, using the actual interleaved equivalence. -/
def read (x : Input) (u : Fin (2*n x) → ℝ) : MajoranaIndex (n x) → ℝ :=
  fun a => u (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) a)

theorem read_norm (x : Input) (u : Fin (2*n x) → ℝ) :
    ‖(WithLp.toLp 2 (read x u) : EuclideanSpace ℝ (MajoranaIndex (n x)))‖=
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2*n x)))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).sum_comp (fun i => u i^2)

private theorem reindex_exp {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℝ) :
    Matrix.reindex e e (NormedSpace.exp A)=NormedSpace.exp (Matrix.reindex e e A) := by
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ e)
    (Matrix.reindexAlgEquiv ℝ ℝ e).toLinearMap.continuous_of_finiteDimensional A

/-- Full matrix exponential, not only its source column or a small-time law. -/
theorem evolution_reindex (x : Input) (t : ℝ) :
    Matrix.reindex (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm
      (evolution (realMatrix x) t)=
      NormedSpace.exp (t • BoundaryMajoranaFlow.coefficientGenerator (n x)
        (fieldsReal x) (bondsReal x)) := by
  unfold evolution
  rw [reindex_exp]
  have hs : Matrix.reindex (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm (t • realMatrix x)=
      t • Matrix.reindex (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm
        (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm (realMatrix x) := rfl
  rw [hs,realMatrix_reindex]

theorem read_evolution (x : Input) (t : ℝ) (u : Fin (2*n x) → ℝ) :
    read x (evolution (realMatrix x) t*ᵥu)=
      BoundaryMajoranaFlow.coefficients (n x) (fieldsReal x) (bondsReal x) (read x u) t := by
  let e := BoundaryMajoranaArrayNorm.interleavedEquiv (n x)
  have hm (a b : MajoranaIndex (n x)) :
      evolution (realMatrix x) t (e a) (e b)=
        NormedSpace.exp (t • BoundaryMajoranaFlow.coefficientGenerator (n x)
          (fieldsReal x) (bondsReal x)) a b := by
    have hh := congrArg (fun M : Matrix (MajoranaIndex (n x)) (MajoranaIndex (n x)) ℝ => M a b)
      (evolution_reindex x t)
    simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,e] using hh
  funext a
  change (∑ j : Fin (2*n x), evolution (realMatrix x) t (e a) j*u j)=
    ∑ b : MajoranaIndex (n x),
      NormedSpace.exp (t • BoundaryMajoranaFlow.coefficientGenerator (n x)
        (fieldsReal x) (bondsReal x)) a b*u (e b)
  rw [← e.sum_comp (fun j => evolution (realMatrix x) t (e a) j*u j)]
  apply Finset.sum_congr rfl
  intro b _
  rw [hm]

/-- Stability is derived from the actual full physical Heisenberg flow and
CAR, through the full reindex of this same finite input table. -/
theorem evolution_norm (x : Input) (t : ℝ) (u : Fin (2*n x) → ℝ) :
    ‖(WithLp.toLp 2 (evolution (realMatrix x) t*ᵥu) :
      EuclideanSpace ℝ (Fin (2*n x)))‖=
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2*n x)))‖ := by
  calc
    _ = ‖(WithLp.toLp 2 (read x (evolution (realMatrix x) t*ᵥu)) :
        EuclideanSpace ℝ (MajoranaIndex (n x)))‖ :=
      (read_norm x (evolution (realMatrix x) t*ᵥu)).symm
    _ = ‖(WithLp.toLp 2 (BoundaryMajoranaFlow.coefficients (n x) (fieldsReal x)
        (bondsReal x) (read x u) t) : EuclideanSpace ℝ (MajoranaIndex (n x)))‖ := by
      rw [read_evolution]
    _ = ‖(WithLp.toLp 2 (read x u) : EuclideanSpace ℝ (MajoranaIndex (n x)))‖ :=
      BoundaryMajoranaFlowNorm.coefficients_norm (n x) (fieldsReal x) (bondsReal x) (read x u) t
    _ = _ := read_norm x u

/-- Dimension zero is allowed: only a bound by one, not norm(I)=1, is used. -/
theorem evolution_operator_norm (x : Input) (t : ℝ) : ‖evolution (realMatrix x) t‖≤1 := by
  rw [Matrix.l2_opNorm_def (𝕜 := ℝ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ)≤1)
  intro u
  change ‖(WithLp.toLp 2 (evolution (realMatrix x) t*ᵥWithLp.ofLp u) :
    EuclideanSpace ℝ (Fin (2*n x)))‖≤1*‖u‖
  simpa only [one_mul] using (evolution_norm x t (WithLp.ofLp u)).le

private noncomputable def euclideanCLM (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap

private theorem euclideanCLM_apply (d : ℕ) (u : Fin d → ℝ) :
    euclideanCLM d u=WithLp.toLp 2 u := rfl

/-- The normed integral is transported into the real coefficient Hilbert
space before any norm estimate; a Pi supremum estimate is never substituted. -/
theorem average_euclidean_integral (L : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (u : Fin d → ℝ) :
    (WithLp.toLp 2 (average L t u) : EuclideanSpace ℝ (Fin d))=
      ∫ s in (0 : ℝ)..1, (WithLp.toLp 2 (orbit L t u s) : EuclideanSpace ℝ (Fin d)) := by
  have hh := (euclideanCLM d).intervalIntegral_comp_comm (orbit_intervalIntegrable L t u 0 1)
  simpa only [euclideanCLM_apply,average] using hh.symm

theorem average_norm (x : Input) (t : ℝ) (u : Fin (2*n x) → ℝ) :
    ‖(WithLp.toLp 2 (average (realMatrix x) t u) : EuclideanSpace ℝ (Fin (2*n x)))‖≤
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2*n x)))‖ := by
  rw [average_euclidean_integral]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun s => (WithLp.toLp 2 (orbit (realMatrix x) t u s) :
      EuclideanSpace ℝ (Fin (2*n x))))
    (C := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2*n x)))‖)
    (fun s _ => (evolution_norm x (s*t) u).le)
  simpa only [sub_zero,abs_one,mul_one] using hb

/-- A total signed-time substitution: no inverse of t, including at t=0. -/
theorem time_mul_average (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (u : Fin d → ℝ) :
    t • average L t u=∫ r in (0 : ℝ)..t, evolution L r*ᵥu := by
  simpa only [average,orbit,zero_mul,one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (fun r => evolution L r*ᵥu)
      (a := (0 : ℝ)) (b := (1 : ℝ)) t)

theorem time_mul_average_zero (L : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    (0 : ℝ) • average L 0 u=(0 : Fin d → ℝ) := by rw [zero_smul]

private noncomputable def readCLM (x : Input) :
    (Fin (2*n x) → ℝ) →L[ℝ] (MajoranaIndex (n x) → ℝ) :=
  ({ toFun := read x
     map_add' := by intro u v; rfl
     map_smul' := by intro r u; rfl } :
      (Fin (2*n x) → ℝ) →ₗ[ℝ] (MajoranaIndex (n x) → ℝ)).toContinuousLinearMap

private theorem readCLM_apply (x : Input) (u : Fin (2*n x) → ℝ) : readCLM x u=read x u := rfl

theorem read_average (x : Input) (t : ℝ) (u : Fin (2*n x) → ℝ) :
    read x (average (realMatrix x) t u)=
      ∫ s in (0 : ℝ)..1, BoundaryMajoranaFlow.coefficients (n x)
        (fieldsReal x) (bondsReal x) (read x u) (s*t) := by
  have hh := (readCLM x).intervalIntegral_comp_comm
    (orbit_intervalIntegrable (realMatrix x) t u 0 1)
  have hread : (∫ s in (0 : ℝ)..1, read x (orbit (realMatrix x) t u s))=
      read x (average (realMatrix x) t u) := by
    simpa only [readCLM_apply,average] using hh
  rw [← hread]
  apply intervalIntegral.integral_congr
  intro s _
  exact read_evolution x (s*t) u

/-- The exact same full-H coefficient integral at arbitrary signed time. -/
theorem read_time_mul_average (x : Input) (t : ℝ) (u : Fin (2*n x) → ℝ) :
    read x (t • average (realMatrix x) t u)=
      BoundaryMajoranaIntegral.integratedCoefficients (n x) (fieldsReal x) (bondsReal x)
        (read x u) t := by
  calc
    _ = t • read x (average (realMatrix x) t u) := rfl
    _ = t • ∫ s in (0 : ℝ)..1, BoundaryMajoranaFlow.coefficients (n x)
        (fieldsReal x) (bondsReal x) (read x u) (s*t) := by rw [read_average]
    _ = _ := by
      simpa only [BoundaryMajoranaIntegral.integratedCoefficients,zero_mul,one_mul] using
        (intervalIntegral.smul_integral_comp_mul_right
          (fun r => BoundaryMajoranaFlow.coefficients (n x) (fieldsReal x)
            (bondsReal x) (read x u) r) (a := (0 : ℝ)) (b := (1 : ℝ)) t)

theorem source_norm (x : Input) (hn : 0<n x) :
    ‖(WithLp.toLp 2 (realSource x) : EuclideanSpace ℝ (Fin (2*n x)))‖=1 := by
  calc
    _ = ‖(WithLp.toLp 2 (read x (realSource x)) :
        EuclideanSpace ℝ (MajoranaIndex (n x)))‖ := (read_norm x (realSource x)).symm
    _ = ‖(WithLp.toLp 2 (BoundaryMajoranaIntegral.boundarySeed (n x) hn) :
        EuclideanSpace ℝ (MajoranaIndex (n x)))‖ := by
      rw [show read x (realSource x)=BoundaryMajoranaIntegral.boundarySeed (n x) hn from
        source_reindex x hn]
    _ = 1 := BoundaryMajoranaFlowNorm.boundarySeed_norm (n x) hn

theorem source_average_norm (x : Input) (hn : 0<n x) (t : ℝ) :
    ‖(WithLp.toLp 2 (average (realMatrix x) t (realSource x)) :
      EuclideanSpace ℝ (Fin (2*n x)))‖≤1 := by
  have hh := average_norm x t (realSource x)
  rwa [source_norm x hn] at hh

theorem source_time_mul_average (x : Input) (hn : 0<n x) (t : ℝ) :
    read x (t • average (realMatrix x) t (realSource x))=
      BoundaryMajoranaIntegral.integratedCoefficients (n x) (fieldsReal x) (bondsReal x)
        (BoundaryMajoranaIntegral.boundarySeed (n x) hn) t := by
  rw [read_time_mul_average]
  rw [show read x (realSource x)=BoundaryMajoranaIntegral.boundarySeed (n x) hn from
    source_reindex x hn]

/-- The actual source/table average represents the original full-chain Y0
integral, not a replacement Hamiltonian or a supplied observable law. -/
theorem boundary_timeIntegral_average (x : Input) (hn : 0<n x) (t : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
      (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).timeIntegral t
        (PaidLocalY.localTarget (n x))=
      BoundaryMajoranaLinear.observable (read x (t • average (realMatrix x) t (realSource x))) := by
  rw [BoundaryMajoranaIntegral.boundary_timeIntegral (n x) hn (fieldsReal x) (bondsReal x) t,
    source_time_mul_average x hn t]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseFlowNorm
