import QuantumAlgorithmResearch.DenseHistory.ZeroModeCanonical
import QuantumAlgorithmResearch.DenseHistory.FilteredHamiltonian
import QuantumAlgorithmResearch.DenseHistory.LocalityComparison
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

/-!
The canonical zero-mode-aware integrated row is the original physical
Heisenberg integral readout, for arbitrary Hermitian H, complex rho and
signed real time. Its scalar row is O(b,a), not O(a,b) or a substituted
complex inner product. The density exponential bridge is proved from the
actual corrected generator by a moving physical frame.

All spectral objects remain proof-side noncomputable representations. No
trajectory, exponential action, answer identity, spectral oracle, purity,
normalization or preparation law is supplied to the integral theorem.
The final locality corollary compares whole integrals on the same ambient
space and same physical density; it does not compare pseudoinverses or
kernel projectors separately, or transfer a spectral gap to the cut.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open Matrix MeasureTheory
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

noncomputable section

noncomputable local instance {J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] : ENormedAddMonoid (Matrix J K ℂ) :=
  NormedAddGroup.toENormedAddMonoid

variable {I : Type} [Fintype I] [DecidableEq I]

private def densityUnvec (v : I × I → ℂ) : Matrix I I ℂ := fun a b => v (a,b)

private def densityImageLinear (rho : Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ →ₗ[ℝ] Matrix I I ℂ where
  toFun M := densityUnvec (M *ᵥ densityRowVec rho)
  map_add' A B := by
    simp only [Matrix.add_mulVec]
    rfl
  map_smul' r A := by
    simp only [Matrix.smul_mulVec]
    rfl

private def densitySolution (H rho : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  densityUnvec (NormedSpace.exp (t • densityLiftMatrix H) *ᵥ densityRowVec rho)

private theorem densitySolution_hasDerivAt (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (rho : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (densitySolution H rho)
      (densityGenerator H (densitySolution H rho t)) t := by
  let L := densityImageLinear rho
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (densityLiftMatrix H) t)
  have hc : HasDerivAt (densitySolution H rho)
      (densityUnvec (densityLiftMatrix H *ᵥ densityRowVec (densitySolution H rho t))) t := by
    change HasDerivAt (densitySolution H rho)
      (densityUnvec ((densityLiftMatrix H *
        NormedSpace.exp (t • densityLiftMatrix H)) *ᵥ densityRowVec rho)) t at hd
    rw [← Matrix.mulVec_mulVec] at hd
    exact hd
  rw [density_lift_mulVec H (densitySolution H rho t) hH] at hc
  exact hc

private theorem densitySolution_eq_conjugation (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (rho : Matrix I I ℂ) (t : ℝ) :
    densitySolution H rho t=pfConjExp ((-Complex.I) • H) rho t := by
  let X := (-Complex.I) • H
  let B : ℝ → Matrix I I ℂ := densitySolution H rho
  let P : ℝ → Matrix I I ℂ := fun s => NormedSpace.exp (s • X)
  let V : ℝ → Matrix I I ℂ := fun s => NormedSpace.exp ((-s) • X)
  let C : ℝ → Matrix I I ℂ := fun s => V s*B s*P s
  have hB (s : ℝ) : HasDerivAt B (X*B s-B s*X) s := by
    have hd := densitySolution_hasDerivAt H hH rho s
    change HasDerivAt B (densityGenerator H (B s)) s at hd
    have he : densityGenerator H (B s)=X*B s-B s*X := by
      simp only [densityGenerator,X,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    rwa [he] at hd
  have hP (s : ℝ) : HasDerivAt P (X*P s) s :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s
  have hV (s : ℝ) : HasDerivAt V (-(V s*X)) s := by
    have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-s)).scomp s
      (hasDerivAt_id s).neg
    change HasDerivAt V ((-1 : ℝ) • (V s*X)) s at hd
    simpa only [neg_one_smul] using hd
  have hC (s : ℝ) : HasDerivAt C 0 s := by
    have hd := ((hV s).mul (hB s)).mul (hP s)
    simp only [Pi.mul_apply] at hd
    convert hd using 1
    noncomm_ring
  have he := is_const_of_deriv_eq_zero
    (fun s => (hC s).differentiableAt) (fun s => (hC s).deriv) t 0
  have hzero : C 0=rho := by
    simp only [C,V,P,B,densitySolution,neg_zero,zero_smul,NormedSpace.exp_zero,
      Matrix.one_mul,Matrix.mul_one,Matrix.one_mulVec]
    rfl
  rw [hzero] at he
  change V t*B t*P t=rho at he
  have hinv : P t*V t=1 := by
    change NormedSpace.exp (t • X)*NormedSpace.exp ((-t) • X)=1
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl X).smul_left t).smul_right (-t)),
      ← add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]
  have ht := congrArg (fun A : Matrix I I ℂ => P t*A*V t) he
  change P t*(V t*B t*P t)*V t=P t*rho*V t at ht
  have hcancel : P t*(V t*B t*P t)*V t=B t := by
    calc
      _ = (P t*V t)*B t*(P t*V t) := by simp only [Matrix.mul_assoc]
      _ = B t := by rw [hinv,Matrix.one_mul,Matrix.mul_one]
  rw [hcancel] at ht
  exact ht

/-- Actual Schrödinger density conjugation on every complex matrix, not
only pure states or a supplied trajectory. Empty indices are permitted. -/
theorem density_lift_exp_mulVec (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (rho : Matrix I I ℂ) (t : ℝ) :
    NormedSpace.exp (t • densityLiftMatrix H) *ᵥ densityRowVec rho=
      densityRowVec (pfConjExp ((-Complex.I) • H) rho t) := by
  have he := congrArg densityRowVec (densitySolution_eq_conjugation H hH rho t)
  exact he

/-- Transposed row entries realize the complex linear trace pairing. -/
def densityObservableRow (O : Matrix I I ℂ) : Matrix Unit (I × I) ℂ :=
  fun _ p => O p.2 p.1

omit [DecidableEq I] in
theorem densityObservableRow_apply (O rho : Matrix I I ℂ) :
    (densityObservableRow O *ᵥ densityRowVec rho) ()=Matrix.trace (O*rho) := by
  simp only [densityObservableRow,densityRowVec,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_comm

/-- The already proved canonical upper-right block specialized to the
actual observable row. This is not an executable gate constructor. -/
def densityCanonicalIntegratedRow (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (t : ℝ) : Matrix Unit (I × I) ℂ :=
  t • (densityObservableRow O*densityKernelProjection H hH)+
    (densityObservableRow O*densityComplementInverse H hH)*
      (NormedSpace.exp (t • densityLiftMatrix H)-1)

private def leftMatrixLinear {J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (B : Matrix K J ℂ) :
    Matrix J J ℂ →ₗ[ℝ] Matrix K J ℂ where
  toFun M := B*M
  map_add' A C := Matrix.mul_add B A C
  map_smul' r A := by simp only [Matrix.mul_smul,RingHom.id_apply]

theorem densityCanonicalIntegratedRow_hasDerivAt
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (densityCanonicalIntegratedRow H hH O)
      (densityObservableRow O*NormedSpace.exp (t • densityLiftMatrix H)) t := by
  let P := densityObservableRow O
  let Q := densityLiftMatrix H
  let E0 := densityKernelProjection H hH
  let R := densityComplementInverse H hH
  let E := NormedSpace.exp (t • Q)
  let L := leftMatrixLinear (P*R)
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t).sub_const 1)
  have hc : HasDerivAt (fun s : ℝ => (P*R)*(NormedSpace.exp (s • Q)-1))
      ((P*R)*(Q*E)) t := by
    exact hd
  have hf := ((hasDerivAt_id t).smul_const (P*E0)).add hc
  have hE0E : E0*E=E0 := by
    have hs : SemiconjBy E0 (t • Q) (0 : Matrix (I × I) (I × I) ℂ) := by
      change E0*(t • Q)=(0 : Matrix (I × I) (I × I) ℂ)*E0
      rw [Matrix.mul_smul,Matrix.zero_mul]
      change t • (densityKernelProjection H hH*densityLiftMatrix H)=0
      rw [density_kernel_generator H hH,smul_zero]
    have he := open scoped Matrix.Norms.Operator in hs.exp_right
    simpa only [SemiconjBy,NormedSpace.exp_zero,Matrix.one_mul,E] using he
  have hder : P*E0+(P*R)*(Q*E)=P*E := by
    rw [← Matrix.mul_assoc (P*R) Q E,Matrix.mul_assoc P R Q,
      density_complement_inverse H hH,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.mul_assoc P E0 E,hE0E]
    abel
  change HasDerivAt (densityCanonicalIntegratedRow H hH O)
    ((1 : ℝ) • (P*E0)+(P*R)*(Q*E)) t at hf
  rw [one_smul,hder] at hf
  exact hf

private def rowApplyLinear (rho : Matrix I I ℂ) :
    Matrix Unit (I × I) ℂ →ₗ[ℝ] ℂ where
  toFun M := (M *ᵥ densityRowVec rho) ()
  map_add' A B := by simp only [Matrix.add_mulVec,Pi.add_apply]
  map_smul' r A := by simp only [Matrix.smul_mulVec,Pi.smul_apply,RingHom.id_apply]

private theorem density_trace_duality (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O rho : Matrix I I ℂ) (t : ℝ) :
    Matrix.trace (O*pfConjExp ((-Complex.I) • H) rho t)=
      Matrix.trace ((FilteredEvolution.hamiltonianDynamics H hH).flow t O*rho) := by
  rw [FilteredEvolution.hamiltonianDynamics_apply]
  simp only [pfConjExp,neg_smul,smul_neg,neg_neg]
  simpa only [Matrix.mul_assoc] using
    (Matrix.trace_mul_cycle
      (O*NormedSpace.exp (-(t • (Complex.I • H)))) rho
      (NormedSpace.exp (t • (Complex.I • H))))

private theorem integratedRow_readout_hasDerivAt
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (O rho : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (fun s => (densityCanonicalIntegratedRow H hH O s *ᵥ densityRowVec rho) ())
      (Matrix.trace ((FilteredEvolution.hamiltonianDynamics H hH).flow t O*rho)) t := by
  let L := rowApplyLinear rho
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (densityCanonicalIntegratedRow_hasDerivAt H hH O t)
  have hc : HasDerivAt
      (fun s => (densityCanonicalIntegratedRow H hH O s *ᵥ densityRowVec rho) ())
      (((densityObservableRow O*NormedSpace.exp (t • densityLiftMatrix H)) *ᵥ densityRowVec rho) ()) t := by
    exact hd
  rw [← Matrix.mulVec_mulVec,density_lift_exp_mulVec H hH rho t,
    densityObservableRow_apply,density_trace_duality H hH O rho t] at hc
  exact hc

private def tracePairLinear (rho : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℝ] ℂ where
  toFun A := Matrix.trace (A*rho)
  map_add' A B := by simp only [Matrix.add_mul,Matrix.trace_add]
  map_smul' r A := by simp [Matrix.trace_smul]

/-- General physical scalar readout of the canonical augmented block. The
same original H, O and complex rho occur on both sides, for every real T. -/
theorem density_canonical_integral_readout
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (O rho : Matrix I I ℂ) (T : ℝ) :
    (densityCanonicalIntegratedRow H hH O T *ᵥ densityRowVec rho) ()=
      ∫ t in (0 : ℝ)..T,
        Matrix.trace ((FilteredEvolution.hamiltonianDynamics H hH).flow t O*rho) := by
  let L := (tracePairLinear rho).toContinuousLinearMap
  have hi : IntervalIntegrable
      (fun t => Matrix.trace ((FilteredEvolution.hamiltonianDynamics H hH).flow t O*rho))
      volume 0 T := by
    exact (L.continuous.comp
      ((FilteredEvolution.hamiltonianDynamics H hH).continuous_orbit O)).intervalIntegrable 0 T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => integratedRow_readout_hasDerivAt H hH O rho t) hi
  have hz : (densityCanonicalIntegratedRow H hH O 0 *ᵥ densityRowVec rho) ()=0 := by
    simp only [densityCanonicalIntegratedRow,zero_smul,NormedSpace.exp_zero,sub_self,
      Matrix.mul_zero,add_zero,Matrix.zero_mulVec,Pi.zero_apply]
  rw [hz,sub_zero] at he
  exact he.symm

/-- The same readout equals the trace of the actual original operator
Bochner integral, before imposing positivity or normalization on rho. -/
theorem density_canonical_readout_timeIntegral
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (O rho : Matrix I I ℂ) (T : ℝ) :
    (densityCanonicalIntegratedRow H hH O T *ᵥ densityRowVec rho) ()=
      Matrix.trace ((FilteredEvolution.hamiltonianDynamics H hH).timeIntegral T O*rho) := by
  rw [density_canonical_integral_readout H hH O rho T]
  have he := (tracePairLinear rho).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := volume)
    (((FilteredEvolution.hamiltonianDynamics H hH).continuous_orbit O).intervalIntegrable 0 T)
  exact he

/-- Whole-integral locality on the original shared ambient space and the
same density. No comparison of cut spectral projectors/inverses is assumed. -/
theorem density_canonical_readout_locality
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O rho : Matrix I I ℂ) (hρ : rho.PosSemidef) (htρ : Matrix.trace rho=1)
    (T zeta : ℝ)
    (hloc : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ‖(FilteredEvolution.hamiltonianDynamics H hH).flow t O-
        (FilteredEvolution.hamiltonianDynamics K hK).flow t O‖≤zeta) :
    |((densityCanonicalIntegratedRow H hH O T *ᵥ densityRowVec rho) ()).re-
      ((densityCanonicalIntegratedRow K hK O T *ᵥ densityRowVec rho) ()).re| ≤ |T| * zeta := by
  rw [density_canonical_readout_timeIntegral H hH O rho T,
    density_canonical_readout_timeIntegral K hK O rho T]
  apply (FilteredEvolution.density_readout_error _ _ rho hρ htρ).trans
  rw [FilteredEvolution.Dynamics.timeIntegral,FilteredEvolution.Dynamics.timeIntegral,
    ← intervalIntegral.integral_sub
      (((FilteredEvolution.hamiltonianDynamics H hH).continuous_orbit O).intervalIntegrable 0 T)
      (((FilteredEvolution.hamiltonianDynamics K hK).continuous_orbit O).intervalIntegrable 0 T)]
  simpa only [sub_zero,mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T)
      (fun t ht => hloc t (Set.uIoc_subset_uIcc ht)))

/-- Convenient locality-window form, still with arbitrary signed T. -/
theorem density_canonical_readout_locality_window
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O rho : Matrix I I ℂ) (hρ : rho.PosSemidef) (htρ : Matrix.trace rho=1)
    (T zeta : ℝ)
    (hloc : ∀ t, |t|≤|T| →
      ‖(FilteredEvolution.hamiltonianDynamics H hH).flow t O-
        (FilteredEvolution.hamiltonianDynamics K hK).flow t O‖≤zeta) :
    |((densityCanonicalIntegratedRow H hH O T *ᵥ densityRowVec rho) ()).re-
      ((densityCanonicalIntegratedRow K hK O T *ᵥ densityRowVec rho) ()).re| ≤ |T| * zeta := by
  apply density_canonical_readout_locality H K hH hK O rho hρ htρ T zeta
  intro t ht
  apply hloc t
  simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc ht

/-- The repaired density augmentation consumes the existing static weighted
commutator locality certificate. No cut gap or spectral-data stability is
required; the original and cut Hamiltonians share the physical ambient space. -/
theorem density_canonical_static_locality {L : Type*} [Fintype L] [DecidableEq L]
    (f : FilteredEvolution.CommutationFamily L I)
    (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (w : L → ℝ) (hw : ∀ i, 0 < w i) (c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j) ≤ v)
    (hinit : ∀ i, w i * ‖pfComm (f.term i) (H-f.hamiltonian)‖ ≤ c)
    (i : L) (rho : Matrix I I ℂ) (hρ : rho.PosSemidef) (htρ : Matrix.trace rho=1)
    (T : ℝ) :
    |((densityCanonicalIntegratedRow H hH (f.term i) T *ᵥ densityRowVec rho) ()).re-
      ((densityCanonicalIntegratedRow f.hamiltonian f.hamiltonian_hermitian
        (f.term i) T *ᵥ densityRowVec rho) ()).re| ≤
          |T|^2*(c/w i)*Real.exp (v*|T|) := by
  have hcw : 0 ≤ c/w i := div_nonneg hc (hw i).le
  have hb := density_canonical_readout_locality_window H f.hamiltonian hH
    f.hamiltonian_hermitian (f.term i) rho hρ htρ T
      (|T| * (c/w i)*Real.exp (v*|T|)) (by
        intro t ht
        apply (f.locality_bound H hH w hw c v hc hv hrow hinit t i).trans
        gcongr)
  exact hb.trans_eq (by ring)

end

end QuantumAlgorithmResearch.DenseHistory
