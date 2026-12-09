import QuantumAlgorithmResearch.CouplingWarmStart.NativeGraph
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Explicit system-first reference semantics of the actual native graph call.
All identities retain off-diagonal reference blocks of arbitrary complex inputs.
Fresh environments are separate from the reference; only environment/work is
discarded. This does not turn a system loading bound into joint decoupling. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem native_kron_id_block {A B R : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype R] [DecidableEq R]
    (T : MatrixMap A B ℂ) (X : Matrix (A × R) (A × R) ℂ) (i j : B) (r s : R) :
    MatrixMap.kron T (LinearMap.id : MatrixMap R R ℂ) X (i,r) (j,s)=
      T (fun x y => X (x,r) (y,s)) i j := by
  classical
  calc
    _ = ∑ x : A, ∑ y : A, T (Matrix.single x y 1) i j * X (x,r) (y,s) := by
      rw [MatrixMap.kron_def]
      simp [Matrix.single,ite_and,mul_ite,ite_mul]
    _ = _ := by
      have he := congrArg (fun F : MatrixMap A B ℂ => F (fun x y => X (x,r) (y,s)) i j)
        (MatrixMap.choi_map_inv T)
      simpa [MatrixMap.of_choi_matrix,MatrixMap.choi_matrix,mul_comm] using he

private theorem native_conj_id_block {A B R : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype R] [DecidableEq R]
    (U : Matrix B A ℂ) (X : Matrix (A × R) (A × R) ℂ) (i j : B) (r s : R) :
    ((U ⊗ₖ (1 : Matrix R R ℂ)) * X * (U ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (i,r) (j,s)=
      (U * Matrix.of (fun x y : A => X (x,r) (y,s)) * Uᴴ) i j := by
  have he := native_kron_id_block (MatrixMap.conj U) X i j r s
  have hid : MatrixMap.conj (1 : Matrix R R ℂ)=(LinearMap.id : MatrixMap R R ℂ) := by
    ext Y i j
    simp [MatrixMap.conj]
  rw [← hid,MatrixMap.conj_kron] at he
  have hof : Matrix.of (fun x y : A => X (x,r) (y,s)) =
      (fun x y : A => X (x,r) (y,s)) := rfl
  rw [hof]
  simpa [MatrixMap.conj] using he

/-- Reorder source/environment/reference to system/reference/environment.
This is a coordinate equivalence, not a paid physical SWAP word. -/
def hcReferenceEnvOrder (S R : Type) : (S × Fin 2) × R ≃ (S × R) × Fin 2 where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full measured native retry, with linearity derived from its exact
source-instrument correspondence. Its function is the actual native recursion. -/
noncomputable def factoryNativeRetryLinearMap (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (L : ℕ) : MatrixMap (FactoryBasis h) Bool ℂ where
  toFun := factoryNativeRetry h A L
  map_add' X Y := by
    simp only [factoryNativeRetry_eq h A hA]
    exact map_add (factoryRetryProgram h A L) X Y
  map_smul' c X := by
    simp only [factoryNativeRetry_eq h A hA,RingHom.id_apply]
    exact map_smul (factoryRetryProgram h A L) c X

/-- A fresh factory bank is initially independent of the arbitrary complex
external input. The latter can itself contain system/reference entanglement.
All retry outcomes and exhausted fallback are kept in the native program;
factory feedback records are discarded rather than retained in the reference. -/
theorem factoryNativeFresh_reference_product {I : Type} [Fintype I] [DecidableEq I]
    (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) (X : Matrix I I ℂ) :
    (MatrixMap.kron (factoryNativeRetryLinearMap h A hA L) (LinearMap.id : MatrixMap I I ℂ)
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)) ⊗ₖ X)).submatrix
        (fun p : Fin 2 × I => (boolEquivFin2.symm p.1,p.2))
        (fun p : Fin 2 × I => (boolEquivFin2.symm p.1,p.2)) =
      factoryNativeEnvironment h A L ⊗ₖ X := by
  rw [MatrixMap.kron_map_of_kron_state]
  ext ⟨i,x⟩ ⟨j,y⟩
  rfl

variable {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- Group exactly the existing graph wires and reference for ordinary
environment/work discard, retaining the full reference register. -/
def hcGateReferenceSplit (L : List (Fin n)) :
    Reg (hcGateWidth n L.length) × R ≃
      (Reg n × R) × (Fin 2 × Reg (2*L.length+1)) where
  toFun p := (((hcGateSplit L p.1).1.1,p.2),
    ((hcGateSplit L p.1).1.2,(hcGateSplit L p.1).2))
  invFun p := ((hcGateSplit L).symm ((p.1.1,p.2.1),p.2.2),p.1.2)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def hcGateReferenceDiscard (L : List (Fin n))
    (Y : Matrix (Reg (hcGateWidth n L.length) × R)
      (Reg (hcGateWidth n L.length) × R) ℂ) : Matrix (Reg n × R) (Reg n × R) ℂ :=
  Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (hcGateReferenceSplit L) Y

omit [Fintype R] [DecidableEq R] in
theorem hcGateReferenceDiscard_block (L : List (Fin n))
    (Y : Matrix (Reg (hcGateWidth n L.length) × R)
      (Reg (hcGateWidth n L.length) × R) ℂ) (x y : Reg n) (r s : R) :
    hcGateReferenceDiscard L Y (x,r) (y,s)=
      hcGateDiscard L (fun p q => Y (p,r) (q,s)) x y := by
  rfl

/-- Full actual native word tensored with identity on reference, with its
explicit clean-work frame. Only fresh environment/work is subsequently lost. -/
noncomputable def hcNativeReferenceStep (v : Fin n) (L : List (Fin n))
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    Matrix (Reg n × R) (Reg n × R) ℂ :=
  let U := finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) ⊗ₖ
    (1 : Matrix R R ℂ)
  let J := hcGateFrame L ⊗ₖ (1 : Matrix R R ℂ)
  let Z := (X ⊗ₖ η).submatrix (hcReferenceEnvOrder (Reg n) R) (hcReferenceEnvOrder (Reg n) R)
  hcGateReferenceDiscard L (U * (J * Z * Jᴴ) * Uᴴ)

theorem hcNativeReferenceStep_block (v : Fin n) (L : List (Fin n))
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n × R) (Reg n × R) ℂ)
    (x y : Reg n) (r s : R) :
    hcNativeReferenceStep v L η X (x,r) (y,s)=
      hcNativeWordStep v L η (fun p q => X (p,r) (q,s)) x y := by
  dsimp only [hcNativeReferenceStep]
  rw [hcGateReferenceDiscard_block]
  simp_rw [native_conj_id_block]
  rw [hcNativeWordStep_apply]
  rfl

/-- This equality is the actual right-identity amplification, with the
system/reference convention and every off-diagonal block fixed explicitly. -/
theorem hcNativeReferenceStep_eq_kron (v : Fin n) (L : List (Fin n))
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    hcNativeReferenceStep v L η X=
      MatrixMap.kron (hcNativeWordStep v L η) (LinearMap.id : MatrixMap R R ℂ) X := by
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [hcNativeReferenceStep_block,native_kron_id_block]

private theorem native_reordered_conj {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (U : Matrix A A ℂ) (X : Matrix B B ℂ) :
    U.submatrix e.symm e.symm * X * (U.submatrix e.symm e.symm)ᴴ =
      (U * X.submatrix e e * Uᴴ).submatrix e.symm e.symm := by
  have hx : (X.submatrix e e).submatrix e.symm e.symm=X := by
    ext i j
    simp
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = U.submatrix e.symm e.symm * ((X.submatrix e e).submatrix e.symm e.symm) *
        Uᴴ.submatrix e.symm e.symm := by rw [hx]
    _ = _ := by rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

/-- The original full-space SWAP acts on system/environment, with identity
on the external reference, in system/reference/environment coordinates. -/
noncomputable def hcReferenceSwap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : Matrix ((Reg n × R) × Fin 2) ((Reg n × R) × Fin 2) ℂ :=
  (hcFullSwap G v ⊗ₖ (1 : Matrix R R ℂ)).submatrix
    (hcReferenceEnvOrder (Reg n) R).symm (hcReferenceEnvOrder (Reg n) R).symm

theorem hcReferenceSwap_isometry (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (hcReferenceSwap (R := R) G v)ᴴ * hcReferenceSwap G v=1 := by
  have hu : (hcFullSwap G v)ᴴ * hcFullSwap G v=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (hcFullSwap_unitary G v)
  rw [hcReferenceSwap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.kroneckerMap_conjTranspose,← Matrix.mul_kronecker_mul]
  simp [hu]

/-- Actual fresh-environment append and discard, preserving every reference
block; this closes the physical reordering missing from a generic-I bound. -/
theorem hcReferenceResponse_block (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (x y : Reg n) (r s : R) :
    hcEnvironmentResponse X (hcReferenceSwap G v) η (x,r) (y,s)=
      hcMixedEnvironmentStep G v η (fun p q => X (p,r) (q,s)) x y := by
  rw [hcEnvironmentResponse_apply,hcReferenceSwap,native_reordered_conj,
    hcMixedEnvironmentStep_apply]
  change (∑ b : Fin 2,
    ((hcFullSwap G v ⊗ₖ (1 : Matrix R R ℂ)) *
      ((X ⊗ₖ η).submatrix (hcReferenceEnvOrder (Reg n) R) (hcReferenceEnvOrder (Reg n) R)) *
      (hcFullSwap G v ⊗ₖ (1 : Matrix R R ℂ))ᴴ) ((x,b),r) ((y,b),s)) = _
  simp_rw [native_conj_id_block]
  rfl

theorem hcReferenceResponse_eq_kron (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    hcEnvironmentResponse X (hcReferenceSwap G v) η=
      MatrixMap.kron (hcMixedEnvironmentStep G v η) (LinearMap.id : MatrixMap R R ℂ) X := by
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [hcReferenceResponse_block,native_kron_id_block]

theorem hcNativeReferenceStep_eq_source (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u,u∈L ↔ G.Adj v u)
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    hcNativeReferenceStep v L η X=hcEnvironmentResponse X (hcReferenceSwap G v) η := by
  rw [hcNativeReferenceStep_eq_kron,hcNativeWordStep_eq G v L hmem,
    hcReferenceResponse_eq_kron]

/-- The complete native measured factory and actual graph word obey the
dimension-free error bound on arbitrary entangled joint densities. Fresh
factory memory is discarded; this reference is not its retained outcome log. -/
theorem hcNativeReferenceFactory_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u,u∈L ↔ G.Adj v u)
    (a d h : ℕ) (hd : 0<d) (ha : a≤d) (hh : 3≤h)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (hcNativeReferenceStep v L
        (factoryNativeEnvironment h (factoryRationalThresholds a d h) (4*h)) X-
      MatrixMap.kron (hcFullStep G v (fun i => (factoryRationalAmplitude a d i : ℂ)))
        (LinearMap.id : MatrixMap R R ℂ) X)/2≤2/(2^h : ℝ) := by
  have hp := factoryNativeEnvironment_pos h _ (factoryRationalThresholds_le a d h hd ha) (4*h)
  have hc := hcEnvironmentResponse_error X hX htX (hcReferenceSwap G v)
    (hcReferenceSwap_isometry G v) _ _ hp.isHermitian
    (outerProduct_posSemidef (fun i => (factoryRationalAmplitude a d i : ℂ))).isHermitian
  have he := factoryNativeRationalEnvironment_error a d h hd ha hh
  rw [hcReferenceResponse_eq_kron,hcReferenceResponse_eq_kron,
    hcMixedEnvironmentStep_pure] at hc
  rw [hcNativeReferenceStep_eq_kron,hcNativeWordStep_eq G v L hmem]
  exact hc.trans he

private noncomputable def native_average_response (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    MatrixMap (Fin 2) (Reg n × R) ℂ :=
  (1/(n : ℂ)) • ∑ v : Fin n, hcEnvironmentResponse X (hcReferenceSwap G v)

private theorem native_uniform_nonneg (n : ℕ) : (0 : ℂ)≤1/(n : ℂ) := by
  have hr : (0 : ℝ)≤1/(n : ℝ) := by positivity
  have hc : (0 : ℂ)≤((1/(n : ℝ) : ℝ) : ℂ) := RCLike.ofReal_nonneg.mpr hr
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast] using hc

private theorem native_average_response_eq (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Reg n × R) (Reg n × R) ℂ)
    (η : Matrix (Fin 2) (Fin 2) ℂ) :
    native_average_response G X η=
      MatrixMap.kron (hcMixedAverageMap G η) (LinearMap.id : MatrixMap R R ℂ) X := by
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [native_kron_id_block]
  simp only [native_average_response,hcMixedAverageMap,LinearMap.smul_apply,
    LinearMap.sum_apply,Matrix.smul_apply,Matrix.sum_apply,hcReferenceResponse_block]

/-- Uniform environment perturbations remain dimension free on the actual
right-reference amplification, including entangled inputs. -/
theorem hcMixedAverageReference_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.IsHermitian)
    (q : Fin 2 → ℂ) (X : Matrix (Reg n × R) (Reg n × R) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (MatrixMap.kron (hcMixedAverageMap G η) (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcFullAverageMap G q) (LinearMap.id : MatrixMap R R ℂ) X)/2≤
      Matrix.traceNorm (η-outerProduct q)/2 := by
  have hp : (native_average_response G X).IsPositive :=
    (MatrixMap.IsPositive_sum _ (fun v => hcEnvironmentResponse_pos X hX
      (hcReferenceSwap G v))).smul (native_uniform_nonneg n)
  have ht : (native_average_response G X).IsTracePreserving := by
    intro ζ
    simp only [native_average_response,LinearMap.smul_apply,LinearMap.sum_apply,
      Matrix.trace_smul,Matrix.trace_sum]
    simp_rw [hcEnvironmentResponse_tp X htX _ (hcReferenceSwap_isometry G _) ζ]
    have hnC : (n : ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [hnC,nsmul_eq_mul]
  have hc := positive_trace_preserving_hermitian_trace_contraction
    (native_average_response G X) hp ht (hη.sub (outerProduct_posSemidef q).isHermitian)
  rw [map_sub,native_average_response_eq,native_average_response_eq,hcMixedAverageMap_pure] at hc
  linarith

private theorem native_density_distance {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : Matrix.trace A=1) (htB : Matrix.trace B=1) : Matrix.traceNorm (A-B)/2≤1 := by
  have hAN : Matrix.traceNorm A=1 := by
    have he := hA.traceNorm_eq_trace
    rw [htA] at he
    simpa using congrArg Complex.re he
  have hBN : Matrix.traceNorm B=1 := by
    have he := hB.traceNorm_eq_trace
    rw [htB] at he
    simpa using congrArg Complex.re he
  have he := Matrix.traceNorm_add_le A (-B)
  rw [← sub_eq_add_neg,Matrix.traceNorm_neg,hAN,hBN] at he
  linarith

/-- Actual finite-selector timeout perturbation on the joint register. The
two output densities are joint outputs, not merely their system marginals. -/
theorem hcSelectedReference_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (L : ℕ) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η.PosSemidef) (htη : Matrix.trace η=1)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (MatrixMap.kron (hcSelectedMap G hn L η) (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcMixedAverageMap G η) (LinearMap.id : MatrixMap R R ℂ) X)/2≤
      1/(2^L : ℝ) := by
  let A := CPTPMap.prod (hcMixedEnvironmentChannel G ⟨0,hn⟩ η hη htη)
    (CPTPMap.id (dIn := R))
  let B := CPTPMap.prod (hcMixedAverageChannel G η hη htη hn)
    (CPTPMap.id (dIn := R))
  have hd := native_density_distance (A.map X) (B.map X) (A.pos hX) (B.pos hX)
    ((A.TP X).trans htX) ((B.TP X).trans htX)
  have hq := hcSelectorReject_bounds n hn
  have hf : 0≤hcSelectorReject n^L := pow_nonneg hq.1 _
  have he :
      MatrixMap.kron (hcSelectedMap G hn L η) (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcMixedAverageMap G η) (LinearMap.id : MatrixMap R R ℂ) X =
      ((hcSelectorReject n^L : ℝ) : ℂ) • (A.map X-B.map X) := by
    rw [hcSelectedMap_mixture,MatrixMap.add_kron,MatrixMap.smul_kron,MatrixMap.smul_kron]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Complex.ofReal_sub,
      Complex.ofReal_one,sub_smul,one_smul]
    change _=(_ : ℂ) •
      (MatrixMap.kron (hcMixedEnvironmentStep G ⟨0,hn⟩ η) LinearMap.id X-
        MatrixMap.kron (hcMixedAverageMap G η) LinearMap.id X)
    module
  rw [he,Matrix.traceNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf]
  have hp : hcSelectorReject n^L≤(1/2 : ℝ)^L := pow_le_pow_left₀ hq.1 hq.2 _
  rw [_root_.one_div_pow] at hp
  nlinarith

/-- The same actual selector event law drives full native graph calls with
the actual native factory output; reference is never measured or discarded. -/
noncomputable def hcNativeSelectedReference (hn : 0<n) (Ls : Fin n → List (Fin n))
    (selectorTrials h : ℕ) (A : Bool → ℕ) (factoryTrials : ℕ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) : Matrix (Reg n × R) (Reg n × R) ℂ :=
  ∑ v : Fin n, (hcSelectorProbability n hn selectorTrials v : ℂ) •
    hcNativeReferenceStep v (Ls v) (factoryNativeEnvironment h A factoryTrials) X

theorem hcNativeSelectedReference_eq_kron (hn : 0<n) (Ls : Fin n → List (Fin n))
    (selectorTrials h : ℕ) (A : Bool → ℕ) (factoryTrials : ℕ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    hcNativeSelectedReference hn Ls selectorTrials h A factoryTrials X=
      MatrixMap.kron (hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials)
        (LinearMap.id : MatrixMap R R ℂ) X := by
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [native_kron_id_block]
  simp only [hcNativeSelectedReference,hcNativeSelectedMap,LinearMap.sum_apply,
    LinearMap.smul_apply,Matrix.sum_apply,Matrix.smul_apply,hcNativeReferenceStep_block]

/-- Finite selector and full native factory at rational fugacity, on any
joint density. This compares the same retained-reference execution to T⊗id;
it does not assert convergence of arbitrary entanglement to a product target. -/
theorem hcNativeFiniteReference_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (u v h : ℕ) (hu : 0<u) (hv : 0<v) (hh : 3≤h)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (hcNativeSelectedReference hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) X-
        MatrixMap.kron (hcPhysicalChannel G ((u : ℝ)/v)
          (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn).map
          (LinearMap.id : MatrixMap R R ℂ) X)/2≤3/(2^h : ℝ) := by
  let η := factoryNativeEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)
  have hA := factoryRationalThresholds_le u (u+v) h (by omega) (by omega)
  have hp := factoryNativeEnvironment_pos h _ hA (4*h)
  have ht := factoryNativeEnvironment_trace h _ hA (4*h)
  have hs := hcSelectedReference_error G hn h η hp ht X hX htX
  have hf := hcMixedAverageReference_error G hn η hp.isHermitian
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability ((u : ℝ)/v))) X hX htX
  have he := factoryNativeRationalEnvironment_error u (u+v) h (by omega) (by omega) hh
  rw [factoryRationalAmplitude_source u (u+v) (by omega) (by omega),
    ← hcFugacityProbability_nat_ratio u v hu hv] at he
  have hmap : hcNativeSelectedMap hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h)=
      hcSelectedMap G hn h η := by
    simp only [hcNativeSelectedMap,hcSelectedMap]
    simp_rw [hcNativeWordStep_eq G _ _ (hmem _)]
    rfl
  rw [hcNativeSelectedReference_eq_kron,hmap]
  have htri := Matrix.traceNorm_add_le
    (MatrixMap.kron (hcSelectedMap G hn h η) (LinearMap.id : MatrixMap R R ℂ) X-
      MatrixMap.kron (hcMixedAverageMap G η) (LinearMap.id : MatrixMap R R ℂ) X)
    (MatrixMap.kron (hcMixedAverageMap G η) (LinearMap.id : MatrixMap R R ℂ) X-
      MatrixMap.kron (hcFullAverageMap G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability ((u : ℝ)/v))))
        (LinearMap.id : MatrixMap R R ℂ) X)
  rw [sub_add_sub_cancel] at htri
  change Matrix.traceNorm (_-MatrixMap.kron
    (hcFullAverageMap G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability ((u : ℝ)/v))))
      (LinearMap.id : MatrixMap R R ℂ) X)/2≤_
  change Matrix.traceNorm (η-_) / 2≤_ at he
  calc
    _≤1/(2^h : ℝ)+2/(2^h : ℝ) := by linarith only [hs,hf,he,htri]
    _=_ := by ring

private theorem native_amplified_run_succ (U : ℕ → CPTPMap (Reg n) (Reg n))
    (m : ℕ) (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    MatrixMap.kron (hcFullRun U (m+1)).map (LinearMap.id : MatrixMap R R ℂ) X=
      MatrixMap.kron (U m).map (LinearMap.id : MatrixMap R R ℂ)
        (MatrixMap.kron (hcFullRun U m).map (LinearMap.id : MatrixMap R R ℂ) X) := by
  have he := congrArg (fun F : MatrixMap (Reg n × R) (Reg n × R) ℂ => F X)
    (MatrixMap.kron_comp_distrib (hcFullRun U m).map (U m).map
      (LinearMap.id : MatrixMap R R ℂ) (LinearMap.id : MatrixMap R R ℂ))
  simpa only [LinearMap.id_comp, LinearMap.comp_apply, hcFullRun, CPTPMap.compose] using he

-- As in Physlib's bundled product constructor, nested product-map projections
-- need a deeper definitional-equality stack; no proof/search budget is raised.
set_option maxRecDepth 1000 in
private theorem native_run_reference_error (T U : CPTPMap (Reg n) (Reg n))
    (δ : ℝ) (m : ℕ)
    (hstep : ∀ Y : Matrix (Reg n × R) (Reg n × R) ℂ,
      Y.PosSemidef → Matrix.trace Y=1 →
      Matrix.traceNorm (MatrixMap.kron U.map (LinearMap.id : MatrixMap R R ℂ) Y-
        MatrixMap.kron T.map (LinearMap.id : MatrixMap R R ℂ) Y)/2≤δ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (MatrixMap.kron (hcFullRun (fun _ => U) m).map (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcFullRun (fun _ => T) m).map (LinearMap.id : MatrixMap R R ℂ) X)/2≤
      (m : ℝ)*δ := by
  induction m with
  | zero =>
    change Matrix.traceNorm
      (MatrixMap.kron LinearMap.id (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron LinearMap.id (LinearMap.id : MatrixMap R R ℂ) X)/2≤_
    simp
  | succ m ih =>
    let A := CPTPMap.prod (hcFullRun (fun _ => U) m) (CPTPMap.id (dIn := R))
    let B := CPTPMap.prod (hcFullRun (fun _ => T) m) (CPTPMap.id (dIn := R))
    let S := CPTPMap.prod T (CPTPMap.id (dIn := R))
    let V := CPTPMap.prod U (CPTPMap.id (dIn := R))
    have hA := A.pos hX
    have hB := B.pos hX
    have hs := hstep (A.map X) hA ((A.TP X).trans htX)
    have hc := positive_trace_preserving_hermitian_trace_contraction S.map S.pos S.TP
      (hA.isHermitian.sub hB.isHermitian)
    rw [map_sub] at hc
    have htri := Matrix.traceNorm_add_le
      (V.map (A.map X)-S.map (A.map X)) (S.map (A.map X)-S.map (B.map X))
    rw [sub_add_sub_cancel] at htri
    rw [native_amplified_run_succ,native_amplified_run_succ]
    change Matrix.traceNorm (V.map (A.map X)-S.map (B.map X))/2≤_
    change Matrix.traceNorm (V.map (A.map X)-S.map (A.map X))/2≤δ at hs
    change Matrix.traceNorm (A.map X-B.map X)/2≤_ at ih
    have hpay : ((m+1 : ℕ) : ℝ)*δ=(m : ℝ)*δ+δ := by push_cast; ring
    rw [hpay]
    linarith only [ih,hs,hc,htri]

/-- Every retained-reference block survives every call. The comparison is
to the same ideal T^m⊗id on the same joint input, not a product-state target.
Both actual and ideal histories retain arbitrary initial entanglement. -/
theorem hcNativeFiniteReferenceRun_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (u v h : ℕ) (hu : 0<u) (hv : 0<v) (hh : 3≤h) (m : ℕ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (MatrixMap.kron (hcFullRun
        (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) m).map
          (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcFullRun (fun _ => hcPhysicalChannel G ((u : ℝ)/v)
          (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn) m).map
          (LinearMap.id : MatrixMap R R ℂ) X)/2≤(m : ℝ)*(3/(2^h : ℝ)) := by
  apply native_run_reference_error _ _ (3/(2^h : ℝ)) m _ X hX htX
  intro Y hY htY
  have he := hcNativeFiniteReference_error G hn Ls hmem u v h hu hv hh Y hY htY
  rw [hcNativeSelectedReference_eq_kron] at he
  exact he

/-- The original finite integer schedule pays the joint quantum-implementation
error. This is separate from classical preheat/loading and the ideal tail. -/
theorem hcNativeFiniteReference_integer_budget (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (Δ u v epsNum epsDen : ℕ)
    (hu : 0<u) (hv : 0<v) (hnum : 0<epsNum) (hden : 0<epsDen)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    let k := hcIntegerStages n Δ u v epsNum epsDen
    let h := hcIntegerPrecision n Δ u v epsNum epsDen
    Matrix.traceNorm
      (MatrixMap.kron (hcFullRun
        (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) k).map
          (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcFullRun (fun _ => hcPhysicalChannel G ((u : ℝ)/v)
          (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn) k).map
          (LinearMap.id : MatrixMap R R ℂ) X)/2≤3*((epsNum : ℝ)/epsDen)/32 := by
  have hp := hcIntegerPrecision_error n Δ u v epsNum epsDen hnum hden
  have he := hcNativeFiniteReferenceRun_error G hn Ls hmem u v
    (hcIntegerPrecision n Δ u v epsNum epsDen) hu hv hp.1
    (hcIntegerStages n Δ u v epsNum epsDen) X hX htX
  dsimp only
  calc
    _≤_ := he
    _=(3/2 : ℝ)*((hcIntegerStages n Δ u v epsNum epsDen : ℝ)*
        (2/(2^(hcIntegerPrecision n Δ u v epsNum epsDen) : ℝ))) := by ring
    _≤(3/2 : ℝ)*(((epsNum : ℝ)/epsDen)/16) :=
      mul_le_mul_of_nonneg_left hp.2 (by norm_num)
    _=_ := by ring

end QuantumAlgorithmResearch.CouplingWarmStart
