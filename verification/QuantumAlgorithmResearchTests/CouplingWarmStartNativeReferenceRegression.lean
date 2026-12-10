import QuantumAlgorithmResearch.CouplingWarmStart.NativeReference
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

/-! Independent system-first reference consumers. The reference is external
memory already present before fresh factory preparation, not its outcome log.
No total-bank width or arbitrary-entanglement-to-qsample-product claim. -/
namespace CouplingWarmStartNativeReferenceRegression

private theorem true_false_register_ne :
    (fun _ : Fin 1 => true) ≠ (fun _ => false) := by
  intro he
  have := congrFun he 0
  contradiction

private theorem false_true_register_ne :
    (fun _ : Fin 1 => false) ≠ (fun _ => true) := Ne.symm true_false_register_ne

private theorem conj_perm_apply {I : Type} [Fintype I] [DecidableEq I]
    (s : I → I) (hs : Function.Involutive s) (M : Matrix I I ℂ) (i j : I) :
    (permMatrix s * M * (permMatrix s)ᴴ) i j = M (s i) (s j) := by
  have hp (a b : I) : permMatrix s a b = if b = s a then 1 else 0 := by
    simp only [permMatrix, Matrix.of_apply]
    congr 1
    apply propext
    constructor
    · intro h
      exact (hs b).symm.trans (congrArg s h).symm
    · intro h
      exact (hs a).symm.trans (congrArg s h).symm
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [hp]
  simp

private theorem sum_one_register (f : Reg 1 → ℂ) :
    (∑ x : Reg 1, f x) = f (fun _ => true) + f (fun _ => false) := by
  let e : Bool ≃ Reg 1 :=
    { toFun := fun b _ => b
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i; rfl }
  rw [← e.sum_comp f, Fintype.sum_bool]
  rfl

/-- Any complex input, not merely a density: a single isolated site replaces
its state by the environment multiplied by the input trace. This detects
wrong conjugations, stale input dependence, and environment/data wire swaps. -/
theorem isolated_vertex_complex_replacement
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg 1) (Reg 1) ℂ)
    (x y : Reg 1) :
    hcMixedEnvironmentStep (⊥ : SimpleGraph (Fin 1)) 0 η X x y =
      Matrix.trace X * η (boolEquivFin2 (x 0)) (boolEquivFin2 (y 0)) := by
  rw [hcMixedEnvironmentStep_apply]
  change (∑ a : Fin 2,
    (hcFullSwap (⊥ : SimpleGraph (Fin 1)) 0 * (X ⊗ₖ η) *
      (hcFullSwap (⊥ : SimpleGraph (Fin 1)) 0)ᴴ) (x,a) (y,a)) = _
  simp_rw [hcFullSwap, conj_perm_apply _ (hcFullSwapBasis_involutive _ _)]
  simp only [hcFullSwapBasis, hcFree, SimpleGraph.bot_adj, false_implies, implies_true,
    ite_true, Matrix.kroneckerMap_apply]
  have hx (a : Fin 2) : Function.update x (0 : Fin 1) (boolEquivFin2.symm a) =
      fun _ => boolEquivFin2.symm a := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  have hy (a : Fin 2) : Function.update y (0 : Fin 1) (boolEquivFin2.symm a) =
      fun _ => boolEquivFin2.symm a := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  simp_rw [hx, hy]
  rw [← Finset.sum_mul]
  congr 1
  rw [Matrix.trace, sum_one_register]
  simp [Fin.sum_univ_two, boolEquivFin2, add_comm]



/-- The actual native word/discard preserves every complex reference block.
This derivation separately evaluates the original isolated-site SWAP. -/
theorem native_reference_replacement {R : Type} [Fintype R] [DecidableEq R]
    (η : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Reg 1 × R) (Reg 1 × R) ℂ) (x y : Reg 1) (r s : R) :
    hcNativeReferenceStep (0 : Fin 1) [] η X (x,r) (y,s)=
      (∑ t : Reg 1, X (t,r) (t,s))*η (boolEquivFin2 (x 0)) (boolEquivFin2 (y 0)) := by
  rw [hcNativeReferenceStep_block,hcNativeWordStep_eq (⊥ : SimpleGraph (Fin 1)) 0 [] (by simp)]
  exact isolated_vertex_complex_replacement η (fun p q => X (p,r) (q,s)) x y

/-- An imaginary off-diagonal reference matrix unit is retained and moved to
the environment-selected system output. A reference measurement/reset fails. -/
theorem native_imaginary_reference_unit :
    hcNativeReferenceStep (0 : Fin 1) [] (Matrix.single 1 1 1)
      (Matrix.single ((fun _ => false : Reg 1),(1 : Fin 3))
        ((fun _ => false : Reg 1),(2 : Fin 3)) Complex.I)=
      Matrix.single ((fun _ => true : Reg 1),(1 : Fin 3))
        ((fun _ => true : Reg 1),(2 : Fin 3)) Complex.I := by
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [native_reference_replacement,sum_one_register]
  have hx : x=(fun _ => x 0) := by funext i; exact congrArg x (Subsingleton.elim i 0)
  have hy : y=(fun _ => y 0) := by funext i; exact congrArg y (Subsingleton.elim i 0)
  conv_rhs => rw [hx,hy]
  cases hx0 : x 0 <;> cases hy0 : y 0 <;>
    fin_cases r <;> fin_cases s <;>
    simp [Matrix.single, boolEquivFin2,true_false_register_ne,false_true_register_ne]

/-- The Bell input has correlated system/reference labels, whereas the
output replaces only the system and retains the mixed reference marginal. -/
theorem native_bell_reference_marginal :
    let ψ : Reg 1 × Fin 2 → ℂ := fun p =>
      if p.1 0 then (if p.2=1 then 1 else 0) else (if p.2=0 then 1 else 0)
    hcNativeReferenceStep (0 : Fin 1) [] (Matrix.single 1 1 1)
      ((1/2 : ℂ) • outerProduct ψ)=
      (Matrix.single (fun _ => true : Reg 1) (fun _ => true : Reg 1) 1) ⊗ₖ
        ((1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  dsimp only
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [native_reference_replacement,sum_one_register]
  have hx : x=(fun _ => x 0) := by funext i; exact congrArg x (Subsingleton.elim i 0)
  have hy : y=(fun _ => y 0) := by funext i; exact congrArg y (Subsingleton.elim i 0)
  conv_rhs => rw [hx,hy]
  cases hx0 : x 0 <;> cases hy0 : y 0 <;> fin_cases r <;> fin_cases s <;>
    norm_num [Matrix.single,Matrix.kroneckerMap_apply,Matrix.smul_apply,
      outerProduct,boolEquivFin2,true_false_register_ne,false_true_register_ne]

/-- Raw physical operator with right reference identity, clean frame,
reordering, and ordinary discard. No projection onto reference or workspace. -/
theorem raw_native_reference_word {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (v : Fin n) (L : List (Fin n)) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    let U := finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) ⊗ₖ
      (1 : Matrix R R ℂ)
    let J := hcGateFrame L ⊗ₖ (1 : Matrix R R ℂ)
    let e := hcReferenceEnvOrder (Reg n) R
    hcGateReferenceDiscard L (U*(J*((X⊗ₖη).submatrix e e)*Jᴴ)*Uᴴ)=
      MatrixMap.kron (hcNativeWordStep v L η) (LinearMap.id : MatrixMap R R ℂ) X := by
  exact hcNativeReferenceStep_eq_kron v L η X

/-- Exact literal retained-reference multi-call target and no environmental
or classical/tail error assumptions. -/
theorem native_joint_run_bound {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (u v h : ℕ) (hu : 0<u) (hv : 0<v) (hh : 3≤h) (m : ℕ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (MatrixMap.kron (hcFullRun
        (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) m).map
          (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcFullRun (fun _ => hcPhysicalChannel G ((u : ℝ)/v)
          (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn) m).map
          (LinearMap.id : MatrixMap R R ℂ) X)/2≤(m : ℝ)*(3/(2^h : ℝ)) := by
  exact hcNativeFiniteReferenceRun_error G hn Ls hmem u v h hu hv hh m X hX htX

/-- Every actual fair-bit selector event (timeout included) drives a
native call, and the same external reference is retained across the mixture. -/
theorem raw_native_selected_reference {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (hn : 0<n) (Ls : Fin n → List (Fin n)) (selectorTrials h : ℕ)
    (A : Bool → ℕ) (factoryTrials : ℕ)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) :
    (∑ v : Fin n,
      ((Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcSelectorRun n hn selectorTrials) (fun z => z.1=v)).toReal : ℂ) •
      hcNativeReferenceStep v (Ls v) (factoryNativeEnvironment h A factoryTrials) X)=
      MatrixMap.kron (hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials)
        (LinearMap.id : MatrixMap R R ℂ) X := by
  exact hcNativeSelectedReference_eq_kron hn Ls selectorTrials h A factoryTrials X

/-- Literal ceil-div/ceil-log integer precision pays only the implementation
perturbation of the same ideal joint evolution, not a joint qsample tail. -/
theorem raw_native_joint_integer_budget {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (Δ u v epsNum epsDen : ℕ) (hu : 0<u) (hv : 0<v)
    (hnum : 0<epsNum) (hden : 0<epsDen)
    (X : Matrix (Reg n × R) (Reg n × R) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u))*Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)
    let h := max 3 (Nat.clog 2 ((32*k*epsDen) ⌈/⌉ epsNum))
    Matrix.traceNorm
      (MatrixMap.kron (hcFullRun
        (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) k).map
          (LinearMap.id : MatrixMap R R ℂ) X-
        MatrixMap.kron (hcFullRun (fun _ => hcPhysicalChannel G ((u : ℝ)/v)
          (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn) k).map
          (LinearMap.id : MatrixMap R R ℂ) X)/2≤3*((epsNum : ℝ)/epsDen)/32 := by
  exact hcNativeFiniteReference_integer_budget G hn Ls hmem Δ u v epsNum epsDen
    hu hv hnum hden X hX htX

/-- The tensor factor acted on is the actual native retry, including all
failed attempts and zero-attempt fallback, with external input untouched. -/
theorem raw_actual_native_fresh_product {I : Type} [Fintype I] [DecidableEq I]
    (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) (X : Matrix I I ℂ) :
    (MatrixMap.kron (factoryNativeRetryLinearMap h A hA L) (LinearMap.id : MatrixMap I I ℂ)
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)) ⊗ₖ X)).submatrix
        (fun p : Fin 2 × I => (boolEquivFin2.symm p.1,p.2))
        (fun p : Fin 2 × I => (boolEquivFin2.symm p.1,p.2)) =
      factoryNativeEnvironment h A L ⊗ₖ X := by
  exact factoryNativeFresh_reference_product h A hA L X

/-- Even when the external input has trace zero, no-attempt fallback must
retain its nonzero imaginary off-diagonal reference information. -/
theorem fresh_zero_attempt_imaginary_external :
    ((MatrixMap.kron (factoryNativeRetryLinearMap 0 (fun _ => 0) (by simp) 0)
      (LinearMap.id : MatrixMap (Fin 3) (Fin 3) ℂ))
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero 0)) ⊗ₖ Matrix.single (0 : Fin 3) 1 Complex.I)).submatrix
          (fun p : Fin 2 × Fin 3 => (boolEquivFin2.symm p.1,p.2))
          (fun p : Fin 2 × Fin 3 => (boolEquivFin2.symm p.1,p.2)) =
      Matrix.single (0 : Fin 2) 0 1 ⊗ₖ Matrix.single (0 : Fin 3) 1 Complex.I := by
  rw [factoryNativeFresh_reference_product]
  have he : factoryNativeEnvironment 0 (fun _ => 0) 0=Matrix.single 0 0 1 := by
    rw [factoryNativeEnvironment,factoryNativeRetry,
      (outerProduct_density (normalized_ket (factoryZero 0))).2,one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [outerProduct,Qatlib.Foundations.PureStateMath.Ket,boolEquivFin2,Matrix.single]
  rw [he]

end CouplingWarmStartNativeReferenceRegression
