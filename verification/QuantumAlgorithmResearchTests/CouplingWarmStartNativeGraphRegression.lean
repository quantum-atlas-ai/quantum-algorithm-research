import QuantumAlgorithmResearch.CouplingWarmStart.NativeGraph
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

/-! Independent full-complex native graph/controller consumers. These do not
claim neighbor-list generation, total host/reset/measurement cost, or a joint
reference decoupling bound from a system marginal loading hypothesis. -/
namespace CouplingWarmStartNativeGraphRegression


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


/-- Directly consuming the actual graph word on a single isolated vertex,
including arbitrary non-Hermitian and unnormalized matrices. -/
theorem native_isolated_vertex_complex_replacement
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg 1) (Reg 1) ℂ) (x y : Reg 1) :
    hcNativeWordStep (0 : Fin 1) [] η X x y =
      Matrix.trace X * η (boolEquivFin2 (x 0)) (boolEquivFin2 (y 0)) := by
  rw [hcNativeWordStep_eq (⊥ : SimpleGraph (Fin 1)) 0 [] (by simp)]
  exact isolated_vertex_complex_replacement η X x y

/-- Literal word/frame/ordinary environment-and-work discard equality. -/
theorem raw_actual_graph_word {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ w,w∈L ↔ G.Adj v w)
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    let U := finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L)
    let J := hcGateFrame L
    hcGateDiscard L (U * (J * (X ⊗ₖ η) * Jᴴ) * Uᴴ) =
      Matrix.traceRight (hcFullSwap G v * (X ⊗ₖ η) * (hcFullSwap G v)ᴴ) := by
  have he := congrArg (fun T : MatrixMap (Reg n) (Reg n) ℂ => T X)
    (hcNativeWordStep_eq G v L hmem η)
  simpa only [hcNativeWordStep_apply,hcMixedEnvironmentStep_apply] using he

/-- Actual fair-bit event masses and the full native retry environment feed
actual word/discard updates. No source-error certificate is a premise. -/
theorem raw_actual_selected_map {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (selectorTrials h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (factoryTrials : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    (∑ v : Fin n,
      ((Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcSelectorRun n hn selectorTrials)
        (fun z => z.1=v)).toReal : ℂ) •
      hcGateDiscard (Ls v)
        (finiteCodeWordMatrix (hcGateWidth n (Ls v).length) (hcSwapFiniteWord v (Ls v)) *
          (hcGateFrame (Ls v) * (X ⊗ₖ factoryNativeEnvironment h A factoryTrials) *
            (hcGateFrame (Ls v))ᴴ) *
          (finiteCodeWordMatrix (hcGateWidth n (Ls v).length) (hcSwapFiniteWord v (Ls v)))ᴴ)) =
      hcSelectedMap G hn selectorTrials (factoryEnvironment h A factoryTrials) X := by
  have he := congrArg (fun T : MatrixMap (Reg n) (Reg n) ℂ => T X)
    (hcNativeSelectedMap_eq G hn Ls hmem selectorTrials h A hA factoryTrials)
  simpa only [hcNativeSelectedMap,LinearMap.sum_apply,LinearMap.smul_apply,
    hcNativeWordStep_apply,hcSelectorProbability] using he

/-- Integer schedule written literally. The paid loading discrepancy is to
the actual finite preheat; this is a system-only original-qsample target. -/
theorem raw_native_integer_controller {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w,G.degree w≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ=1)
    (ηload : ℝ)
    (hload : Matrix.traceNorm (ρ-hcFinitePreparedDensity G e hn u (u+v)
      (max 3 (Nat.clog 2 ((32*(((n*(u+v)) ⌈/⌉ (u+v-Δ*u))*
        Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum))*epsDen) ⌈/⌉ epsNum)))
      (((n*(u+v)) ⌈/⌉ (u+v-Δ*u))*Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)))/2≤ηload) :
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u))*Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)
    let h := max 3 (Nat.clog 2 ((32*k*epsDen) ⌈/⌉ epsNum))
    Matrix.traceNorm ((hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem
      u v h (by omega)) k).map ρ-outerProduct (hcRegisterQsample G ((u:ℝ)/v)))/2 ≤
      21*((epsNum:ℝ)/epsDen)/32+ηload := by
  exact hcNativeFiniteController_integer_budget G e Ls hmem Δ u v epsNum epsDen hdeg
    hn hu hv hslack hnum hden ρ hρ htρ ηload hload

end CouplingWarmStartNativeGraphRegression
