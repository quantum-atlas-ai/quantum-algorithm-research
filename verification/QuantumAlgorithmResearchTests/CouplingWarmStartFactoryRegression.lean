import QuantumAlgorithmResearch.CouplingWarmStart.FactorySource
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent consumers of the raw successful column, zero-probability
fallback, full-register source and repeated-call error. These do not claim
native compiler correctness or a reference-amplification identity. -/
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

-- Check the raw unitary column, rather than assuming a postselected vector.
example (h : ℕ) (A : Bool → ℕ) (hA : ∀ b, A b ≤ 2 ^ h) (b : Bool) :
    (ApplyGate (factoryUnprepareGate h * permMatrix (factoryComparator h A) *
      factoryPrepareGate h) (Qatlib.Foundations.PureStateMath.Ket (((false, ZeroStr h), false) : FactoryBasis h)))
        ((b, ZeroStr h), true) =
      (A b : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (2 * h + 1) := by
  have hc := factorySuccessVector_formula h A hA b
  simpa only [factorySuccessVector, factorySuccessSelection_apply,
    factoryAttemptState, factoryAttemptGate, factoryZero] using hc

-- No accepted column: all retries really end at the ordinary zero fallback.
example (h L : ℕ) : factoryRetryDensity h (fun _ => 0) L = outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := by
  have hv : factorySuccessVector h (fun _ => 0) = 0 := by
    funext b
    simpa using factorySuccessVector_formula h (fun _ => 0) (fun _ => Nat.zero_le _) b
  have hs : factorySuccessDensity h (fun _ => 0) = 0 := by
    rw [factorySuccessDensity_eq_outer, hv]
    ext i j
    simp [outerProduct]
  have hp : factorySuccessMass h (fun _ => 0) = 0 := by
    simp [factorySuccessMass, hs]
  induction L with
  | zero => rfl
  | succ L ih => simp [factoryRetryDensity, hs, hp, ih]

-- h=0 is a one-element reference; the endpoint threshold is still counted.
example (b : Bool) : factorySuccessVector 0 (fun _ => 1) b = (Real.sqrt 2 : ℂ)⁻¹ := by
  simpa using factorySuccessVector_formula 0 (fun _ => 1) (fun _ => by norm_num) b

example (h : ℕ) (A : Bool → ℕ) :
    factoryEnvironment h A 0 = outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := factoryEnvironment_zero h A

-- The actual relabeling sends false to 0 and true to 1, without dephasing.
example (h L : ℕ) (A : Bool → ℕ) :
    factoryEnvironment h A L 0 1 = factoryRetryDensity h A L false true := rfl

-- Arbitrary complex operators and vectors: the same source, no support premise.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    Matrix.traceRight (hcFullSwap G v * (X ⊗ₖ outerProduct q) * (hcFullSwap G v)ᴴ) =
      hcFullStep G v q X := by
  rw [← hcMixedEnvironmentStep_apply, hcMixedEnvironmentStep_pure]

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (neighbors : Fin n → List (Fin n))
    (hmem : ∀ v u, u ∈ neighbors v ↔ G.Adj v u) (v : Fin n) (q : Fin 2 → ℂ) :
    hcMixedEnvironmentStep G v (outerProduct q) = hcWordStep v (neighbors v) q :=
  hcMixedEnvironmentStep_pure_word G neighbors hmem v q

-- No legal-sector or product-input assumption is inserted by the consumer.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (h : ℕ) (A : Bool → ℕ) (L : ℕ)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (δ : ℝ) (m : ℕ)
    (henv : Matrix.traceNorm (factoryEnvironment h A L - outerProduct q) / 2 ≤ δ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h A L) m).map ρ -
        (hcFullRun (fun _ => hcFullAverageChannel G q hq hn) m).map ρ) / 2 ≤
      (m : ℝ) * δ := hcFactoryRun_error G hn h A L q hq δ m henv ρ hρ htρ

namespace FactoryRetryBoundary
private def A : Bool → ℕ := fun b => if b then 1 else 0

private theorem success_density : factorySuccessDensity 0 A =
    (1 / 2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket true) := by
  have hv (b : Bool) : factorySuccessVector 0 A b =
      if b then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
    have hb := factorySuccessVector_formula 0 A (fun b => by cases b <;> norm_num [A]) b
    cases b <;> simpa [A] using hb
  rw [factorySuccessDensity_eq_outer]
  ext b c
  cases b <;> cases c <;>
    simp [outerProduct, hv, Qatlib.Foundations.PureStateMath.Ket, inv_sqrt2_mul_self]

private theorem success_mass : factorySuccessMass 0 A = 1 / 2 := by
  simp [factorySuccessMass, success_density, Matrix.trace_smul,
    (outerProduct_density (normalized_ket true)).2]

-- The retained failure mass is essential: postselection would instead give |1>.
example (L : ℕ) : factoryEnvironment 0 A L =
    Matrix.diagonal ![(1 / 2 : ℂ) ^ L, 1 - (1 / 2 : ℂ) ^ L] := by
  have hr : factoryRetryDensity 0 A L =
      Matrix.diagonal (fun b => if b then 1 - (1 / 2 : ℂ) ^ L else (1 / 2 : ℂ) ^ L) := by
    induction L with
    | zero =>
      ext b c
      cases b <;> cases c <;> simp [factoryRetryDensity, outerProduct, Qatlib.Foundations.PureStateMath.Ket]
    | succ L ih =>
      rw [factoryRetryDensity, ih, success_density, success_mass]
      ext b c
      cases b <;> cases c <;>
        simp [outerProduct, Qatlib.Foundations.PureStateMath.Ket, pow_succ]
      <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [factoryEnvironment, hr, boolEquivFin2]
end FactoryRetryBoundary

namespace IndependentWarmAudit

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
  have h := ((Equiv.funUnique (Fin 1) Bool).symm.sum_comp f).symm
  simp only [Fintype.sum_bool] at h
  exact h

set_option maxHeartbeats 1000000 in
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

/-- At the double full-threshold endpoint the coherent label survives. A
computational-basis label measurement would instead erase this off-diagonal. -/
theorem double_full_threshold_coherence :
    factoryEnvironment 0 (fun _ => 1) 1 (0 : Fin 2) (1 : Fin 2) = (1 / 2 : ℂ) := by
  have hv (b : Bool) : factorySuccessVector 0 (fun _ => 1) b =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    simpa using factorySuccessVector_formula 0 (fun _ => 1) (by intro b; norm_num) b
  change (factoryRetryDensity 0 (fun _ => 1) 1) false true = _
  rw [factoryRetryDensity]
  simp only [Matrix.add_apply, Matrix.smul_apply, factoryRetryDensity]
  have hz : outerProduct (Qatlib.Foundations.PureStateMath.Ket false) false true = (0 : ℂ) := by
    simp [outerProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [hz, smul_zero, add_zero, factorySuccessDensity_eq_outer]
  change factorySuccessVector 0 (fun _ => 1) false *
    star (factorySuccessVector 0 (fun _ => 1) true) = _
  rw [hv, hv]
  simpa using inv_sqrt2_mul_self

end IndependentWarmAudit
