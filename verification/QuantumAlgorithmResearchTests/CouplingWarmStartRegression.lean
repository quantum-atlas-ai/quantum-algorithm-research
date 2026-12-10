import QuantumAlgorithmResearch.CouplingWarmStart.Consumers
import QuantumAlgorithmResearch.CouplingWarmStart.LocalSource
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.PureTargetEntrywiseBound
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict consumers retain the full source lift, PSD, normalization, classical
survival, and implementation-error hypotheses. No output-error certificate is
substituted for the source coupling calculation. -/

open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false

example {I : Type} [Fintype I] [DecidableEq I]
    (v : Qatlib.Foundations.PureStateMath.QState I) (σ : Matrix I I ℂ) (s : ℝ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hσ : σ.PosSemidef)
    (htr : Matrix.trace σ = 1) (hs : 0 ≤ s)
    (hreal : ∀ i j, ((outerProduct v - σ) i j).im = 0)
    (hnonneg : ∀ i j, 0 ≤ ((outerProduct v - σ) i j).re)
    (hbound : ∀ i j, ((outerProduct v - σ) i j).re ≤ s * ‖v i‖ * ‖v j‖) :
    Matrix.traceNorm (outerProduct v - σ) / 2 ≤ s :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.PureTargetEntrywiseBound.halfTraceDistance_outerProduct_sub_le_of_entrywise v σ s hv hσ htr hs hreal hnonneg hbound

example {N : ℕ} (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m (stationaryDiagonal π) - qsampleMatrix π) / 2 ≤ s :=
  stationary_diagonal_linear_trace_bound π hπ hπSum C hC hCP hstat m s hs hsurvival

example {N : ℕ} (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (S : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) (s η ηload : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s)
    (hload : Matrix.traceNorm (ρ - Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal p) / 2 ≤ ηload)
    (hstep : ∀ j < m, ∀ X : Operator N, IsDensityOperator X →
      Matrix.traceNorm ((S j).map X - couplingLift π C X) / 2 ≤ η) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S m).map ρ - qsampleMatrix π) / 2 ≤
      Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p π + s + ηload + (m : ℝ) * η :=
  paid_coupling_implemented_bound π hπ hπSum C hC hCP hstat p hp hpSum S ρ hρ
    m s η ηload hs hsurvival hload hstep

example {N : ℕ} (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C D : CouplingMatrix N) :
    couplingLift π (C * D) = (couplingLift π D).comp (couplingLift π C) :=
  couplingLift_mul π hπ C D

example {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (hP : P ∈ Matrix.colStochastic ℝ (Fin N))
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (η : ℝ) (r : ℕ)
    (hstep : ∀ j < r, ∀ x, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i x) (fun i => P i x) ≤ η) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (classicalRun S p r) (P^r *ᵥ p) ≤ (r : ℝ)*η :=
  classicalRun_error P hP S hS p hp hpSum η r hstep

namespace CouplingWarmStartRegression

noncomputable def uniformTwo : Fin 2 → ℝ := fun _ => 1/2
noncomputable def resetPair : CouplingMatrix 2 := fun q _ => if q.1 = q.2 then 1/2 else 0

example : ∀ i, 0 < uniformTwo i := by intro i; norm_num [uniformTwo]
example : (∑ i, uniformTwo i) = 1 := by norm_num [uniformTwo, Fin.sum_univ_two]

-- A full reset coalesces in one step, including off-diagonal input pairs.
example : survival resetPair 1 0 1 = 0 := by
  norm_num [survival, resetPair, Fintype.sum_prod_type, Fin.sum_univ_two]

-- The quantum stationary-diagonal output is the actual coherent qsample,
-- verified entrywise from the original lift, not from an assumed output field.
example : couplingIterate uniformTwo resetPair 1 (stationaryDiagonal uniformTwo) =
    qsampleMatrix uniformTwo := by
  ext i j
  rw [iterate_stationaryDiagonal_apply uniformTwo (by intro a; norm_num [uniformTwo])]
  norm_num [resetPair, Fin.sum_univ_two, qsampleMatrix]

-- Identity lift preserves imaginary coherences as well as classical states.
example (A : Operator 2) :
    couplingIterate uniformTwo (1 : CouplingMatrix 2) 1 A = A := by
  simp [couplingIterate, couplingLift_one uniformTwo (by intro i; norm_num [uniformTwo])]

example : Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (![1, 0] : Fin 2 → ℝ) ![1/4, 3/4] = 3/4 := by
  norm_num [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV, Fin.sum_univ_two]

example : Matrix.traceNorm (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (![1, 0] : Fin 2 → ℝ) -
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal ![1/4, 3/4]) / 2 = 3/4 := by
  rw [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_halfTrace]
  norm_num [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV, Fin.sum_univ_two]

-- Zero calls have no accumulated implementation error, even for coherent input.
example (S : ℕ → QuantumChannel 2 2) (ρ : Operator 2) :
    (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S 0).map ρ = ρ := rfl

end CouplingWarmStartRegression

-- Complete two-stage consumer: both convergence terms are classical survival
-- bounds on this C, not assumed classical mixing or quantum output bounds.
example {N : ℕ}
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hfst : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (hsnd : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (hstat : P *ᵥ π = π) (hCP : CompletelyPositive (couplingLift π C))
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (x : Fin N) (r m : ℕ) (sr sm ηP ηT ηload : ℝ) (hsm : 0 ≤ sm)
    (hclassical : ∀ y : Fin N, survival C r x y ≤ sr)
    (hquantum : ∀ i j : Fin N, survival C m i j ≤ sm)
    (hclassicalStep : ∀ j < r, ∀ y : Fin N,
      Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y) (fun i => P i y) ≤ ηP)
    (hquantumStep : ∀ j < m, ∀ X : Operator N, IsDensityOperator X →
      Matrix.traceNorm ((U j).map X - couplingLift π C X) / 2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun S (classicalPointMass x) r)) / 2 ≤ ηload) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun U m).map ρ - qsampleMatrix π) / 2 ≤
      sr + sm + (r : ℝ)*ηP + (m : ℝ)*ηT + ηload :=
  implemented_paid_preheat_linear π hπ hπSum P C hC hfst hsnd habs hstat hCP
    S hS U ρ hρ x r m sr sm ηP ηT ηload hsm hclassical hquantum hclassicalStep hquantumStep hload

/- The local source contract is a matrix equality for all context weights;
   weights cancel instead of being supplied through a stationary-table oracle. -/
example {F B : Type} [DecidableEq F] [DecidableEq B]
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (e : Fin 2) :
    localSourceKraus p wF wB e = Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) e :=
  localSourceKraus_eq_localSwapKraus p wF wB hp hp1 hwF hwB e

example {F B : Type} [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) :
    (localSourceMap p wF wB).IsCompletelyPositive ∧
    (localSourceMap p wF wB).IsTracePreserving ∧
    ∀ A : Matrix (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) ℂ,
      localSourceMap p wF wB A = Matrix.traceRight
        ((Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := F) (B := B) *
            Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p)) * A *
          (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := F) (B := B) *
            Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p))ᴴ) :=
  localSourceMap_physical_consumer p wF wB hp hp1 hwF hwB

-- A genuinely nonzero free/blocked coherence, which flag measurement would erase.
example :
    Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (F := Unit) (B := Unit) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (1/4))
      (Matrix.single (Sum.inl ((), 0)) (Sum.inr ()) 1)
      (Sum.inl ((), 0)) (Sum.inr ()) = (3/4 : ℂ) := by
  rw [Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap_free_blocked]
  simp only [Matrix.smul_apply, Matrix.vecMulVec, smul_eq_mul, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment,
    Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localFreeVector, ↓reduceIte, Qatlib.Foundations.PureStateMath.Ket, Pi.star_apply]
  norm_num
  have hsqrt : (Real.sqrt (3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt4 : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    exact_mod_cast (show Real.sqrt (4 : ℝ) = 2 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num)
  rw [hsqrt4]
  calc
    _ = (Real.sqrt (3 : ℝ) : ℂ)^2 / 4 := by ring
    _ = 3/4 := by rw [hsqrt]

-- Deterministic endpoints remain physical even though source ratios require 0<p<1.
example : Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment 0) := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized 0 (by norm_num) (by norm_num)
example : Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment 1) := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized 1 (by norm_num) (by norm_num)

example {N : ℕ} {R : Type*} [Fintype R]
    (π : Fin N → ℝ) (w : R → ℝ) (F : R → Fin N → Fin N) (hw : ∀ k, 0 ≤ w k) :
    couplingLift π (grandKernel w F) = ∑ k : R, conjBranch (sourceGrandKraus π w F k) :=
  couplingLift_grandKernel_eq_kraus π w F hw

-- The Fin-coordinate lift is the same physical map, not an unrelated isomorphic channel.
example {N : ℕ} {F B : Type} [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
    (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z)
    (A : Operator N) :
    couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p) A =
      (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) (A.submatrix e.symm e.symm)).submatrix e e :=
  localEncodedLift_eq_localSwapMap e p wF wB hp hp1 hwF hwB A

#print axioms QuantumAlgorithmResearch.CouplingWarmStart.localEncodedLift_physical
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.localSourceMap_physical_consumer
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.grandKernel_lift_completelyPositive
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.implemented_paid_preheat_linear
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.stationary_diagonal_linear_trace_bound
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.paid_coupling_implemented_bound
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.classicalRun_error
