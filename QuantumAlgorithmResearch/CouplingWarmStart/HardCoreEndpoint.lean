import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreGibbs
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreSchedule
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# A graph-input consumer with proved stationary law and coalescence tail

The graph, positive fugacity and degree bound determine the actual shared
update, its Gibbs law, its original quantum lift and its survival bound. This
consumer no longer asks for CP, stationarity or a mixing envelope as input.
It is an exact mathematical update algorithm; per-call finite-bit errors and
total gate/controller costs remain separate implementation obligations.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators
set_option autoImplicit false
variable {n N : ℕ}

/-- Selecting a vertex uniformly and then its shared coin is the average of
the actual one-site kernels, with no alternative coupling. -/
theorem hcMarginal_eq_site_average (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (a i : Fin N) :
    hcMarginal G e (hcFugacityProbability lam) a i =
      (∑ v : Fin n, hcSiteMarginal G e lam v a i) / (n : ℝ) := by
  simp only [hcMarginal, grandMarginal, hcSeedProbability, hcSiteMarginal,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two,
    hcEncodedUpdate, hcSiteUpdate, hcCoinBit_zero, hcCoinBit_one,
    localBitProbability]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  norm_num
  split_ifs <;> ring

/-- The actual pair kernel is the uniform average of the same site couplings. -/
theorem hcCoupling_eq_site_average (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (a q : PairState N) :
    hcCoupling G e (hcFugacityProbability lam) a q =
      (∑ v : Fin n, hcSiteCoupling G e lam v a q) / (n : ℝ) := by
  simp only [hcCoupling, grandKernel, hcSeedProbability, hcSiteCoupling,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two,
    hcEncodedUpdate, hcSiteUpdate, hcCoinBit_zero, hcCoinBit_one,
    localBitProbability]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  norm_num
  split_ifs <;> ring

/-- The original full quantum lift, not merely its classical marginal, is the
uniform average of the original site lifts on arbitrary complex matrices. -/
theorem hcLift_eq_site_average (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (A : Operator N) :
    couplingLift (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) A =
      (1/(n : ℂ)) • ∑ v : Fin n, couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A := by
  ext i j
  simp only [couplingLift_apply, hcCoupling_eq_site_average G e lam,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The global source map is realized by choosing a vertex uniformly and
performing its Z-independent coherent local update. No source-equality premise
is supplied, and the equality is on the full complex matrix space. For `n=0`
the identity is algebraically zero=zero; the physical uniform-site channel
interpretation requires `n>0`, as in the channel and endpoint consumers. -/
theorem hcLift_eq_physical_average (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (A : Operator N) :
    couplingLift (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) A =
      (1/(n : ℂ)) • ∑ v : Fin n,
        (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
          (A.submatrix (e.trans (localSplit G v)).symm (e.trans (localSplit G v)).symm)).submatrix
            (e.trans (localSplit G v)) (e.trans (localSplit G v)) := by
  rw [hcLift_eq_site_average]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact hcSiteLift_eq_localSwapMap G e lam hlam v A

theorem hcMarginal_stationary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n) :
    hcMarginal G e (hcFugacityProbability lam) *ᵥ hcGibbsCode G e lam = hcGibbsCode G e lam := by
  ext a
  change (∑ i, hcMarginal G e (hcFugacityProbability lam) a i * hcGibbsCode G e lam i) = _
  simp_rw [hcMarginal_eq_site_average G e lam]
  have he : (∑ i : Fin N, ((∑ v : Fin n, hcSiteMarginal G e lam v a i)/(n : ℝ)) *
      hcGibbsCode G e lam i) =
      (∑ v : Fin n, ∑ i : Fin N, hcSiteMarginal G e lam v a i * hcGibbsCode G e lam i)/(n : ℝ) := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [he]
  have hsite (v : Fin n) : (∑ i, hcSiteMarginal G e lam v a i * hcGibbsCode G e lam i) =
      hcGibbsCode G e lam a := congrFun (hcSiteMarginal_stationary G e lam hlam v) a
  simp_rw [hsite]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [hnR]

/-- The graph/fugacity data determine a legal original channel; its CP is
constructed from actual source Kraus operators, not supplied by a certificate. -/
noncomputable def hcQuantumChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n) : QuantumChannel N N :=
  grandChannel (hcGibbsCode G e lam) (hcGibbsCode_pos G e lam hlam)
    (hcSeedProbability (hcFugacityProbability lam)) (hcEncodedUpdate G e)
    (hcSeedProbability_nonneg _ (hcFugacityProbability_pos lam hlam).le
      (hcFugacityProbability_lt_one lam hlam).le)
    (hcMarginal_stationary G e lam hlam hn)

/-- Exact two-stage quantum preparation with no assumed classical or quantum
mixing bound. The partition function occurs only in the output specification. -/
theorem hc_paid_preheat_exp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (x : Fin N) (r m : ℕ) :
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) m
        (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcMarginal G e (hcFugacityProbability lam))
          (classicalPointMass x) r)) - qsampleMatrix (hcGibbsCode G e lam)) / 2 ≤
      (n : ℝ)*Real.exp (-((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ))*(r : ℝ)) +
      (n : ℝ)*Real.exp (-((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ))*(m : ℝ)) := by
  let p := hcFugacityProbability lam
  have hp : 0 ≤ p := (hcFugacityProbability_pos lam hlam).le
  have hp1 : p ≤ 1 := (hcFugacityProbability_lt_one lam hlam).le
  exact grand_paid_preheat_linear (hcGibbsCode G e lam) (hcGibbsCode_pos G e lam hlam)
    (hcGibbsCode_sum G e lam hlam) (hcSeedProbability p) (hcEncodedUpdate G e)
    (hcSeedProbability_nonneg p hp hp1) (hcSeedProbability_sum p hn)
    (hcMarginal_stationary G e lam hlam hn) x r m _ _ (by positivity)
    (fun y => hc_survival_exp G e Δ hdeg p hp hp1 hn r x y)
    (hc_survival_exp G e Δ hdeg p hp hp1 hn m)

/-- A positive low-fugacity rate and a requested precision determine both
stage lengths explicitly. This does not claim a finite-bit logarithm compiler. -/
theorem hc_paid_preheat_at_budget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam)
    (ε : ℝ) (hε : 0 < ε) (x : Fin N) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) k
        (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcMarginal G e (hcFugacityProbability lam))
          (classicalPointMass x) k)) - qsampleMatrix (hcGibbsCode G e lam)) / 2 ≤ ε/2 := by
  dsimp only
  have h := hc_paid_preheat_exp G e lam hlam Δ hdeg hn x
    (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε)
    (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε)
  have hb := hcStageBudget_tail n hn ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    (div_pos hc (by exact_mod_cast hn)) hε
  linarith

/-- Finite implementation perturbations of this particular graph algorithm.
The only error assumptions concern the actual implemented per-call kernels,
channels and loaded state, not stationarity, CP or convergence certificates. -/
theorem hc_implemented_preheat_at_budget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam)
    (ε : ℝ) (hε : 0 < ε)
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (ηP ηT ηload : ℝ)
    (hclassicalStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ y : Fin N, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y)
        (fun i => hcMarginal G e (hcFugacityProbability lam) i y) ≤ ηP)
    (hquantumStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ X : Operator N, IsDensityOperator X →
        Matrix.traceNorm ((U j).map X - couplingLift (hcGibbsCode G e lam)
          (hcCoupling G e (hcFugacityProbability lam)) X) / 2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal
      (classicalRun S (classicalPointMass (e.symm (hcEmpty G)))
        (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε))) / 2 ≤ ηload) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun U k).map ρ - qsampleMatrix (hcGibbsCode G e lam)) / 2 ≤
      ε/2 + (k : ℝ)*ηP + (k : ℝ)*ηT + ηload := by
  let p := hcFugacityProbability lam
  let k := hcStageBudget n ((1-(Δ : ℝ)*p)/(n : ℝ)) ε
  have hp : 0 ≤ p := (hcFugacityProbability_pos lam hlam).le
  have hp1 : p ≤ 1 := (hcFugacityProbability_lt_one lam hlam).le
  have hbound := hc_survival_at_budget G e Δ hdeg p hp hp1 hn hc ε hε
  have hmain := implemented_paid_preheat_linear
    (hcGibbsCode G e lam) (hcGibbsCode_pos G e lam hlam) (hcGibbsCode_sum G e lam hlam)
    (hcMarginal G e p) (hcCoupling G e p) (hcCoupling_stochastic G e p hp hp1 hn)
    (grandKernel_first_marginal _ _) (grandKernel_second_marginal _ _)
    (grandKernel_diagonal_absorbing _ _) (hcMarginal_stationary G e lam hlam hn)
    (grandKernel_lift_completelyPositive _ _ _ (hcSeedProbability_nonneg p hp hp1))
    S hS U ρ hρ (e.symm (hcEmpty G)) k k (ε/4) (ε/4) ηP ηT ηload (by positivity)
    (hbound (e.symm (hcEmpty G))) hbound hclassicalStep hquantumStep hload
  dsimp only
  convert hmain using 1
  ring

end QuantumAlgorithmResearch.CouplingWarmStart
