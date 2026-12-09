import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreEndpoint
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict graph-input consumers: no assumed stationarity, CP, contraction or
survival envelope. The real-ceil budget below is not a finite-bit compiler. -/
open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (b : Fin 2) (x : HCConfig G) :
    localSplit G v (hcUpdate G v (boolEquivFin2.symm b) x) =
      localClassicalUpdate b (localSplit G v x) :=
  localSplit_conjugates_hcUpdate G v b x

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (x y : Fin n → Bool) :
    (∑ v, ((1-p)*hcDistance (hcRawUpdate G v false x) (hcRawUpdate G v false y) +
      p*hcDistance (hcRawUpdate G v true x) (hcRawUpdate G v true y))) / (n : ℝ) ≤
    (1-(1-(Δ : ℝ)*p)/(n : ℝ))*hcDistance x y :=
  hc_one_step_hamming_contraction G Δ hdeg p hp hp1 hn x y

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (A : Operator N) :
    let eLocal := e.trans (localSplit G v)
    let V := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := HCFreeContext G v) (B := HCBlockedContext G v) *
      Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := HCFreeContext G v) (B := HCBlockedContext G v)
        (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
    couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A =
      (Matrix.traceRight (V * A.submatrix eLocal.symm eLocal.symm * Vᴴ)).submatrix eLocal eLocal :=
  hcSiteLift_physical G e lam hlam v A

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n) :
    hcMarginal G e (hcFugacityProbability lam) *ᵥ hcGibbsCode G e lam = hcGibbsCode G e lam :=
  hcMarginal_stationary G e lam hlam hn

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam)
    (ε : ℝ) (hε : 0 < ε) (x : Fin N) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) k
        (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcMarginal G e (hcFugacityProbability lam))
          (classicalPointMass x) k)) - qsampleMatrix (hcGibbsCode G e lam)) / 2 ≤ ε/2 :=
  hc_paid_preheat_at_budget G e lam hlam Δ hdeg hn hc ε hε x

-- The global (not only marginal) original lift is the same uniform-site physical map.
example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (A : Operator N) :
    couplingLift (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) A =
      (1/(n : ℂ)) • ∑ v : Fin n,
        (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
          (A.submatrix (e.trans (localSplit G v)).symm (e.trans (localSplit G v)).symm)).submatrix
            (e.trans (localSplit G v)) (e.trans (localSplit G v)) :=
  hcLift_eq_physical_average G e lam hlam A

-- This error assumption concerns actual implemented calls, not a convergence certificate.
example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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
      ε/2 + (k : ℝ)*ηP + (k : ℝ)*ηT + ηload :=
  hc_implemented_preheat_at_budget G e lam hlam Δ hdeg hn hc ε hε S hS U ρ hρ
    ηP ηT ηload hclassicalStep hquantumStep hload

example (n : ℕ) (hn : 0 < n) (rate ε : ℝ)
    (hrate : 0 < rate) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((2 * hcStageBudget n rate ε : ℕ) : ℝ) <
      2 * Real.log (4*(n : ℝ)/ε) / rate + 2 :=
  hcStageBudget_two_stage_count n hn rate ε hrate hε hε1

namespace HardCoreRegression

abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤

-- An occupied neighbor blocks insertion; this is the literal graph update.
example : hcRawUpdate edgeGraph 1 true ![true, false] = ![true, false] := by
  funext i
  fin_cases i <;> decide

example : hcRawUpdate edgeGraph 0 false ![true, false] = ![false, false] := by
  funext i
  fin_cases i <;> decide

-- Empty and singleton graphs remain legal; n=0 is not a positive-rate sampler.
example : hcLegal (⊥ : SimpleGraph (Fin 0)) (fun _ => false) := hcLegal_zero _
example : hcLegal (⊥ : SimpleGraph (Fin 1)) ![true] := by decide

example : hcRawWeight (1/3) (![true, false] : Fin 2 → Bool) = 1/3 := by
  norm_num [hcRawWeight, Fin.prod_univ_two]

example : hcFugacityProbability (1/3) = 1/4 := by norm_num [hcFugacityProbability]

-- On the two-vertex edge, the worst one-disagreement pair attains 5/8 exactly.
example :
    (∑ v : Fin 2,
      ((1-(1/4 : ℝ))*hcDistance (hcRawUpdate edgeGraph v false ![false,false])
          (hcRawUpdate edgeGraph v false ![true,false]) +
        (1/4 : ℝ)*hcDistance (hcRawUpdate edgeGraph v true ![false,false])
          (hcRawUpdate edgeGraph v true ![true,false]))) / 2 = 5/8 := by
  norm_num [Fin.sum_univ_two, hcDistance, hcRawUpdate, hcFreeBit, hcFree,
    Fin.forall_fin_two, edgeGraph, SimpleGraph.top_adj]

example {N : ℕ} (e : Fin N ≃ HCConfig edgeGraph) (t : ℕ) (i j : Fin N) :
    survival (hcCoupling edgeGraph e (1/4)) t i j ≤ (2 : ℝ)*(5/8)^t := by
  have hd : ∀ v : Fin 2, edgeGraph.degree v ≤ 1 := by intro v; fin_cases v <;> decide
  have h := hc_survival_power edgeGraph e 1 hd (1/4) (by norm_num) (by norm_num)
    (by norm_num) t i j
  norm_num at h ⊢
  exact h

-- Empty-set initialization is literal, not an oracle for the stationary law.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    (hcEmpty G).val i = false := rfl

end HardCoreRegression

#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcLift_eq_physical_average
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hc_implemented_preheat_at_budget
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcStageBudget_two_stage_count
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hc_one_step_hamming_contraction
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hc_survival_exp
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcSiteLift_physical
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcMarginal_stationary
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hc_paid_preheat_at_budget
