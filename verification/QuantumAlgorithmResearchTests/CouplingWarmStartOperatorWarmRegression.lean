import QuantumAlgorithmResearch.CouplingWarmStart.OperatorWarm
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.CouplingWarmStartOperatorWarmRegression

private theorem half_complex_nonneg : 0 ≤ (1/2 : ℂ) := by
  norm_num [Complex.le_def]

noncomputable def uniform : Fin 2 → ℝ := fun _ => 1/2
noncomputable def imaginaryDensity : Operator 2 :=
  (1/2 : ℂ) • outerProduct (![1,Complex.I] : Fin 2 → ℂ)

theorem imaginary_density : IsDensityOperator imaginaryDensity := by
  constructor
  · exact (outerProduct_posSemidef _).smul half_complex_nonneg
  · norm_num [imaginaryDensity,outerProduct,Matrix.trace,Fin.sum_univ_two]

theorem imaginary_same_diagonal (i : Fin 2) : imaginaryDensity i i=(uniform i : ℂ) := by
  fin_cases i <;> norm_num [imaginaryDensity,outerProduct,uniform]

theorem imaginary_warm_two :
    ((2 : ℂ) • stationaryDiagonal uniform-imaginaryDensity).PosSemidef := by
  have he : (2 : ℂ) • stationaryDiagonal uniform-imaginaryDensity=
      (1/2 : ℂ) • outerProduct (![1,-Complex.I] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stationaryDiagonal,uniform,imaginaryDensity,outerProduct,Matrix.smul_apply]
  rw [he]
  exact (outerProduct_posSemidef _).smul half_complex_nonneg

theorem imaginary_not_warm_one :
    ¬(stationaryDiagonal uniform-imaginaryDensity).PosSemidef := by
  intro hp
  have he := hp.dotProduct_mulVec_nonneg (![1,Complex.I] : Fin 2 → ℂ)
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    stationaryDiagonal,uniform,imaginaryDensity,outerProduct,Matrix.smul_apply] at he
  ring_nf at he
  norm_num [Complex.le_def] at he


/-- Literal same-source endpoint. Every off-diagonal entry is included in the
input PSD-order hypothesis; no diagonal-only or reference-tail certificate. -/
theorem raw_operator_warm_endpoint {N : ℕ}
    (π : Fin N → ℝ) (hπ : ∀ i,0<π i) (hπSum : ∑ i,π i=1)
    (C : CouplingMatrix N) (hC : C∈Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N,π i*C (a,b) (i,i)=if a=b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (K : ℝ) (hK : 0 ≤ K)
    (hwarm : ((K : ℂ)•stationaryDiagonal π-ρ).PosSemidef)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsurvival : ∀ i j : Fin N,survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ-qsampleMatrix π)/2 ≤ Real.sqrt (K*s) := by
  exact operator_warm_coupling_trace_bound π hπ hπSum C hC hCP hstat ρ hρ K hK hwarm
    m s hs hsurvival

/-- The projection upper bound deliberately permits non-density inputs; this
must not be confused with a trace-distance theorem without density premises. -/
theorem raw_projection_endpoint {N : ℕ}
    (π : Fin N → ℝ) (hπ : ∀ i,0<π i) (hπSum : ∑ i,π i=1)
    (C : CouplingMatrix N) (hC : C∈Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N,π i*C (a,b) (i,i)=if a=b then π a else 0)
    (ρ : Operator N) (K : ℝ) (hK : 0 ≤ K)
    (hwarm : ((K : ℂ)•stationaryDiagonal π-ρ).PosSemidef)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsurvival : ∀ i j : Fin N,survival C m i j ≤ s) :
    (Matrix.trace ((1-qsampleMatrix π)*couplingIterate π C m ρ)).re ≤ K*s := by
  exact operator_warm_coupling_projection_bound π hπ hπSum C hC hCP hstat ρ K hK hwarm
    m s hs hsurvival

/-- Paid imperfect calls and loading are separate from the full coherent
operator-warm reference. Their errors concern the actual source lift. -/
theorem raw_implemented_endpoint {N : ℕ}
    (π : Fin N → ℝ) (hπ : ∀ i,0<π i) (hπSum : ∑ i,π i=1)
    (C : CouplingMatrix N) (hC : C∈Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N,π i*C (a,b) (i,i)=if a=b then π a else 0)
    (σ : Operator N) (hσ : IsDensityOperator σ) (K : ℝ) (hK : 0 ≤ K)
    (hwarm : ((K : ℂ)•stationaryDiagonal π-σ).PosSemidef)
    (S : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) (s η ηload : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N,survival C m i j ≤ s)
    (hload : Matrix.traceNorm (ρ-σ)/2 ≤ ηload)
    (hstep : ∀ j < m,∀ X : Operator N,IsDensityOperator X →
      Matrix.traceNorm ((S j).map X-couplingLift π C X)/2 ≤ η) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S m).map ρ-qsampleMatrix π)/2 ≤
      Real.sqrt (K*s)+ηload+(m : ℝ)*η := by
  exact operator_warm_implemented_bound π hπ hπSum C hC hCP hstat σ hσ K hK hwarm
    S ρ hρ m s η ηload hs hsurvival hload hstep

/-- A genuinely imaginary off-diagonal density consumes the theorem for the
same actual C. This cannot elaborate under a real-only/diagonal-only theorem. -/
theorem actual_imaginary_endpoint (C : CouplingMatrix 2)
    (hC : C∈Matrix.colStochastic ℝ (PairState 2))
    (hCP : CompletelyPositive (couplingLift uniform C))
    (hstat : ∀ a b : Fin 2, ∑ i : Fin 2,uniform i*C (a,b) (i,i)=if a=b then uniform a else 0)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsurvival : ∀ i j : Fin 2,survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate uniform C m imaginaryDensity-qsampleMatrix uniform)/2 ≤
      Real.sqrt (2*s) := by
  exact operator_warm_coupling_trace_bound uniform (by intro i; norm_num [uniform])
    (by norm_num [uniform,Fin.sum_univ_two]) C hC hCP hstat imaginaryDensity imaginary_density
    2 (by norm_num) imaginary_warm_two m s hs hsurvival

private noncomputable def oneLaw : Fin 1 → ℝ := fun _ => 1
private noncomputable def oneCoupling : CouplingMatrix 1 := 1
private theorem one_lift : couplingLift oneLaw oneCoupling=LinearMap.id := by
  ext A i j
  fin_cases i; fin_cases j
  norm_num [couplingLift_apply,oneLaw,oneCoupling,stationaryWeight,stationaryAmplitude,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.one_apply]

/-- Zero-survival at every m, including m=0, and dimension one are genuine
source boundary cases, not special output hypotheses. -/
theorem one_point_all_m_zero_tail (m : ℕ) :
    Matrix.traceNorm
      (couplingIterate oneLaw oneCoupling m (stationaryDiagonal oneLaw)-qsampleMatrix oneLaw)/2 ≤ 0 := by
  have hC : oneCoupling∈Matrix.colStochastic ℝ (PairState 1) :=
    (Matrix.colStochastic ℝ (PairState 1)).one_mem
  have hCP : CompletelyPositive (couplingLift oneLaw oneCoupling) := by
    rw [one_lift]
    exact (Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 1).completelyPositive
  have hstat : ∀ a b : Fin 1,∑ i : Fin 1,oneLaw i*oneCoupling (a,b) (i,i)=
      if a=b then oneLaw a else 0 := by
    intro a b
    fin_cases a; fin_cases b
    norm_num [oneLaw,oneCoupling,Fin.sum_univ_succ,Matrix.one_apply]
  have he := operator_warm_coupling_trace_bound oneLaw (by intro i; norm_num [oneLaw])
    (by norm_num [oneLaw,Fin.sum_univ_succ]) oneCoupling hC hCP hstat
    (stationaryDiagonal oneLaw) (stationaryDiagonal_density oneLaw (by intro i; norm_num [oneLaw])
      (by norm_num [oneLaw,Fin.sum_univ_succ])) 1 (by norm_num)
    (by simp only [Complex.ofReal_one,one_smul,sub_self]; exact Matrix.PosSemidef.zero)
    m 0 (by norm_num) (by
      intro i j
      fin_cases i; fin_cases j
      simp [survival,oneCoupling,Fintype.sum_prod_type])
  simpa using he

/-- K=0 is a nonvacuous boundary for the projection-only theorem on a
negative input. Such an input cannot be passed to its density trace consumer. -/
theorem zero_K_negative_projection {N : ℕ}
    (π : Fin N → ℝ) (hπ : ∀ i,0<π i) (hπSum : ∑ i,π i=1)
    (C : CouplingMatrix N) (hC : C∈Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N,π i*C (a,b) (i,i)=if a=b then π a else 0)
    (m : ℕ) :
    (Matrix.trace ((1-qsampleMatrix π)*couplingIterate π C m (-stationaryDiagonal π))).re ≤ 0 := by
  have hwarm : ((0 : ℂ)•stationaryDiagonal π-(-stationaryDiagonal π)).PosSemidef := by
    simpa using (stationaryDiagonal_density π (fun i => (hπ i).le) hπSum).1
  have he := operator_warm_coupling_projection_bound π hπ hπSum C hC hCP hstat
    (-stationaryDiagonal π) 0 (by norm_num) hwarm m 1 (by norm_num)
    (survival_le_one C hC m)
  simpa using he

end QuantumAlgorithmResearchTests.CouplingWarmStartOperatorWarmRegression
