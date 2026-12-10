import QuantumAlgorithmResearch.CouplingWarmStart.NativeMeasuredRun
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.Reflection.Basic
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.InstrumentCore.PovmBridge
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
namespace IndependentNativeMeasuredRun
private theorem basis_mixed_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (x : Reg n) (b : Fin 2) :
    hcMixedEnvironmentStep G v (outerProduct (Qatlib.Foundations.PureStateMath.Ket b)) (outerProduct (Qatlib.Foundations.PureStateMath.Ket x)) =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket ((hcFullSwapBasis G v (x,b)).1)) := by
  have ht : outerProduct (Qatlib.Foundations.PureStateMath.Ket x) ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket b) = outerProduct (Qatlib.Foundations.PureStateMath.Ket (x,b)) := by
    ext ⟨i,a⟩ ⟨j,c⟩
    by_cases hx : i=x <;> by_cases hy : j=x <;> by_cases ha : a=b <;> by_cases hc : c=b <;>
      simp [outerProduct,Qatlib.Foundations.PureStateMath.Ket,Matrix.kroneckerMap_apply,Prod.ext_iff,hx,hy,ha,hc]
  have hu := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct (hcFullSwap G v) (Qatlib.Foundations.PureStateMath.Ket (x,b))
  have hk : hcFullSwap G v *ᵥ Qatlib.Foundations.PureStateMath.Ket (x,b) = Qatlib.Foundations.PureStateMath.Ket (hcFullSwapBasis G v (x,b)) :=
    applyGate_permMatrix_ket (hcFullSwapBasis_involutive G v) (x,b)
  rw [hk] at hu
  rw [hcMixedEnvironmentStep_apply,ht,hu]
  generalize hcFullSwapBasis G v (x,b) = z
  rcases z with ⟨y,c⟩
  ext i j
  fin_cases c <;> simp [Matrix.traceRight,outerProduct,Qatlib.Foundations.PureStateMath.Ket,Prod.ext_iff,Fin.sum_univ_two]

private theorem environment_smul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (c : ℂ) (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcMixedEnvironmentStep G v (c • η) X = c • hcMixedEnvironmentStep G v η X := by
  simpa only [hcEnvironmentResponse_apply,hcMixedEnvironmentStep_apply] using
    (hcEnvironmentResponse X (hcFullSwap G v)).map_smul c η

private def edgeLs : Fin 2 → List (Fin 2) := ![[1],[0]]
private theorem edge_mem (v w : Fin 2) : w∈edgeLs v ↔ (⊤ : SimpleGraph (Fin 2)).Adj v w := by
  fin_cases v <;> fin_cases w <;> simp [edgeLs]

private def pureOneThreshold (b : Bool) : ℕ := if b then 2 else 0
private theorem threshold_bound : ∀ b,pureOneThreshold b≤2^1 := by
  intro b; cases b <;> norm_num [pureOneThreshold]

private theorem success_environment : FactoryNativePath.success.environment 1 pureOneThreshold =
    (1/2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)) := by
  ext i j
  change FactoryNativePath.success.output 1 pureOneThreshold
    (boolEquivFin2.symm i) (boolEquivFin2.symm j) = _
  rw [FactoryNativePath.output_success 1 _ threshold_bound,
    factorySuccessDensity_coefficient 1 _ threshold_bound]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply,outerProduct,Qatlib.Foundations.PureStateMath.Ket,pureOneThreshold,boolEquivFin2,map_ofNat]

private def selector (v : Fin 2) : HCNativeSelectorPath 2 :=
  ⟨v,[fun _ => decide (v.val=1)]⟩

private theorem selector_output (v : Fin 2) (X : Matrix (Reg 2) (Reg 2) ℂ) :
    (selector v).output X = (1/2 : ℂ) • X := by
  rw [HCNativeSelectorPath.output_eq]
  norm_num [selector,HCNativeSelectorPath.bitCost]

private theorem actual_one_call (v : Fin 2) (X : Matrix (Reg 2) (Reg 2) ℂ) :
    hcNativeCostedCallOutput v (edgeLs v) 1 pureOneThreshold .success ((selector v).output X) =
      (1/4 : ℂ) • hcMixedEnvironmentStep (⊤ : SimpleGraph (Fin 2)) v
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2))) X := by
  rw [selector_output,hcNativeCostedCallOutput,success_environment,
    hcNativeWordStep_eq (⊤ : SimpleGraph (Fin 2)) v (edgeLs v) (edge_mem v),
    map_smul,environment_smul,smul_smul]
  norm_num

private theorem first_zero_update :
    hcMixedEnvironmentStep (⊤ : SimpleGraph (Fin 2)) 0
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)))
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2))) =
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (![true,false] : Reg 2)) := by
  rw [basis_mixed_step]
  have h : (hcFullSwapBasis (⊤ : SimpleGraph (Fin 2)) 0 (ZeroStr 2,1)).1 =
      (![true,false] : Reg 2) := by
    funext i
    fin_cases i <;> simp [hcFullSwapBasis,hcFree,ZeroStr,boolEquivFin2]
  rw [h]

private theorem first_one_update :
    hcMixedEnvironmentStep (⊤ : SimpleGraph (Fin 2)) 1
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)))
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2))) =
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (![false,true] : Reg 2)) := by
  rw [basis_mixed_step]
  have h : (hcFullSwapBasis (⊤ : SimpleGraph (Fin 2)) 1 (ZeroStr 2,1)).1 =
      (![false,true] : Reg 2) := by
    funext i
    fin_cases i <;> simp [hcFullSwapBasis,hcFree,ZeroStr,boolEquivFin2]
  rw [h]

private theorem blocked_one_after_zero :
    hcMixedEnvironmentStep (⊤ : SimpleGraph (Fin 2)) 1
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)))
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (![true,false] : Reg 2))) =
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (![true,false] : Reg 2)) := by
  rw [basis_mixed_step]
  have hb : ¬ hcFree (⊤ : SimpleGraph (Fin 2)) 1 (![true,false] : Reg 2) := by
    intro hf
    have hh := hf 0 (by decide)
    norm_num at hh
  simp [hcFullSwapBasis,hb]

private theorem blocked_zero_after_one :
    hcMixedEnvironmentStep (⊤ : SimpleGraph (Fin 2)) 0
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)))
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (![false,true] : Reg 2))) =
        outerProduct (Qatlib.Foundations.PureStateMath.Ket (![false,true] : Reg 2)) := by
  rw [basis_mixed_step]
  have hb : ¬ hcFree (⊤ : SimpleGraph (Fin 2)) 0 (![false,true] : Reg 2) := by
    intro hf
    have hh := hf 1 (by decide)
    norm_num at hh
  simp [hcFullSwapBasis,hb]

private theorem actual_two_calls_forward :
    hcNativeCostedCallOutput (1 : Fin 2) (edgeLs 1) 1 pureOneThreshold .success
      ((selector 1).output (hcNativeCostedCallOutput 0 (edgeLs 0) 1 pureOneThreshold .success
        ((selector 0).output (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)))))) =
      (1/16 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (![true,false] : Reg 2)) := by
  rw [actual_one_call 1,actual_one_call 0,first_zero_update,map_smul,blocked_one_after_zero,smul_smul]
  norm_num

private theorem actual_two_calls_reverse :
    hcNativeCostedCallOutput (0 : Fin 2) (edgeLs 0) 1 pureOneThreshold .success
      ((selector 0).output (hcNativeCostedCallOutput 1 (edgeLs 1) 1 pureOneThreshold .success
        ((selector 1).output (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)))))) =
      (1/16 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (![false,true] : Reg 2)) := by
  rw [actual_one_call 0,actual_one_call 1,first_one_update,map_smul,blocked_zero_after_one,smul_smul]
  norm_num

-- A zero-call trace performs no preparation, factory, graph or measurement work.
theorem empty_trace_all_complex {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredTraceEvents Ls h A []=[] ∧
      hcNativeBill (hcNativeMeasuredTraceEvents Ls h A [])=(⟨0,0,0,0,0,0,0⟩ : HCNativeBill) ∧
      hcNativeMeasuredTracePeak Ls h []=0 ∧ hcNativeMeasuredTraceOutput Ls h A [] X=X :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem zero_calls_unconditional {n : ℕ} (hn : 0<n) (Ls : Fin n → List (Fin n))
    (S h : ℕ) (A : Bool → ℕ) (F : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredRunPaths n hn S F 0=[[]] ∧
      hcNativeMeasuredRunOutput hn Ls S h A F 0 X=X := by
  exact ⟨rfl,by simp [hcNativeMeasuredRunOutput,hcNativeMeasuredRunPaths,hcNativeMeasuredTraceOutput]⟩

theorem chronological_append {n : ℕ} (Ls : Fin n → List (Fin n)) (h : ℕ)
    (A : Bool → ℕ) (a b : List (HCNativeMeasuredChoice n)) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredTraceOutput Ls h A (a++b) X =
      hcNativeMeasuredTraceOutput Ls h A b (hcNativeMeasuredTraceOutput Ls h A a X) :=
  hcNativeMeasuredTraceOutput_append Ls h A a b X

-- These are full unnormalized outputs, with both selector and factory masses.
theorem noncommuting_forward_trace :
    hcNativeMeasuredTraceOutput edgeLs 1 pureOneThreshold
      [(selector 0,.success),(selector 1,.success)]
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2))) =
        (1/16 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (![true,false] : Reg 2)) := by
  change hcNativeCostedCallOutput (1 : Fin 2) (edgeLs 1) 1 pureOneThreshold .success
      ((selector 1).output (hcNativeCostedCallOutput 0 (edgeLs 0) 1 pureOneThreshold .success
        ((selector 0).output (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)))))) = _
  exact actual_two_calls_forward

theorem noncommuting_reverse_trace :
    hcNativeMeasuredTraceOutput edgeLs 1 pureOneThreshold
      [(selector 1,.success),(selector 0,.success)]
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2))) =
        (1/16 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (![false,true] : Reg 2)) := by
  change hcNativeCostedCallOutput (0 : Fin 2) (edgeLs 0) 1 pureOneThreshold .success
      ((selector 0).output (hcNativeCostedCallOutput 1 (edgeLs 1) 1 pureOneThreshold .success
        ((selector 1).output (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)))))) = _
  exact actual_two_calls_reverse

theorem exact_trace_bill {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) :
    hcNativeBill (hcNativeMeasuredTraceEvents Ls h A tr) =
      let gates := (tr.map (fun c => c.1.bitCost+c.2.attempts*(factoryNativeAttemptWord h A).length+
        19+34*(Ls c.1.vertex).length)).sum
      let zeros := (tr.map (fun c => c.1.bitCost+(c.2.attempts+(if c.2.fallsBack then 1 else 0))*
        factoryNativeWidth h+2*(Ls c.1.vertex).length+1)).sum
      let measurements := (tr.map (fun c => c.1.bitCost+c.2.attempts)).sum
      (⟨gates,zeros,measurements,zeros,0,0,hcNativeMeasuredTracePeak Ls h tr⟩ : HCNativeBill) :=
  hcNativeMeasuredTrace_bill Ls h A tr

private theorem one_bit_word_length : (factoryNativeAttemptWord 1 pureOneThreshold).length=21 := by
  simp only [factoryNativeAttemptWord,factoryNativePrefixWord,List.length_append,
    factoryHadamardWord_length]
  rw [factoryGoodFlagWord_length 1 (by decide)]
  have hc : (factoryComparatorWord 1 pureOneThreshold).length=1 := by with_unfolding_all rfl
  rw [hc]
  norm_num

theorem rare_prefixes_aggregate_peak :
    let Ls : Fin 3 → List (Fin 3) := ![[1],[0,2],[1]]
    let p : HCNativeSelectorPath 3 := ⟨1,[![true,true],![false,true]]⟩
    let r : HCNativeSelectorPath 3 := ⟨0,[![true,true],![true,true]]⟩
    hcNativeBill (hcNativeMeasuredTraceEvents Ls 1 pureOneThreshold
      [(p,.failure .success),(r,.failure (.failure .fallback))]) =
      (⟨232,36,12,36,0,0,6⟩ : HCNativeBill) := by
  dsimp only
  rw [hcNativeMeasuredTrace_bill,one_bit_word_length]
  norm_num [HCNativeSelectorPath.bitCost,FactoryNativePath.attempts,FactoryNativePath.fallsBack,
    factoryNativeWidth,hcNativeMeasuredTracePeak]

-- h0 is the formal extension only; Python factory_word requires h>=1.
theorem singleton_height_zero_peak_three :
    let Ls : Fin 1 → List (Fin 1) := ![[]]
    let p : HCNativeSelectorPath 1 := ⟨0,[ZeroStr 0]⟩
    hcNativeBill (hcNativeMeasuredTraceEvents Ls 0 (fun b => if b then 1 else 0)
      [(p,.success),(p,.success)]) = (⟨44,8,2,8,0,0,3⟩ : HCNativeBill) := by
  dsimp only
  rw [hcNativeMeasuredTrace_bill]
  have hg : (factoryNativeAttemptWord 0 (fun b => if b then 1 else 0)).length=3 := by
    with_unfolding_all rfl
  rw [hg]
  norm_num [HCNativeSelectorPath.bitCost,FactoryNativePath.attempts,FactoryNativePath.fallsBack,
    factoryNativeWidth,hcNativeMeasuredTracePeak]

theorem actual_path_length_and_choices (n : ℕ) (hn : 0<n) (S F m : ℕ)
    (tr : List (HCNativeMeasuredChoice n)) (ht : tr∈hcNativeMeasuredRunPaths n hn S F m)
    (c : HCNativeMeasuredChoice n) (hc : c∈tr) :
    tr.length=m ∧ c.1∈hcNativeSelectorPaths n hn S ∧ c.2∈factoryNativePaths F :=
  ⟨hcNativeMeasuredRunPaths_length n hn S F m tr ht,
    hcNativeMeasuredRunPaths_choices n hn S F m tr ht c hc⟩

theorem all_complex_unconditional_source {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w) (u v h : ℕ) (hd : 0<u+v)
    (m : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    ((hcNativeMeasuredRunPaths n hn h (4*h) m).map
      (fun tr => hcNativeMeasuredTraceOutput Ls h (factoryRationalThresholds u (u+v) h) tr X)).sum =
      (hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd) m).map X :=
  hcNativeMeasuredRunOutput_eq G hn Ls hmem u v h hd m X

theorem imaginary_whole_run {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (u v h : ℕ) (hd : 0<u+v) (m : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) m (Complex.I • X) =
      Complex.I • (hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd) m).map X := by
  rw [hcNativeMeasuredRunOutput_eq G hn Ls hmem u v h hd m]
  exact (hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd) m).map.map_smul Complex.I X

theorem every_actual_run_hard_budget {n : ℕ} (hn : 0<n) (Ls : Fin n → List (Fin n))
    (h : ℕ) (hh : 1≤h) (A : Bool → ℕ) (S F D m : ℕ) (hD : ∀ v,(Ls v).length≤D)
    (tr : List (HCNativeMeasuredChoice n)) (ht : tr∈hcNativeMeasuredRunPaths n hn S F m) :
    let b := hcNativeBill (hcNativeMeasuredTraceEvents Ls h A tr)
    b.gates ≤ m *(S*Nat.clog 2 n+F*(140*h+10)+19+34*D) ∧
      b.zeros ≤ m *(S*Nat.clog 2 n+(F+1)*(2*h+2)+2*D+1) ∧
      b.measurements ≤ m *(S*Nat.clog 2 n+F) ∧ b.discards=b.zeros ∧ b.net=0 ∧ b.low=0 ∧
      b.high ≤ max (2*h+2 : ℤ) (2*D+2) :=
  hcNativeMeasuredRun_resource_bound hn Ls h hh A S F D m hD tr ht


-- Actual finite preheat/X loading/native coherent preparation feeds the measured run.
theorem original_integer_fifteen_budget {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v a,a∈Ls v ↔ G.Adj v a) (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm
      (hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) k
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h k vs)-
          outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 :=
  hcNativeMeasuredCoherentController_integer_budget G e Ls hmem hnd vs Δ u v epsNum epsDen
    hdeg hn hu hv hslack hnum hden hsmall

-- The error is the unconditional mean error; only the resource conjunct depends on tr.
theorem original_mean_and_each_actual_trace_budget {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v a,a∈Ls v ↔ G.Adj v a) (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm
      (hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) k
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h k vs)-
          outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 ∧
      ∀ tr∈hcNativeMeasuredRunPaths n hn h (4*h) k,
      let b := hcNativeBill (hcNativeMeasuredTraceEvents Ls h (factoryRationalThresholds u (u+v) h) tr)
      b.gates ≤ k*(h*Nat.clog 2 n+(4*h)*(140*h+10)+19+34*Δ) ∧
        b.zeros ≤ k*(h*Nat.clog 2 n+(4*h+1)*(2*h+2)+2*Δ+1) ∧
        b.measurements ≤ k*(h*Nat.clog 2 n+4*h) ∧
        b.discards=b.zeros ∧ b.net=0 ∧ b.low=0 ∧ b.high ≤ max (2*h+2 : ℤ) (2*Δ+2) := by
  dsimp only
  constructor
  · exact hcNativeMeasuredCoherentController_integer_budget G e Ls hmem hnd vs Δ u v epsNum epsDen
      hdeg hn hu hv hslack hnum hden hsmall
  · intro tr htr
    exact (hcNativeMeasuredCoherentController_state_resources G e Ls hmem hnd vs Δ u v epsNum epsDen
      hdeg hn hu hv hslack hnum hden hsmall tr htr).2

#print axioms empty_trace_all_complex
#print axioms zero_calls_unconditional
#print axioms chronological_append
#print axioms noncommuting_forward_trace
#print axioms noncommuting_reverse_trace
#print axioms exact_trace_bill
#print axioms rare_prefixes_aggregate_peak
#print axioms singleton_height_zero_peak_three
#print axioms actual_path_length_and_choices
#print axioms all_complex_unconditional_source
#print axioms imaginary_whole_run
#print axioms every_actual_run_hard_budget
#print axioms original_integer_fifteen_budget
#print axioms original_mean_and_each_actual_trace_budget
end IndependentNativeMeasuredRun
