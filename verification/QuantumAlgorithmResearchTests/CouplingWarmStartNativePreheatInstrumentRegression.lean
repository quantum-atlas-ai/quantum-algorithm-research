import QuantumAlgorithmResearch.CouplingWarmStart.NativePreheatedController
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.Reflection.Basic
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder ENNReal
set_option autoImplicit false
namespace IndependentNativePreheatInstrument

theorem actual_selector_joint_cost (n : ℕ) (hn : 0<n) (L : ℕ) :
    (hcNativeSelectorPathLaw n hn L).map (fun p => (p.vertex,p.bitCost)) =
      hcSelectorRun n hn L := hcNativeSelectorPathLaw_joint n hn L

theorem actual_seed_joint_cost (n : ℕ) (hn : 0<n) (a d h : ℕ) :
    (hcNativePreheatSeedLaw n hn h).map (fun s =>
      ((s.vertex,decide ((bitVecEquiv h s.2).val<hcDyadicThreshold a d h)),s.1.bitCost+h)) =
        hcFiniteSeedRun n hn a d h := hcNativePreheatSeedLaw_joint n hn a d h

theorem actual_history_joint_cost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hm : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) :
    (hcNativePreheatPathLaw n hn h r).map (fun tr =>
      (hcNativePreheatTraceRun G Ls hm a d h tr (hcEmpty G),
       (tr.map HCNativePreheatSeed.bitCost).sum)) =
        hcListPreheatRun G Ls hm hn a d h r := hcNativePreheatPathLaw_joint G Ls hm hn a d h r

private def pathLs : Fin 3 → List (Fin 3) := ![[1],[0,2],[1]]
private def pathGraph : SimpleGraph (Fin 3) where
  Adj v w := w∈pathLs v
  symm := ⟨by
    intro v w hw
    fin_cases v <;> fin_cases w <;> simp_all [pathLs]⟩
  loopless := ⟨by
    intro v
    fin_cases v <;> decide⟩
private instance : DecidableRel pathGraph.Adj := fun v w =>
  inferInstanceAs (Decidable (w∈pathLs v))
private theorem pathMem (v w : Fin 3) : w∈pathLs v ↔ pathGraph.Adj v w := Iff.rfl
private def seed (v : Fin 3) : HCNativePreheatSeed 3 2 :=
  (⟨v,[fun i => Nat.testBit v.val (1-i.val)]⟩,fun _ => false)

-- With true coins, a newly occupied neighbor blocks the following update.
theorem chronological_blocked_forward :
    (hcNativePreheatTraceState pathGraph pathLs pathMem 1 2 2 [seed 0,seed 1]).val =
      (![true,false,false] : Reg 3) := by
  funext i
  fin_cases i <;> with_unfolding_all rfl

theorem chronological_blocked_reverse :
    (hcNativePreheatTraceState pathGraph pathLs pathMem 1 2 2 [seed 1,seed 0]).val =
      (![false,true,false] : Reg 3) := by
  funext i
  fin_cases i <;> with_unfolding_all rfl

theorem chronological_seed_bits_cost :
    hcNativePreheatTraceCost [seed 0,seed 1]=8 := by
  with_unfolding_all rfl


theorem exact_weighted_selector_joint (n : ℕ) (hn : 0<n) (L : ℕ)
    (f : HCNativeSelectorPath n → ℝ≥0∞) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (hcNativeSelectorPathLaw n hn L) f =
      ((hcNativeSelectorPaths n hn L).map (fun p => ((2 : ℝ≥0∞)^p.bitCost)⁻¹*f p)).sum :=
  hcNativeSelectorPathLaw_expectation n hn L f

theorem exact_weighted_history_joint (n : ℕ) (hn : 0<n) (h r : ℕ)
    (f : List (HCNativePreheatSeed n h) → ℝ≥0∞) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (hcNativePreheatPathLaw n hn h r) f =
      ((hcNativePreheatPaths n hn h r).map (fun tr =>
        ((2 : ℝ≥0∞)^hcNativePreheatTraceCost tr)⁻¹*f tr)).sum :=
  hcNativePreheatPathLaw_expectation n hn h r f

theorem grouping_keeps_both_outcome_and_cost {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hm : ∀ v w,w∈Ls v ↔ G.Adj v w) (hn : 0<n)
    (a d h r : ℕ) (x : HCConfig G) (c : ℕ) :
    ((hcNativePreheatPaths n hn h r).map (fun tr =>
      if hcNativePreheatTraceState G Ls hm a d h tr=x ∧ hcNativePreheatTraceCost tr=c
      then ((2 : ℝ≥0∞)^hcNativePreheatTraceCost tr)⁻¹ else 0)).sum =
        hcListPreheatRun G Ls hm hn a d h r (x,c) := by
  simpa only [Prod.mk.injEq] using hcNativePreheatPaths_joint G Ls hm hn a d h r (x,c)

theorem flattened_bits_have_actual_cost {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) :
    (tr.flatMap (fun s => s.1.draws.flatMap (fun bits => List.ofFn bits) ++ List.ofFn s.2)).length =
      (tr.map HCNativePreheatSeed.bitCost).sum := hcNativePreheatTraceBits_length tr

theorem actual_retained_complex_reference {I : Type} [Fintype I] [DecidableEq I]
    {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) (X : Matrix I I ℂ) :
    hcNativePreheatTraceOutput tr X = ((2 : ℂ)^(tr.map HCNativePreheatSeed.bitCost).sum)⁻¹ • X :=
  hcNativePreheatTraceOutput_eq tr X

theorem exact_four_primitive_counters {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) :
    hcNativeBill (hcNativePreheatTraceEvents tr) =
      let c := (tr.map HCNativePreheatSeed.bitCost).sum
      ⟨c,c,c,c,0,0,(if c=0 then 0 else 1)⟩ := hcNativePreheatTraceEvents_bill tr

-- h0 is a formal boundary. Python choose_vertex rejects trials=0.
private def h0seed : HCNativePreheatSeed 3 0 := (⟨0,[]⟩,ZeroStr 0)
theorem height_zero_full_coin :
    (hcNativePreheatTraceState pathGraph pathLs pathMem 1 1 0 [h0seed,h0seed]).val =
      (![true,false,false] : Reg 3) ∧
      hcNativePreheatTraceCost [h0seed,h0seed]=0 ∧
      hcNativePreheatTraceEvents [h0seed,h0seed]=[] := by
  refine ⟨?_,rfl,rfl⟩
  funext i
  fin_cases i <;> with_unfolding_all rfl


theorem imaginary_reference_survives_measured_history :
    (hcNativePreheatTraceOutput [seed 0,seed 1]
      (fun i j : Fin 2 => if i=0 ∧ j=1 then Complex.I else 0)) 0 1 = Complex.I/256 := by
  rw [hcNativePreheatTraceOutput_eq,chronological_seed_bits_cost]
  norm_num [Matrix.smul_apply]
  ring


theorem grouped_instrument_retains_complex_reference {n : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hm : ∀ v w,w∈Ls v ↔ G.Adj v w) (hn : 0<n)
    (a d h r : ℕ) (x : HCConfig G) (c : ℕ) (X : Matrix I I ℂ) :
    ((hcNativePreheatPaths n hn h r).map (fun tr =>
      if hcNativePreheatTraceState G Ls hm a d h tr=x ∧ hcNativePreheatTraceCost tr=c
      then hcNativePreheatTraceOutput tr X else 0)).sum =
        ((hcListPreheatRun G Ls hm hn a d h r (x,c)).toReal : ℂ) • X := by
  simpa only [hcNativePreheatJointOutput,Prod.mk.injEq] using
    hcNativePreheatJointOutput_eq G Ls hm hn a d h r (x,c) X

theorem actual_bit_instrument_supplies_original_preparation {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hm : ∀ v w,w∈Ls v ↔ G.Adj v w) (hn : 0<n)
    (a d h r : ℕ) (vs : List (Fin n)) :
    (∑ x : HCConfig G,
      (hcNativePreheatOutput G Ls hm hn a d h r x (1 : Matrix Unit Unit ℂ) () ()) •
      hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val) =
        hcNativeCoherentPreparedDensity G Ls hm hn a d h r vs := by
  change hcNativePreheatedPreparedDensity G Ls hm hn a d h r vs = _
  rw [hcNativePreheatedPreparedDensity_eq,hcNativePaidPreparedDensity_eq]


theorem decoded_preheat_prefix_pays_actual_history {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hm : ∀ v w,w∈Ls v ↔ G.Adj v w) (hn : 0<n)
    (a d h : ℕ) (vs : List (Fin n)) (pre : List (HCNativePreheatSeed n h))
    (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) :
    let c := hcNativePreheatTraceCost pre
    let x := (hcNativePreheatTraceState G Ls hm a d h pre).val
    let b := hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr)
    hcNativeBill (hcNativePreheatTraceEvents pre ++ hcNativePaidRunEvents Ls vs x h A tr) =
      ⟨c+b.gates,c+b.zeros,c+b.measurements,c+b.discards,b.net,b.low,b.high⟩ :=
  hcNativePreheatedRun_bill G Ls hm hn a d h vs pre A tr

-- Fresh measured preheat instruments, explicit zero loading/preparation, and
-- the original finite measured quantum run all occur in the literal target.
theorem whole_physical_integer_endpoint {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hm : ∀ v a,a∈Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v a b : ℕ) (hdeg : ∀ j,G.degree j≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hs : Δ*u<u+v)
    (ha : 0<a) (hb : 0<b) (hab : a<b) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v a b s
    let h := hcCoherentIntegerPrecision n Δ u v a b s
    Matrix.traceNorm (hcNativeMeasuredRunOutput hn Ls h h
      (factoryRationalThresholds u (u+v) h) (4*h) k
      (∑ x : HCConfig G,
        (hcNativePreheatOutput G Ls hm hn u (u+v) h k x (1 : Matrix Unit Unit ℂ) () ()) •
        hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val) -
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((a : ℝ)/b)/32 :=
  hcNativePreheatedController_integer_budget G e Ls hm hnd vs Δ u v a b hdeg hn hu hv hs ha hb hab

theorem whole_mean_and_every_actual_history_resources {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    let C := k*(h*Nat.clog 2 n+h)
    Matrix.traceNorm (hcNativePreheatedControllerOutput G Ls hmem hn u v h k k vs-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 ∧
    ∀ pre ∈ hcNativePreheatPaths n hn h k,
      hcNativePreheatTraceCost pre ≤ C ∧
      ∀ tr ∈ hcNativeMeasuredRunPaths n hn h (4*h) k,
      let b := hcNativeBill (hcNativePreheatedRunEvents G Ls hmem u (u+v) h vs pre
        (factoryRationalThresholds u (u+v) h) tr)
      b.gates ≤ C+n+vs.length*(32*Δ+19)+k*(h*Nat.clog 2 n+(4*h)*(140*h+10)+19+34*Δ) ∧
        b.zeros ≤ C+n+(Δ-2)+k*(h*Nat.clog 2 n+(4*h+1)*(2*h+2)+2*Δ+1) ∧
        b.measurements ≤ C+k*(h*Nat.clog 2 n+4*h) ∧
        b.discards+n=b.zeros ∧ b.net=n ∧ b.low=0 ∧
        b.high ≤ (n : ℤ)+max ((Δ-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*Δ+2)) :=
  hcNativePreheatedController_state_resources G e Ls hmem hnd vs Δ u v epsNum epsDen
    hdeg hn hu hv hslack hnum hden hsmall

theorem selector_joint_extra_cost_zero_vertex : hcSelectorRun 3 (by decide) 2 (0,4) = (1/8 : ℝ≥0∞) := by
  rw [← hcNativeSelectorPaths_joint 3 (by decide) 2 (0,4)]
  have hp : hcNativeSelectorPaths 3 (by decide) 2 =
      [⟨0,[(bitVecEquiv 2).symm 0]⟩,⟨1,[(bitVecEquiv 2).symm 1]⟩,
       ⟨2,[(bitVecEquiv 2).symm 2]⟩,⟨0,[(bitVecEquiv 2).symm 3,(bitVecEquiv 2).symm 0]⟩,
       ⟨1,[(bitVecEquiv 2).symm 3,(bitVecEquiv 2).symm 1]⟩,
       ⟨2,[(bitVecEquiv 2).symm 3,(bitVecEquiv 2).symm 2]⟩,
       ⟨0,[(bitVecEquiv 2).symm 3,(bitVecEquiv 2).symm 3]⟩] := by
    with_unfolding_all rfl
  rw [hp]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  norm_num [HCNativeSelectorPath.bitCost,h20,Prod.mk.injEq]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end IndependentNativePreheatInstrument

#print axioms IndependentNativePreheatInstrument.actual_selector_joint_cost
#print axioms IndependentNativePreheatInstrument.actual_seed_joint_cost
#print axioms IndependentNativePreheatInstrument.actual_history_joint_cost
#print axioms IndependentNativePreheatInstrument.chronological_blocked_forward
#print axioms IndependentNativePreheatInstrument.chronological_blocked_reverse
#print axioms IndependentNativePreheatInstrument.chronological_seed_bits_cost
#print axioms IndependentNativePreheatInstrument.exact_weighted_selector_joint
#print axioms IndependentNativePreheatInstrument.exact_weighted_history_joint
#print axioms IndependentNativePreheatInstrument.grouping_keeps_both_outcome_and_cost
#print axioms IndependentNativePreheatInstrument.flattened_bits_have_actual_cost
#print axioms IndependentNativePreheatInstrument.actual_retained_complex_reference
#print axioms IndependentNativePreheatInstrument.exact_four_primitive_counters
#print axioms IndependentNativePreheatInstrument.height_zero_full_coin
#print axioms IndependentNativePreheatInstrument.imaginary_reference_survives_measured_history
#print axioms IndependentNativePreheatInstrument.grouped_instrument_retains_complex_reference
#print axioms IndependentNativePreheatInstrument.actual_bit_instrument_supplies_original_preparation
#print axioms IndependentNativePreheatInstrument.decoded_preheat_prefix_pays_actual_history
#print axioms IndependentNativePreheatInstrument.whole_physical_integer_endpoint
#print axioms IndependentNativePreheatInstrument.whole_mean_and_every_actual_history_resources
#print axioms IndependentNativePreheatInstrument.selector_joint_extra_cost_zero_vertex
