import QuantumAlgorithmResearch.CouplingWarmStart.NativeRandomInstrument
import QuantumAlgorithmResearch.CouplingWarmStart.CoherentFiniteController
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.Reflection.Basic
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision

/-! Complete chronological measured quantum runs. Finite path lists denote
instruments, not an algorithm that enumerates outcomes or stores a trajectory.
The same trace supplies the actual unnormalized matrix and primitive events.
Initial loading/preheat/preparation, allocator and host contracts stay separate. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

abbrev HCNativeMeasuredChoice (n : ℕ) := HCNativeSelectorPath n × FactoryNativePath

def hcNativeMeasuredChoices (n : ℕ) (hn : 0<n) (selectorTrials factoryTrials : ℕ) :
    List (HCNativeMeasuredChoice n) :=
  (hcNativeSelectorPaths n hn selectorTrials).flatMap (fun p =>
    (factoryNativePaths factoryTrials).map (fun q => (p,q)))

/-- Append each last observed choice to the already executed prefix. -/
def hcNativeMeasuredRunPaths (n : ℕ) (hn : 0<n) (selectorTrials factoryTrials : ℕ) :
    ℕ → List (List (HCNativeMeasuredChoice n))
  | 0 => [[]]
  | m+1 => (hcNativeMeasuredRunPaths n hn selectorTrials factoryTrials m).flatMap (fun tr =>
      (hcNativeMeasuredChoices n hn selectorTrials factoryTrials).map (fun c => tr++[c]))

def hcNativeMeasuredTraceEvents {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) : List HCNativeEvent :=
  tr.flatMap (fun c => hcNativeMeasuredCallEvents Ls h A c.1 c.2)

private noncomputable def measuredChoiceOutput {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (c : HCNativeMeasuredChoice n)
    (X : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  hcNativeCostedCallOutput c.1.vertex (Ls c.1.vertex) h A c.2 (c.1.output X)

/-- Head first, with every unnormalized measurement branch retained. -/
noncomputable def hcNativeMeasuredTraceOutput {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) : List (HCNativeMeasuredChoice n) →
      Matrix (Reg n) (Reg n) ℂ → Matrix (Reg n) (Reg n) ℂ
  | [],X => X
  | c::tr,X => hcNativeMeasuredTraceOutput Ls h A tr (measuredChoiceOutput Ls h A c X)

theorem hcNativeMeasuredTraceOutput_append {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (a b : List (HCNativeMeasuredChoice n))
    (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredTraceOutput Ls h A (a++b) X =
      hcNativeMeasuredTraceOutput Ls h A b (hcNativeMeasuredTraceOutput Ls h A a X) := by
  induction a generalizing X with
  | nil => rfl
  | cons c a ih =>
    simpa only [List.cons_append,hcNativeMeasuredTraceOutput] using
      (ih (measuredChoiceOutput Ls h A c X))

/-- The complete actual measured quantum run, as an unconditional instrument. -/
noncomputable def hcNativeMeasuredRunOutput {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (selectorTrials h : ℕ) (A : Bool → ℕ)
    (factoryTrials m : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ((hcNativeMeasuredRunPaths n hn selectorTrials factoryTrials m).map
    (fun tr => hcNativeMeasuredTraceOutput Ls h A tr X)).sum

private theorem sum_flatMap {α M : Type} [AddCommMonoid M] (xs : List α) (f : α → List M) :
    (xs.flatMap f).sum=(xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem measuredChoices_sum {n : ℕ} (hn : 0<n) (Ls : Fin n → List (Fin n))
    (selectorTrials h : ℕ) (A : Bool → ℕ) (factoryTrials : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    ((hcNativeMeasuredChoices n hn selectorTrials factoryTrials).map
      (fun c => measuredChoiceOutput Ls h A c X)).sum =
      hcNativeMeasuredSelectedOutput hn Ls selectorTrials h A factoryTrials X := by
  simp only [hcNativeMeasuredChoices,List.map_flatMap,sum_flatMap,List.map_map,
    Function.comp_def,measuredChoiceOutput,hcNativeMeasuredSelectedOutput]

private theorem measuredRun_succ {n : ℕ} (hn : 0<n) (Ls : Fin n → List (Fin n))
    (selectorTrials h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (factoryTrials m : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredRunOutput hn Ls selectorTrials h A factoryTrials (m+1) X =
      hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials
        (hcNativeMeasuredRunOutput hn Ls selectorTrials h A factoryTrials m X) := by
  unfold hcNativeMeasuredRunOutput
  rw [hcNativeMeasuredRunPaths,List.map_flatMap,sum_flatMap]
  simp only [List.map_map,Function.comp_def,hcNativeMeasuredTraceOutput_append,
    hcNativeMeasuredTraceOutput]
  simp_rw [measuredChoices_sum,hcNativeMeasuredSelectedOutput_eq hn Ls selectorTrials h A hA]
  simpa only [List.map_map,Function.comp_def] using
    (map_list_sum (hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials)
    ((hcNativeMeasuredRunPaths n hn selectorTrials factoryTrials m).map
      (fun tr => hcNativeMeasuredTraceOutput Ls h A tr X))).symm

/-- Same exact rational thresholds/h/4h, all complex inputs, all m outcomes.
No success conditioning, loading/error oracle or supplied resource certificate. -/
theorem hcNativeMeasuredRunOutput_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w) (u v h : ℕ) (hd : 0<u+v)
    (m : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) m X =
      (hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd) m).map X := by
  induction m with
  | zero => simp [hcNativeMeasuredRunOutput,hcNativeMeasuredRunPaths,hcNativeMeasuredTraceOutput]
  | succ m ih =>
    rw [measuredRun_succ hn Ls h h _ (factoryRationalThresholds_le u (u+v) h hd (by omega)),ih]
    rfl


private def runBillZero : HCNativeBill := ⟨0,0,0,0,0,0,0⟩
private def runBillThen (a b : HCNativeBill) : HCNativeBill :=
  ⟨a.gates+b.gates,a.zeros+b.zeros,a.measurements+b.measurements,a.discards+b.discards,
    a.net+b.net,min a.low (a.net+b.low),max a.high (a.net+b.high)⟩
private def runEventBill : HCNativeEvent → HCNativeBill
  | .zero _ => ⟨0,1,0,0,1,0,1⟩
  | .gate _ => ⟨1,0,0,0,0,0,0⟩
  | .measure _ _ => ⟨0,0,1,0,0,0,0⟩
  | .discard _ => ⟨0,0,0,1,-1,-1,0⟩

-- These local fold equations are definitionally the original event ledger;
-- they add no separate fee record or public generic billing library.
private theorem runBill_cons (e : HCNativeEvent) (es : List HCNativeEvent) :
    hcNativeBill (e::es)=runBillThen (runEventBill e) (hcNativeBill es) := rfl

private theorem runBill_assoc (a b c : HCNativeBill) :
    runBillThen (runBillThen a b) c=runBillThen a (runBillThen b c) := by
  cases a; cases b; cases c
  simp only [runBillThen,add_assoc,add_min,add_max,min_assoc,max_assoc]

private theorem runBill_bounds (es : List HCNativeEvent) :
    (hcNativeBill es).low≤0 ∧ 0≤(hcNativeBill es).high := by
  cases es with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e es =>
    rw [runBill_cons]
    cases e <;> simp [runBillThen,runEventBill]

private theorem runBill_zero_left (b : HCNativeBill) (hl : b.low≤0) (hh : 0≤b.high) :
    runBillThen runBillZero b=b := by
  cases b
  simp_all [runBillThen,runBillZero]

private theorem runBill_append (a b : List HCNativeEvent) :
    hcNativeBill (a++b)=runBillThen (hcNativeBill a) (hcNativeBill b) := by
  induction a with
  | nil => exact (runBill_zero_left _ (runBill_bounds b).1 (runBill_bounds b).2).symm
  | cons e a ih =>
    change runBillThen (runEventBill e) (hcNativeBill (a++b))=_
    rw [ih]
    exact (runBill_assoc _ _ _).symm

/-- Actual maximum of the complete call-bank prefixes, empty trace included. -/
def hcNativeMeasuredTracePeak {n : ℕ} (Ls : Fin n → List (Fin n)) (h : ℕ)
    (tr : List (HCNativeMeasuredChoice n)) : ℤ :=
  tr.foldr (fun c p => max (max (factoryNativeWidth h : ℤ) (2*(Ls c.1.vertex).length+2)) p) 0

/-- Exact totals of the same primitive event trace. All temporary banks have
been ordinarily discarded at each call boundary; the retained data are external. -/
theorem hcNativeMeasuredTrace_bill {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) :
    hcNativeBill (hcNativeMeasuredTraceEvents Ls h A tr)=
      let G := (tr.map (fun c => c.1.bitCost+c.2.attempts*(factoryNativeAttemptWord h A).length+
        19+34*(Ls c.1.vertex).length)).sum
      let Z := (tr.map (fun c => c.1.bitCost+(c.2.attempts+(if c.2.fallsBack then 1 else 0))*
        factoryNativeWidth h+2*(Ls c.1.vertex).length+1)).sum
      let M := (tr.map (fun c => c.1.bitCost+c.2.attempts)).sum
      ⟨G,Z,M,Z,0,0,hcNativeMeasuredTracePeak Ls h tr⟩ := by
  induction tr with
  | nil => rfl
  | cons c tr ih =>
    change hcNativeBill (hcNativeMeasuredCallEvents Ls h A c.1 c.2 ++
      hcNativeMeasuredTraceEvents Ls h A tr)=_
    rw [runBill_append,hcNativeMeasuredCall_bill,ih]
    simp only [List.map_cons,List.sum_cons,hcNativeMeasuredTracePeak,List.foldr_cons]
    simp [runBillThen]

theorem hcNativeMeasuredRunPaths_length (n : ℕ) (hn : 0<n)
    (selectorTrials factoryTrials m : ℕ) (tr : List (HCNativeMeasuredChoice n))
    (hp : tr∈hcNativeMeasuredRunPaths n hn selectorTrials factoryTrials m) : tr.length=m := by
  induction m generalizing tr with
  | zero =>
    simp only [hcNativeMeasuredRunPaths,List.mem_singleton] at hp
    subst tr
    rfl
  | succ m ih =>
    simp only [hcNativeMeasuredRunPaths,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨xs,hxs,c,_,rfl⟩ := hp
    simp [ih xs hxs]

theorem hcNativeMeasuredRunPaths_choices (n : ℕ) (hn : 0<n)
    (selectorTrials factoryTrials m : ℕ) (tr : List (HCNativeMeasuredChoice n))
    (hp : tr∈hcNativeMeasuredRunPaths n hn selectorTrials factoryTrials m)
    (c : HCNativeMeasuredChoice n) (hc : c∈tr) :
    c.1∈hcNativeSelectorPaths n hn selectorTrials ∧ c.2∈factoryNativePaths factoryTrials := by
  induction m generalizing tr with
  | zero =>
    simp only [hcNativeMeasuredRunPaths,List.mem_singleton] at hp
    subst tr
    simp at hc
  | succ m ih =>
    simp only [hcNativeMeasuredRunPaths,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨xs,hxs,last,hlast,rfl⟩ := hp
    simp only [List.mem_append,List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih xs hxs hc
    · obtain ⟨p,hp,q,hq,he⟩ := (by
        simpa only [hcNativeMeasuredChoices,List.mem_flatMap,List.mem_map] using hlast)
      cases he
      exact ⟨hp,hq⟩


/-- Uniform bank bound with an exact zero peak on the empty trace supplied
by the fold definition. It does not multiply live memory by the call count. -/
theorem hcNativeMeasuredTracePeak_le {n : ℕ} (Ls : Fin n → List (Fin n))
    (h D : ℕ) (hD : ∀ v,(Ls v).length ≤ D) (tr : List (HCNativeMeasuredChoice n)) :
    hcNativeMeasuredTracePeak Ls h tr ≤ max (factoryNativeWidth h : ℤ) (2*D+2) := by
  induction tr with
  | nil => exact (Int.natCast_nonneg (factoryNativeWidth h)).trans (le_max_left _ _)
  | cons c tr ih =>
    change max (max _ _) (hcNativeMeasuredTracePeak Ls h tr) ≤ _
    refine max_le (max_le_max le_rfl ?_) ih
    exact_mod_cast (show 2*(Ls c.1.vertex).length+2 ≤ 2*D+2 by have := hD c.1.vertex; omega)

private theorem sum_map_le_length_mul {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hb : ∀ x∈xs,f x ≤ B) : (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hb x (by simp)
    have hs := ih (fun y hy => hb y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Every actual measured m-call path has the same whole-quantum-phase hard
budgets. No expected-cost or successful-branch conditioning is used. -/
theorem hcNativeMeasuredRun_resource_bound {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (h : ℕ) (hh : 1 ≤ h) (A : Bool → ℕ)
    (selectorTrials factoryTrials D m : ℕ) (hD : ∀ v,(Ls v).length ≤ D)
    (tr : List (HCNativeMeasuredChoice n))
    (hp : tr∈hcNativeMeasuredRunPaths n hn selectorTrials factoryTrials m) :
    let b := hcNativeBill (hcNativeMeasuredTraceEvents Ls h A tr)
    b.gates ≤ m*(selectorTrials*Nat.clog 2 n+factoryTrials*(140*h+10)+19+34*D) ∧
      b.zeros ≤ m*(selectorTrials*Nat.clog 2 n+(factoryTrials+1)*(2*h+2)+2*D+1) ∧
      b.measurements ≤ m*(selectorTrials*Nat.clog 2 n+factoryTrials) ∧
      b.discards=b.zeros ∧ b.net=0 ∧ b.low=0 ∧ b.high ≤ max (2*h+2 : ℤ) (2*D+2) := by
  have hlen := hcNativeMeasuredRunPaths_length n hn selectorTrials factoryTrials m tr hp
  have hper (c : HCNativeMeasuredChoice n) (hc : c∈tr) :=
    hcNativeMeasuredCall_resource_bound hn Ls h hh A selectorTrials factoryTrials D hD c.1
      (hcNativeMeasuredRunPaths_choices n hn selectorTrials factoryTrials m tr hp c hc).1 c.2
      (hcNativeMeasuredRunPaths_choices n hn selectorTrials factoryTrials m tr hp c hc).2
  have hG := sum_map_le_length_mul tr
    (fun c => c.1.bitCost+c.2.attempts*(factoryNativeAttemptWord h A).length+
      19+34*(Ls c.1.vertex).length)
    (selectorTrials*Nat.clog 2 n+factoryTrials*(140*h+10)+19+34*D) (by
      intro c hc
      have hb := hper c hc
      rw [hcNativeMeasuredCall_bill] at hb
      exact hb.1)
  have hZ := sum_map_le_length_mul tr
    (fun c => c.1.bitCost+(c.2.attempts+(if c.2.fallsBack then 1 else 0))*
      factoryNativeWidth h+2*(Ls c.1.vertex).length+1)
    (selectorTrials*Nat.clog 2 n+(factoryTrials+1)*(2*h+2)+2*D+1) (by
      intro c hc
      have hb := hper c hc
      rw [hcNativeMeasuredCall_bill] at hb
      exact hb.2.1)
  have hM := sum_map_le_length_mul tr (fun c => c.1.bitCost+c.2.attempts)
    (selectorTrials*Nat.clog 2 n+factoryTrials) (by
      intro c hc
      have hb := hper c hc
      rw [hcNativeMeasuredCall_bill] at hb
      exact hb.2.2.1)
  rw [hlen] at hG hZ hM
  rw [hcNativeMeasuredTrace_bill]
  dsimp only
  refine ⟨hG,hZ,hM,rfl,rfl,rfl,?_⟩
  have ht := hcNativeMeasuredTracePeak_le Ls h D hD tr
  simpa only [factoryNativeWidth_eq h hh,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using ht

/-- The original computable coherent schedule now consumes the complete
actual measured standard-primitive quantum run. Preparation is the same actual
finite law/word/ordinary-discard input, with no free loading or warmness oracle. -/
theorem hcNativeMeasuredCoherentController_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a∈Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm
      (hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) k
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h k vs)-
          outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 := by
  dsimp only
  rw [hcNativeMeasuredRunOutput_eq G hn Ls hmem u v _ (by omega)]
  exact hcNativeCoherentController_integer_budget G e Ls hmem hnd vs Δ u v epsNum epsDen
    hdeg hn hu hv hslack hnum hden hsmall


/-- One source program supplies both the physical qsample error and every
realized quantum-phase primitive budget. Initial preparation costs are not
included in these quantum-phase counters; the prepared input is the actual one. -/
theorem hcNativeMeasuredCoherentController_state_resources {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a∈Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    ∀ tr∈hcNativeMeasuredRunPaths n hn h (4*h) k,
    Matrix.traceNorm
      (hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) k
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h k vs)-
          outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 ∧
      let b := hcNativeBill (hcNativeMeasuredTraceEvents Ls h (factoryRationalThresholds u (u+v) h) tr)
      b.gates ≤ k*(h*Nat.clog 2 n+(4*h)*(140*h+10)+19+34*Δ) ∧
        b.zeros ≤ k*(h*Nat.clog 2 n+(4*h+1)*(2*h+2)+2*Δ+1) ∧
        b.measurements ≤ k*(h*Nat.clog 2 n+4*h) ∧
        b.discards=b.zeros ∧ b.net=0 ∧ b.low=0 ∧ b.high ≤ max (2*h+2 : ℤ) (2*Δ+2) := by
  dsimp only
  intro tr htr
  refine ⟨hcNativeMeasuredCoherentController_integer_budget G e Ls hmem hnd vs
    Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden hsmall,?_⟩
  apply hcNativeMeasuredRun_resource_bound hn Ls _ (by
    have := (hcCoherentIntegerPrecision_error n Δ u v epsNum epsDen vs.toFinset.card hnum hden).1
    omega) _ _ _ Δ _ _ tr htr
  intro a
  rw [hcNeighborList_length_eq_degree G a (Ls a) (hmem a) (hnd a)]
  exact hdeg a

end QuantumAlgorithmResearch.CouplingWarmStart
