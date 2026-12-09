import QuantumAlgorithmResearch.CouplingWarmStart.NativePreheatInstrument
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.Reflection.Basic
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision

/-! The actual preheat history supplies both its input state and every
physical fresh-bit fee before loading/preparation/the measured quantum run.
Address ownership, general event interpretation and host extraction stay open. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder ENNReal
set_option autoImplicit false

/-- Every finite denotation history has the actual original bounded bit cost,
including failed selector prefixes and its fresh coin at each stage. -/
theorem hcNativePreheatPaths_bit_bound (n : ℕ) (hn : 0<n) (h r : ℕ)
    (tr : List (HCNativePreheatSeed n h)) (htr : tr  ∈  hcNativePreheatPaths n hn h r) :
    hcNativePreheatTraceCost tr  ≤  r*(h*Nat.clog 2 n+h) := by
  induction r generalizing tr with
  | zero =>
    simp only [hcNativePreheatPaths,List.mem_singleton] at htr
    subst tr
    simp [hcNativePreheatTraceCost]
  | succ r ih =>
    obtain ⟨xs,hxs,s,hs,rfl⟩ := (by
      simpa only [hcNativePreheatPaths,List.mem_flatMap,List.mem_map] using htr)
    obtain ⟨p,hp,bits,_,he⟩ := (by
      simpa only [hcNativePreheatSeedPaths,List.mem_flatMap,List.mem_map] using hs)
    cases he
    have hb := HCNativeSelectorPath.bit_bound hn h p hp
    have ht := ih xs hxs
    dsimp only [hcNativePreheatTraceCost] at ht
    simp only [hcNativePreheatTraceCost,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,HCNativePreheatSeed.bitCost]
    rw [Nat.succ_mul r (h*Nat.clog 2 n+h)]
    omega

/-- The preheat prefix is the actual decoded history, not arbitrary c bits
claimed to yield a supplied output. The data are initialized afterwards. -/
def hcNativePreheatedRunEvents {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u  ∈  Ls v ↔ G.Adj v u)
    (a d h : ℕ) (vs : List (Fin n)) (pre : List (HCNativePreheatSeed n h))
    (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) : List HCNativeEvent :=
  hcNativePreheatTraceEvents pre ++ hcNativePaidRunEvents Ls vs
    (hcNativePreheatTraceState G Ls hmem a d h pre).val h A tr

/-- All four primitive counts include the same incurred preheat bit cost.
No extra preheat output/cost correlation premise is supplied. -/
theorem hcNativePreheatedRun_bill {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u  ∈  Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h : ℕ) (vs : List (Fin n)) (pre : List (HCNativePreheatSeed n h))
    (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) :
    let c := hcNativePreheatTraceCost pre
    let b := hcNativeBill (hcNativePaidRunEvents Ls vs
      (hcNativePreheatTraceState G Ls hmem a d h pre).val h A tr)
    hcNativeBill (hcNativePreheatedRunEvents G Ls hmem a d h vs pre A tr)=
      ⟨c+b.gates,c+b.zeros,c+b.measurements,c+b.discards,b.net,b.low,b.high⟩ := by
  dsimp only
  change hcNativeBill (hcNativePaidBitBackedEvents (hcNativePreheatTraceBits pre).length
    (hcNativePreheatTraceBits pre).get Ls vs
      (hcNativePreheatTraceState G Ls hmem a d h pre).val h A tr)=_
  rw [hcNativePaidBitBacked_bill hn,hcNativePreheatTraceBits_length]

/-- Actual preheat measurements supply the input density, followed by the
same complete unnormalized measured quantum instrument. -/
noncomputable def hcNativePreheatedControllerOutput {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u  ∈  Ls v ↔ G.Adj v u)
    (hn : 0<n) (u v h r m : ℕ) (vs : List (Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) m
    (hcNativePreheatedPreparedDensity G Ls hmem hn u (u+v) h r vs)

theorem hcNativePreheatedControllerOutput_eq {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u  ∈  Ls v ↔ G.Adj v u)
    (hn : 0<n) (u v h r m : ℕ) (vs : List (Fin n)) :
    hcNativePreheatedControllerOutput G Ls hmem hn u v h r m vs =
      hcNativePaidControllerOutput G Ls hmem hn u v h r m vs := by
  unfold hcNativePreheatedControllerOutput hcNativePaidControllerOutput
  rw [hcNativePreheatedPreparedDensity_eq]

/-- Original integer schedule/error, now starting with the actual physical
preheat bit histories as well as paid initialization/loading/preparation. -/
theorem hcNativePreheatedController_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a  ∈  Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a  ≤  Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm (hcNativePreheatedControllerOutput G Ls hmem hn u v h k k vs-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2  ≤  15*((epsNum : ℝ)/epsDen)/32 := by
  dsimp only
  rw [hcNativePreheatedControllerOutput_eq]
  exact hcNativePaidController_integer_budget G e Ls hmem hnd vs Δ u v epsNum epsDen
    hdeg hn hu hv hslack hnum hden hsmall

/-- Every realized preheat history followed by every measured quantum trace
pays the complete physical primitive ledger, including all fresh preheat bits. -/
theorem hcNativePreheatedRun_resource_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u  ∈  Ls v ↔ G.Adj v u) (hn : 0<n)
    (a d h r : ℕ) (hh : 1  ≤  h) (vs : List (Fin n))
    (pre : List (HCNativePreheatSeed n h)) (hpre : pre  ∈  hcNativePreheatPaths n hn h r)
    (A : Bool → ℕ) (S F D m : ℕ) (hD : ∀ v,(Ls v).length  ≤  D)
    (tr : List (HCNativeMeasuredChoice n)) (htr : tr  ∈  hcNativeMeasuredRunPaths n hn S F m) :
    let C := r*(h*Nat.clog 2 n+h)
    let b := hcNativeBill (hcNativePreheatedRunEvents G Ls hmem a d h vs pre A tr)
    b.gates  ≤  C+n+vs.length*(32*D+19)+m*(S*Nat.clog 2 n+F*(140*h+10)+19+34*D) ∧
      b.zeros  ≤  C+n+(D-2)+m*(S*Nat.clog 2 n+(F+1)*(2*h+2)+2*D+1) ∧
      b.measurements  ≤  C+m*(S*Nat.clog 2 n+F) ∧
      b.discards+n=b.zeros ∧ b.net=n ∧ b.low=0 ∧
      b.high  ≤  (n : ℤ)+max ((D-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*D+2)) := by
  have hc := hcNativePreheatPaths_bit_bound n hn h r pre hpre
  have hq := hcNativePaidRun_resource_bound hn Ls vs
    (hcNativePreheatTraceState G Ls hmem a d h pre).val h hh A S F D m hD tr htr
  dsimp only
  rw [hcNativePreheatedRun_bill G Ls hmem hn]
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,hq.2.2.2.2.1,hq.2.2.2.2.2.1,hq.2.2.2.2.2.2⟩

/-- The original computable schedule gives both physical mean-state error
and every actual preheat/quantum history's complete primitive hard budgets.
No free random-bit source, initial loading or preparation fee is omitted. -/
theorem hcNativePreheatedController_state_resources {n N : ℕ}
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
        b.high ≤ (n : ℤ)+max ((Δ-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*Δ+2)) := by
  dsimp only
  refine ⟨hcNativePreheatedController_integer_budget G e Ls hmem hnd vs
    Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden hsmall,?_⟩
  intro pre hpre
  refine ⟨hcNativePreheatPaths_bit_bound n hn _ _ pre hpre,?_⟩
  intro tr htr
  apply hcNativePreheatedRun_resource_bound G Ls hmem hn u (u+v) _ _ (by
    have := (hcCoherentIntegerPrecision_error n Δ u v epsNum epsDen vs.toFinset.card hnum hden).1
    omega) vs pre hpre _ _ _ Δ _ _ tr htr
  intro a
  rw [hcNeighborList_length_eq_degree G a (Ls a) (hmem a) (hnd a)]
  exact hdeg a

end QuantumAlgorithmResearch.CouplingWarmStart
