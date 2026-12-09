import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedRetryModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedTrial
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalRetry
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual stateful retries retain the physical post-state and the complete
initialization/measurement ledger on every attempted branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator

private theorem initialized_map_runFor {S T A B : Type}
    (k : S → PMF (A ⊕ S)) (l : T → PMF (B ⊕ T)) (f : A → B) (g : S → T)
    (hk : ∀ s, (k s).map (Sum.map f g) = l (g s)) (fuel : ℕ) :
    ∀ c, (runFor k fuel c).map (fun z => (Sum.map f g z.1,z.2)) =
      runFor l fuel (Sum.map f g c) := by
  induction fuel with
  | zero => intro c; simp [runFor, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret, PMF.pure_map]
  | succ fuel ih =>
    intro c
    cases c with
    | inl x => simp [Sum.map, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret, PMF.pure_map]
    | inr u =>
      have hsucc : runFor k (fuel+1) (.inr u) =
          (k u).bind (fun c => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge 1 (runFor k fuel c)) := by
        simp [runFor, tick, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind, PMF.bind_map, Function.comp_def]
      have hsucc' : runFor l (fuel+1) (.inr (g u)) =
          (l (g u)).bind (fun c => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge 1 (runFor l fuel c)) := by
        simp [runFor, tick, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind, PMF.bind_map, Function.comp_def]
      rw [hsucc]
      change _ = runFor l (fuel+1) (.inr (g u))
      rw [hsucc', ← hk u, PMF.bind_map, PMF.map_bind]
      congr 1
      funext c
      change ((runFor k fuel c).map (fun z => (z.1,1+z.2))).map
          (fun z => (Sum.map f g z.1,z.2)) = _
      rw [PMF.map_comp]
      have hi := congrArg (fun p => p.map (fun z => (z.1,1+z.2))) (ih c)
      simpa only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge, PMF.map_comp, Function.comp_def] using hi

private def initializedKernel {n : ℕ}
    (trials : LocalPhysicalDensity n → PMF (LocalInitializedReceipt n))
    (u : LocalInitializedAccumulator n) : PMF (LocalInitializedConfiguration n) :=
  (trials u.physical).map (fun z =>
    let v := localInitializedAdvance u z
    match z.output with
    | none => .inr v
    | some φ => .inl (φ,v))

private theorem initialized_tick_receipts {n : ℕ}
    (trials : LocalPhysicalDensity n → PMF (LocalInitializedReceipt n))
    (G N : ℕ) (P : Qatlib.Foundations.PureStateMath.QState (Reg n) → LocalPhysicalDensity n → Prop)
    (ht : ∀ ρ z, z ∈ (trials ρ).support →
      z.initializationGates ≤ G ∧ z.initializationMeasurements = N ∧
      z.labelMeasurements = 1 ∧ ∀ φ, z.output = some φ → P φ z.physical)
    (cfg : LocalInitializedConfiguration n)
    (hcfg : ∀ φ u, cfg = .inl (φ,u) → P φ u.physical)
    (x : LocalInitializedConfiguration n × ℕ)
    (hx : x ∈ (tick (initializedKernel trials) cfg).support) :
    (localInitializedConfigState x.1).initializationGates ≤
      (localInitializedConfigState cfg).initializationGates + x.2*G ∧
    (localInitializedConfigState x.1).initializationMeasurements =
      (localInitializedConfigState cfg).initializationMeasurements + x.2*N ∧
    (localInitializedConfigState x.1).labelMeasurements =
      (localInitializedConfigState cfg).labelMeasurements + x.2 ∧
    (∀ φ u, x.1 = .inl (φ,u) → P φ u.physical) := by
  cases cfg with
  | inl out =>
    have he : x = (.inl out,0) := (PMF.mem_support_pure_iff _ _).mp hx
    subst x
    exact ⟨by simp, by simp, by simp, hcfg⟩
  | inr u =>
    change x ∈ ((initializedKernel trials u).map (fun c => (c,1))).support at hx
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    obtain ⟨hg,hm,hl,hp⟩ := ht u.physical z hz
    cases ho : z.output with
    | none =>
      simp only [ho, localInitializedConfigState, localInitializedAdvance]
      exact ⟨by omega, by omega, by omega, by intro φ v he; cases he⟩
    | some φ =>
      simp only [ho, localInitializedConfigState, localInitializedAdvance]
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro φ' v he
      have he' := Prod.mk.inj (Sum.inl.inj he)
      rcases he' with ⟨rfl,rfl⟩
      exact hp _ ho

private theorem initialized_run_receipts {n : ℕ}
    (trials : LocalPhysicalDensity n → PMF (LocalInitializedReceipt n))
    (G N : ℕ) (P : Qatlib.Foundations.PureStateMath.QState (Reg n) → LocalPhysicalDensity n → Prop)
    (ht : ∀ ρ z, z ∈ (trials ρ).support →
      z.initializationGates ≤ G ∧ z.initializationMeasurements = N ∧
      z.labelMeasurements = 1 ∧ ∀ φ, z.output = some φ → P φ z.physical)
    (fuel : ℕ) (cfg : LocalInitializedConfiguration n)
    (hcfg : ∀ φ u, cfg = .inl (φ,u) → P φ u.physical) :
    ∀ x ∈ (runFor (initializedKernel trials) fuel cfg).support,
    (localInitializedConfigState x.1).initializationGates ≤
      (localInitializedConfigState cfg).initializationGates + x.2*G ∧
    (localInitializedConfigState x.1).initializationMeasurements =
      (localInitializedConfigState cfg).initializationMeasurements + x.2*N ∧
    (localInitializedConfigState x.1).labelMeasurements =
      (localInitializedConfigState cfg).labelMeasurements + x.2 ∧
    (∀ φ u, x.1 = .inl (φ,u) → P φ u.physical) := by
  induction fuel generalizing cfg with
  | zero =>
    intro x hx
    have he : x = (cfg,0) := (PMF.mem_support_pure_iff _ _).mp hx
    subst x
    exact ⟨by simp, by simp, by simp, hcfg⟩
  | succ fuel ih =>
    intro x hx
    change x ∈ (PMF.bind (tick (initializedKernel trials) cfg)
      (fun y => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge y.2 (runFor (initializedKernel trials) fuel y.1))).support at hx
    obtain ⟨y,hy,hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hcont
    obtain ⟨hg₁,hm₁,hl₁,hp₁⟩ := initialized_tick_receipts trials G N P ht cfg hcfg y hy
    obtain ⟨hg₂,hm₂,hl₂,hp₂⟩ := ih y.1 hp₁ z hz
    refine ⟨?_,?_,?_,hp₂⟩
    · dsimp only
      calc
        _ ≤ (localInitializedConfigState y.1).initializationGates + z.2*G := hg₂
        _ ≤ ((localInitializedConfigState cfg).initializationGates + y.2*G) + z.2*G :=
          Nat.add_le_add_right hg₁ _
        _ = _ := by rw [Nat.add_mul, Nat.add_assoc]
    · dsimp only
      rw [hm₂,hm₁,Nat.add_mul,Nat.add_assoc]
    · dsimp only
      rw [hl₂,hl₁,Nat.add_assoc]

private theorem initialized_expectation_eq {A : Type} (p : PMF A)
    (f g : A → ℝ≥0∞) (h : ∀ x ∈ p.support, f x = g x) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p f = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p g := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply tsum_congr
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · rw [h x ((PMF.mem_support_iff p x).mpr hx)]

private theorem initialized_expectation_le {A : Type} (p : PMF A)
    (f g : A → ℝ≥0∞) (h : ∀ x ∈ p.support, f x ≤ g x) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p f ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p g := by
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul' le_rfl (h x ((PMF.mem_support_iff p x).mpr hx))

/-- G55: complete receipts and physical post-state for actual stateful retries. -/
theorem rational_local_initialized_retry_resources :
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε ζ : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n),
    regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
    0 < a → a < ω → 0 < ε → ε ≤ 1 → 0 < ζ → ζ < 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
      let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
      let fuel := rationalRetryFuel ζ
      let law := localInitializedRetryRun n p q B a ω t ε i₀ s hB fuel ρ
      let M : ℕ := 2 ^ s
      let C : RationalResourceLedger := ![s+1, 0, 2*M-1, M*(38*n+83)]
      let Ecore := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).core i : ℝ≥0∞))
      let ν := Real.sqrt ((ω : ℝ)^2-(a : ℝ)^2)
      let D := 1+(|(ω : ℝ)|+|(a : ℝ)|)/ν
      (∀ k : ℕ,
        (localInitializedRetryRun n p q B a ω t ε i₀ s hB k ρ).map
          (fun x => (localInitializedErase x.1, x.2)) = rationalRetryRun trial k) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ u, x.1 = Sum.inr u) ≤ ENNReal.ofReal (ζ : ℝ) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 ∧
      Ecore 0 = ((s+1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      Ecore 1 = 0 ∧ (∀ i : Fin 4, Ecore i ≤ 8*(C i : ℝ≥0∞)) ∧
      Ecore 3 ≤ ENNReal.ofReal (8*(32*D^2+2)*(38*(n : ℝ)+83)) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).initializationGates : ℝ≥0∞)) ≤
          8*((3*n+5 : ℕ) : ℝ≥0∞) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).initializationMeasurements : ℝ≥0∞)) =
          ((2*n+3 : ℕ) : ℝ≥0∞)*Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).labelMeasurements : ℝ≥0∞)) =
          Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => (localInitializedAccumQuantum (localInitializedConfigState x.1) : ℝ≥0∞)) ≤
          ENNReal.ofReal (8*((32*D^2+2)*(38*(n : ℝ)+83)+5*(n : ℝ)+9)) ∧
      (∀ x ∈ law.support,
        let u := localInitializedConfigState x.1
        x.2 ≤ fuel ∧ u.core 0 = x.2*(s+1) ∧ (∀ i : Fin 4, u.core i ≤ x.2*C i) ∧
        u.initializationGates ≤ x.2*(3*n+5) ∧
        u.initializationMeasurements = x.2*(2*n+3) ∧ u.labelMeasurements = x.2 ∧
        localInitializedAccumQuantum u ≤ x.2*(M*(38*n+83)+5*n+9) ∧
        (∀ φ v, x.1 = Sum.inl (φ,v) → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          v.physical.val = outerProduct (relabelState (localPhysicalFinCode n)
            (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))
 := by
  intro n p q B a ω t ε ζ i₀ s hB ρ hPQ ha haω hε hε1 hζ hζ1 hs
  obtain ⟨hy,htail,hcost,hbits,hselect,hbounds,hloc,holdsupport⟩ :=
    rational_local_retry_resources n p q B a ω t ε ζ i₀ s
      hPQ hB ha haω hε hε1 hζ hζ1 hs
  let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
  let trials := localInitializedTrial n p q B a ω t ε i₀ s hB
  let fuel := rationalRetryFuel ζ
  let law := localInitializedRetryRun n p q B a ω t ε i₀ s hB fuel ρ
  let M : ℕ := 2^s
  let C : RationalResourceLedger := ![s+1,0,2*M-1,M*(38*n+83)]
  let ν := Real.sqrt ((ω : ℝ)^2-(a : ℝ)^2)
  let D := 1+(|(ω : ℝ)|+|(a : ℝ)|)/ν
  let target := staticLchsOutputDensity
    (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))
  let good := fun (φ : Qatlib.Foundations.PureStateMath.QState (Reg n)) (σ : LocalPhysicalDensity n) =>
    Qatlib.Foundations.PureStateMath.Normalized φ ∧
    σ.val = outerProduct (relabelState (localPhysicalFinCode n)
      (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
    Matrix.traceNorm (outerProduct φ-target) ≤ (ε : ℝ)
  have hmargin (σ : LocalPhysicalDensity n) :
      (trials σ).map (fun z => (z.output,z.core)) = trial := by
    obtain ⟨hy',_,hm,_⟩ := rational_local_initialized_trial n p q B a ω t ε i₀ s hB σ
      hPQ ha haω hε hε1 hs
    exact hm
  have htrial : ∀ σ z, z ∈ (trials σ).support →
      z.initializationGates ≤ 3*n+5 ∧ z.initializationMeasurements = 2*n+3 ∧
      z.labelMeasurements = 1 ∧ ∀ φ, z.output = some φ → good φ z.physical := by
    intro σ z hz
    obtain ⟨hy',_,_,_,_,_,hsupp⟩ :=
      rational_local_initialized_trial n p q B a ω t ε i₀ s hB σ
        hPQ ha haω hε hε1 hs
    obtain ⟨_,_,hg,hm,hl,_,_,_,_,_,hout⟩ := hsupp z hz
    have hN : localPhysicalQubits n = 2*n+3 := by unfold localPhysicalQubits; omega
    exact ⟨by rw [hN] at hg; omega, by simpa [hN] using hm,hl,hout⟩
  have hnext (u : LocalInitializedAccumulator n) :
      (localInitializedRetryNext n p q B a ω t ε i₀ s hB u).map
        (Sum.map (fun out => (out.1,out.2.core)) (fun v => v.core)) =
      rationalRetryNext trial u.core := by
    unfold localInitializedRetryNext rationalRetryNext
    rw [← hmargin u.physical, PMF.map_comp, PMF.map_comp]
    congr 1
    funext z
    cases ho : z.output <;> simp [Function.comp_def,ho,localInitializedAdvance]
  have herase (k : ℕ) :
      (localInitializedRetryRun n p q B a ω t ε i₀ s hB k ρ).map
        (fun x => (localInitializedErase x.1,x.2)) = rationalRetryRun trial k := by
    have heq : localInitializedErase (n := n) =
        Sum.map (fun out => (out.1,out.2.core)) (fun v => v.core) := by
      funext c
      cases c <;> rfl
    rw [heq]
    exact initialized_map_runFor
      (localInitializedRetryNext n p q B a ω t ε i₀ s hB)
      (rationalRetryNext trial) (fun out => (out.1,out.2.core)) (fun v => v.core)
      hnext k (.inr (localInitializedInitial ρ))
  have hstate (c : LocalInitializedConfiguration n) :
      rationalRetryRunLedger (localInitializedErase c) = (localInitializedConfigState c).core := by
    cases c <;> rfl
  have hcosteq : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost (rationalRetryRun trial fuel) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law := by
    unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost
    rw [← herase fuel,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_map]
  have hE (i : Fin 4) :
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (rationalRetryRun trial fuel)
        (fun x => (rationalRetryRunLedger x.1 i : ℝ≥0∞)) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).core i : ℝ≥0∞)) := by
    rw [← herase fuel,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_map]
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
    intro x
    rw [hstate]
  have hattempts : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 := by
    rw [← hcosteq]
    exact hcost
  have htimeout : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ u, x.1 = Sum.inr u) ≤
      ENNReal.ofReal (ζ : ℝ) := by
    calc
      _ = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event ((localInitializedRetryRun n p q B a ω t ε i₀ s hB fuel ρ).map
          (fun x => (localInitializedErase x.1,x.2)))
          (fun x => ∃ ledger, x.1 = Sum.inr ledger) := by
        rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
        apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_congr
        intro x
        cases x.1 <;> simp [localInitializedErase]
      _ ≤ _ := by rw [herase]; exact htail
  have hinitSupport : ∀ x ∈ law.support,
      (localInitializedConfigState x.1).initializationGates ≤ x.2*(3*n+5) ∧
      (localInitializedConfigState x.1).initializationMeasurements = x.2*(2*n+3) ∧
      (localInitializedConfigState x.1).labelMeasurements = x.2 ∧
      (∀ φ u, x.1 = Sum.inl (φ,u) → good φ u.physical) := by
    intro x hx
    have hzero : ∀ φ u,
        (Sum.inr (localInitializedInitial ρ) : LocalInitializedConfiguration n) =
          Sum.inl (φ,u) → good φ u.physical := by
      intro φ u he; cases he
    have hh := initialized_run_receipts trials (3*n+5) (2*n+3) good htrial fuel
      (.inr (localInitializedInitial ρ)) hzero x hx
    simpa only [localInitializedConfigState,localInitializedInitial,zero_add] using hh
  have hcoreSupport : ∀ x ∈ law.support,
      x.2 ≤ fuel ∧ (localInitializedConfigState x.1).core 0 = x.2*(s+1) ∧
      ∀ i, (localInitializedConfigState x.1).core i ≤ x.2*C i := by
    intro x hx
    have hm : (localInitializedErase x.1,x.2) ∈ (rationalRetryRun trial fuel).support := by
      rw [← herase fuel]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩
    obtain ⟨hk,hb,hc,_⟩ := holdsupport _ hm
    exact ⟨hk,by simpa only [hstate] using hb,by simpa only [hstate] using hc⟩
  have hgates : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).initializationGates : ℝ≥0∞)) ≤
      8*((3*n+5 : ℕ) : ℝ≥0∞) := by
    calc
      _ ≤ Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law (fun x => ((3*n+5 : ℕ) : ℝ≥0∞)*(x.2 : ℝ≥0∞)) := by
        apply initialized_expectation_le
        intro x hx
        have h := (hinitSupport x hx).1
        exact_mod_cast (by simpa only [Nat.mul_comm] using h)
      _ = ((3*n+5 : ℕ) : ℝ≥0∞)*Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law :=
        Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul law _ _
      _ ≤ ((3*n+5 : ℕ) : ℝ≥0∞)*8 := mul_le_mul' le_rfl hattempts
      _ = _ := mul_comm _ _
  have hmeas : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).initializationMeasurements : ℝ≥0∞)) =
      ((2*n+3 : ℕ) : ℝ≥0∞)*Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law := by
    calc
      _ = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law (fun x => ((2*n+3 : ℕ) : ℝ≥0∞)*(x.2 : ℝ≥0∞)) := by
        apply initialized_expectation_eq
        intro x hx
        rw [(hinitSupport x hx).2.1,Nat.cast_mul,mul_comm]
      _ = _ := Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul law _ _
  have hlabel : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).labelMeasurements : ℝ≥0∞)) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law := by
    apply initialized_expectation_eq
    intro x hx
    rw [(hinitSupport x hx).2.2.1]
  have hquantum : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => (localInitializedAccumQuantum (localInitializedConfigState x.1) : ℝ≥0∞)) ≤
      ENNReal.ofReal (8*((32*D^2+2)*(38*(n : ℝ)+83)+5*(n : ℝ)+9)) := by
    have hc : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).core 3 : ℝ≥0∞)) ≤
        ENNReal.ofReal (8*(32*D^2+2)*(38*(n : ℝ)+83)) := by
      rw [← hE 3]
      exact hloc
    have hm : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).initializationMeasurements : ℝ≥0∞)) ≤
        8*((2*n+3 : ℕ) : ℝ≥0∞) := by
      rw [hmeas]
      calc
        _ ≤ ((2*n+3 : ℕ) : ℝ≥0∞)*8 := mul_le_mul' le_rfl hattempts
        _ = _ := mul_comm _ _
    have hl : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => ((localInitializedConfigState x.1).labelMeasurements : ℝ≥0∞)) ≤ 8 := by
      rw [hlabel]
      exact hattempts
    calc
      _ = Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law (fun x => ((localInitializedConfigState x.1).core 3 : ℝ≥0∞)) +
          Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law (fun x => ((localInitializedConfigState x.1).initializationGates : ℝ≥0∞)) +
          Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law (fun x => ((localInitializedConfigState x.1).initializationMeasurements : ℝ≥0∞)) +
          Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law (fun x => ((localInitializedConfigState x.1).labelMeasurements : ℝ≥0∞)) := by
        simp only [localInitializedAccumQuantum,Nat.cast_add,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_add]
      _ ≤ ENNReal.ofReal (8*(32*D^2+2)*(38*(n : ℝ)+83)) +
          8*((3*n+5 : ℕ) : ℝ≥0∞) + 8*((2*n+3 : ℕ) : ℝ≥0∞) + 8 :=
        add_le_add (add_le_add (add_le_add hc hgates) hm) hl
      _ = _ := by
        rw [show (8 : ℝ≥0∞)*((3*n+5 : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal (8*(3*(n : ℝ)+5)) by
            simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
              (ENNReal.ofReal_natCast (8*(3*n+5))).symm]
        rw [show (8 : ℝ≥0∞)*((2*n+3 : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal (8*(2*(n : ℝ)+3)) by
            simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
              (ENNReal.ofReal_natCast (8*(2*n+3))).symm]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        congr 1
        ring
  refine ⟨hy,herase,htimeout,hattempts,?_,?_,?_,?_,hgates,hmeas,hlabel,hquantum,?_⟩
  · change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).core 0 : ℝ≥0∞)) =
      ((s+1 : ℕ) : ℝ≥0∞)*Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law
    rw [← hE 0,← hcosteq]
    exact hbits
  · change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).core 1 : ℝ≥0∞)) = 0
    rw [← hE 1]
    exact hselect
  · intro i
    change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).core i : ℝ≥0∞)) ≤ 8*(C i : ℝ≥0∞)
    rw [← hE i]
    exact hbounds i
  · change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
      (fun x => ((localInitializedConfigState x.1).core 3 : ℝ≥0∞)) ≤
      ENNReal.ofReal (8*(32*D^2+2)*(38*(n : ℝ)+83))
    rw [← hE 3]
    exact hloc
  · intro x hx
    obtain ⟨hk,hb,hc⟩ := hcoreSupport x hx
    obtain ⟨hg,hm,hl,hout⟩ := hinitSupport x hx
    refine ⟨hk,hb,hc,hg,hm,hl,?_,hout⟩
    have hc3 := hc 3
    change (localInitializedConfigState x.1).core 3 ≤ x.2*(M*(38*n+83)) at hc3
    unfold localInitializedAccumQuantum
    rw [hm,hl]
    calc
      _ ≤ x.2*(M*(38*n+83)) + x.2*(3*n+5) + x.2*(2*n+3) + x.2 := by omega
      _ = _ := by ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
