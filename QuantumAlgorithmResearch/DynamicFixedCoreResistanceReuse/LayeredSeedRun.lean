module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPrefix

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.LayeredEnergy
import Mathlib.Data.Fin.Tuple.Basic

/-!

# Conditional failure along an executed layered run
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {Ω S : Type} [Fintype Ω] [Nonempty Ω]

/-- Execute successive layers using one seed per transition. The next state is
calculated from the previous state, allowing later distributions to depend on it. -/
noncomputable def runSeedLayers (step : ℕ → S → Ω → S) (initial : S) :
    (d : ℕ) → (Fin d → Ω) → S
  | 0, _ => initial
  | d + 1, seed => step d (runSeedLayers step initial d (fun i => seed i.castSucc)) (seed (Fin.last d))

/-- Execute every layer against the original seed address space. -/
def runSeedLayersIndexed (step : ℕ → S → Ω → S) (initial : S)
    (d : ℕ) (seed : Fin d → Ω) : S :=
  foldIndexed (α := fun _ => S) initial fun i prior => step i.val prior (seed i)

/-- The indexed execution preserves the same dependent layer transitions. -/
@[csimp] theorem runSeedLayers_eq_indexed : @runSeedLayers = @runSeedLayersIndexed := by
  funext Ω S step initial d seed
  induction d with
  | zero => rfl
  | succ d ih =>
    have hPrefix := ih (fun i => seed i.castSucc)
    unfold runSeedLayersIndexed at hPrefix ⊢
    simp only [runSeedLayers, foldIndexed_succ]
    rw [hPrefix]
    rfl

/-- A finite conditional failure bound propagates through the literal dependent
execution. Only failure probabilities at states in the preceding success event are needed. -/
theorem runSeedLayers_failure (step : ℕ → S → Ω → S) (initial : S)
    (valid : ℕ → S → Prop) (hInitial : valid 0 initial)
    (budget : ℕ → ℝ) (hBudget : ∀ i, 0 ≤ budget i)
    (hLocal : ∀ i s, valid i s →
      seedChance (fun o => ¬valid (i + 1) (step i s o)) ≤ budget i)
    (d : ℕ) :
    seedChance (fun seed : Fin d → Ω => ¬valid d (runSeedLayers step initial d seed)) ≤
      ∑ i ∈ range d, budget i := by
  classical
  induction d with
  | zero => simp [seedChance, seedMean, runSeedLayers, hInitial]
  | succ d ih =>
    let e : ((Fin d → Ω) × Ω) ≃ (Fin (d + 1) → Ω) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Ω))
    let fail (prior : Fin d → Ω) (o : Ω) :=
      @ite ℝ (¬valid (d + 1) (step d (runSeedLayers step initial d prior) o))
        (Classical.propDecidable _) 1 0
    have hEquiv :
        seedChance (fun seed : Fin (d + 1) → Ω => ¬valid (d + 1) (runSeedLayers step initial (d + 1) seed)) =
          seedMean (fun prior => seedMean (fail prior)) := by
      unfold seedChance
      rw [← seedMean_equiv e]
      have hRun (p : (Fin d → Ω) × Ω) :
          runSeedLayers step initial (d + 1) (e p) =
            step d (runSeedLayers step initial d p.1) p.2 := by
        change runSeedLayers step initial (d + 1) (Fin.snoc p.1 p.2) = _
        simp only [runSeedLayers, Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hRun]
      refine (congrArg seedMean ?_).trans (seedMean_prod fail)
      funext p
      by_cases h : ¬valid (d + 1) (step d (runSeedLayers step initial d p.1) p.2) <;> simp [fail, h]
    rw [hEquiv, sum_range_succ]
    calc
      _ ≤ seedMean (fun prior : Fin d → Ω =>
          @ite ℝ (¬valid d (runSeedLayers step initial d prior)) (Classical.propDecidable _) 1 0 +
            budget d) := by
        refine seedMean_mono fun prior => ?_
        by_cases hp : valid d (runSeedLayers step initial d prior)
        · simp only [hp, not_true_eq_false, ↓reduceIte, zero_add]
          simpa only [seedChance, fail] using hLocal _ _ hp
        · rw [ite_eq_left hp]
          have hOne : seedMean (fail prior) ≤ 1 := by
            rw [← seedMean_const (Ω := Ω) (1 : ℝ)]
            exact seedMean_mono fun o => by
              dsimp only [fail]
              split <;> norm_num
          linarith only [hOne, hBudget d]
      _ ≤ _ := by
        rw [seedMean_add, seedMean_const]
        exact add_le_add (by simpa only [seedChance] using ih) le_rfl

/-- A preprocessing tape and a fresh sequence of step tapes execute
the same prepared state. The local event may include persistence of
every earlier successful answer. -/
def runPreparedLayers {InitialSeed : Type} (prepare : InitialSeed → S) (step : ℕ → S → Ω → S) (d : ℕ)
    (seed : InitialSeed × (Fin d → Ω)) : S :=
  runSeedLayers step (prepare seed.1) d seed.2

/-- Preparation failures and failures of the actual subsequent
transitions have one joint budget. The per-step premise is needed
only on a successful prefix of the same run. -/
theorem runPreparedLayers_failure {InitialSeed : Type} [Fintype InitialSeed] [Nonempty InitialSeed]
    (prepare : InitialSeed → S) (step : ℕ → S → Ω → S) (valid : ℕ → S → Prop)
    (setupBudget : ℝ) (budget : ℕ → ℝ) (hBudget : ∀ i, 0 ≤ budget i)
    (hSetup : seedChance (fun init => ¬valid 0 (prepare init)) ≤ setupBudget)
    (hLocal : ∀ i s, valid i s →
      seedChance (fun word => ¬valid (i + 1) (step i s word)) ≤ budget i)
    (d : ℕ) :
    seedChance (fun seed : InitialSeed × (Fin d → Ω) => ¬valid d (runPreparedLayers prepare step d seed)) ≤
      setupBudget + ∑ i ∈ range d, budget i := by
  classical
  let cost : ℝ := ∑ i ∈ range d, budget i
  have costNonnegative : 0 ≤ cost := sum_nonneg fun i _ => hBudget i
  have conditional (p : InitialSeed) :
      seedChance (fun seed : Fin d → Ω => ¬valid d (runSeedLayers step (prepare p) d seed)) ≤
        (if ¬valid 0 (prepare p) then 1 else 0) + cost := by
    by_cases ok : valid 0 (prepare p)
    · simpa only [ok, not_true_eq_false, ↓reduceIte, zero_add] using
        runSeedLayers_failure step (prepare p) valid ok budget hBudget hLocal d
    · simp only [ite_eq_left ok]
      have upper : seedChance (fun seed : Fin d → Ω =>
          ¬valid d (runSeedLayers step (prepare p) d seed)) ≤ 1 := by
        rw [← seedMean_const (Ω := Fin d → Ω) (1 : ℝ)]
        exact seedMean_mono fun _ => by dsimp only; split <;> norm_num
      exact upper.trans (le_add_of_nonneg_right costNonnegative)
  have outer := seedMean_mono conditional
  let bad (p : InitialSeed) (seed : Fin d → Ω) : ℝ :=
    @ite ℝ (¬valid d (runSeedLayers step (prepare p) d seed)) (Classical.propDecidable _) 1 0
  change seedMean (fun seed : InitialSeed × (Fin d → Ω) => bad seed.1 seed.2) ≤ _
  rw [seedMean_prod bad]
  refine outer.trans ?_
  rw [seedMean_add, seedMean_const]
  have indicatorEq :
      (fun o => if ¬ valid 0 (prepare o) then (1 : ℝ) else 0) =
        (fun o => @ite ℝ (¬ valid 0 (prepare o)) (Classical.propDecidable _) 1 0) := by
    funext o
    by_cases h : ¬ valid 0 (prepare o)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [indicatorEq]
  exact add_le_add hSetup le_rfl

variable {V : Type}

/-- The full spectral error bound of the realized layered execution. Every
reference is a direct reduction of the original graph. The spectral certificates
are events on actual layer outputs, so the result applies also to adaptive layers. -/
theorem layered_run_spectral_failure (step : ℕ → S → Ω → S) (initial : S)
    (terminals : ℕ → Finset V) (original : (V → ℝ) → ℝ)
    (reference : ℕ → (V → ℝ) → ℝ) (energy : S → (V → ℝ) → ℝ)
    (hRoot : ReducesEnergy (terminals 0) original (reference 0))
    (hInitial : energy initial = reference 0)
    (hNested : ∀ i, terminals (i + 1) ⊆ terminals i)
    (hReference : ∀ i, ReducesEnergy (terminals (i + 1)) (reference i) (reference (i + 1)))
    (intermediate : ℕ → S → (V → ℝ) → ℝ)
    (hIntermediate : ∀ i s, ReducesEnergy (terminals (i + 1)) (energy s) (intermediate i s))
    (η : ℝ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (budget : ℕ → ℝ) (hBudget : ∀ i, 0 ≤ budget i)
    (hLocal : ∀ i s, (∀ x, (1 - η) ^ i * reference i x ≤ energy s x ∧
      energy s x ≤ (1 + η) ^ i * reference i x) →
      seedChance (fun o => ¬∀ x, (1 - η) * intermediate i s x ≤ energy (step i s o) x ∧
        energy (step i s o) x ≤ (1 + η) * intermediate i s x) ≤ budget i)
    (d : ℕ) :
    ReducesEnergy (terminals d) original (reference d) ∧
      seedChance (fun seed : Fin d → Ω => ¬∀ x,
        (1 - η) ^ d * reference d x ≤ energy (runSeedLayers step initial d seed) x ∧
        energy (runSeedLayers step initial d seed) x ≤ (1 + η) ^ d * reference d x) ≤
        ∑ i ∈ range d, budget i := by
  have hExact (i : ℕ) : ReducesEnergy (terminals i) original (reference i) := by
    induction i with
    | zero => exact hRoot
    | succ i ih => exact ih.nested (hNested i) (hReference i)
  refine ⟨hExact d, ?_⟩
  let valid (i : ℕ) (s : S) := ∀ x, (1 - η) ^ i * reference i x ≤ energy s x ∧
    energy s x ≤ (1 + η) ^ i * reference i x
  have hValid0 : valid 0 initial := by simp [valid, hInitial]
  have hLeft : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  have hRight : 0 ≤ 1 + η := add_nonneg zero_le_one hη
  apply runSeedLayers_failure step initial valid hValid0 budget hBudget _ d
  intro i s hv
  refine (seedChance_mono (fun o hbad hGood => hbad ?_)).trans (hLocal i s hv)
  have hStep := layeredEnergy_step (hNested i) (pow_nonneg hLeft i) hLeft hRight
    (hExact i) (hIntermediate i s) (hReference i) hv hGood
  intro x
  simpa only [pow_succ'] using hStep.2 x

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
