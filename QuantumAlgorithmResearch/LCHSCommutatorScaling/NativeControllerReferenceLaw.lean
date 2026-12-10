import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialInitialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitializedInstrument
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryBudget
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Finite-sum transport between the actual reset-first, little-endian sampler
forest and the fixed sample-first initialized reference. No ordered-list
identity is asserted. Every observation may depend on the reset correction
ledger, sampled round and all four fine outcomes. The final consumer still
has to supply the actual continuation identities from the same controller run.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceLaw
open Matrix Turing
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps
  NativeWord.expectedOutput NativeInitialized.emittedSteps

private theorem flatMap_sum {α β V : Type} [AddCommMonoid V]
    (xs : List α) (F : α → List β) (g : β → V) :
    ((xs.flatMap F).map g).sum = (xs.map fun x => ((F x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,ih]

theorem bool_sum {V : Type} [AddCommMonoid V] (f : Bool → V) :
    ([false,true].map f).sum = ∑ b : Bool,f b := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Fintype.sum_bool]
  exact add_comm _ _

def historyConsEquiv (k : ℕ) : Bool × Reg k ≃ Reg (k+1) where
  toFun b := Fin.cons b.1 b.2
  invFun b := (b 0,fun i => b i.succ)
  left_inv _ := rfl
  right_inv b := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- All chronological histories occur once, including zero-operator histories.
Only the commutative sum is compared with finite register enumeration. -/
theorem histories_sum {V : Type} [AddCommMonoid V] (k : ℕ) (f : Bits → V) :
    ((SamplerTree.histories k).map f).sum = ∑ b : Reg k,f (List.ofFn b) := by
  induction k generalizing f with
  | zero =>
    simp only [SamplerTree.histories,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,List.ofFn_zero,Finset.sum_const,Finset.card_univ,
      card_reg,pow_zero,one_nsmul]
  | succ k ih =>
    rw [SamplerTree.histories]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
      List.sum_append,List.map_map,Function.comp_def]
    rw [ih (fun bits => f (false::bits)),ih (fun bits => f (true::bits))]
    have he := (historyConsEquiv k).sum_comp (fun b => f (List.ofFn b))
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at he
    change (∑ b : Reg k,f (List.ofFn (Fin.cons true b)))+
      (∑ b : Reg k,f (List.ofFn (Fin.cons false b))) =
        ∑ b : Reg (k+1),f (List.ofFn b) at he
    calc
      _ = (∑ b : Reg k,f (true::List.ofFn b))+
          (∑ b : Reg k,f (false::List.ofFn b)) := add_comm _ _
      _ = _ := by simpa only [List.ofFn_cons] using he

def fineOutcomes : List FineLabel.Outcome :=
  [false,true].flatMap fun first => [false,true].map fun second => (first,second)

theorem fine_sum {V : Type} [AddCommMonoid V] (f : FineLabel.Outcome → V) :
    (fineOutcomes.map f).sum = ∑ z : FineLabel.Outcome,f z := by
  simp only [fineOutcomes,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_cons,List.map_nil,List.map_append,List.sum_append,List.sum_cons,
    List.sum_nil,add_zero,Fintype.sum_prod_type,Fintype.sum_bool]
  ac_rfl

/-- This is only an index layout for actual continuation forests. No runtime
history enumeration or completed word is installed into the program. -/
def actualForest {α : Type} (m w : ℕ)
    (F : Bits → Bits → Bool → FineLabel.Outcome → List α) : List α :=
  (SamplerTree.histories m).flatMap fun resetBits =>
    (SamplerTree.histories w).flatMap fun bits =>
      [false,true].flatMap fun active =>
        fineOutcomes.flatMap fun z => F resetBits bits active z

theorem actual_forest_sum {α V : Type} [AddCommMonoid V] (m w : ℕ)
    (F : Bits → Bits → Bool → FineLabel.Outcome → List α) (g : α → V) :
    ((actualForest m w F).map g).sum =
      ∑ b : Reg m,∑ bits : Reg w,∑ active : Bool,∑ z : FineLabel.Outcome,
        ((F (List.ofFn b) (List.ofFn bits) active z).map g).sum := by
  unfold actualForest
  rw [flatMap_sum,histories_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [flatMap_sum,histories_sum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [flatMap_sum,bool_sum]
  apply Finset.sum_congr rfl
  intro active _
  rw [flatMap_sum,fine_sum]

/-- The first w coordinates are reversed by the existing semantic bijection;
the final active coordinate is unchanged. Round-dependent observables are
retained, so the resource ledger need not be independent of acceptance. -/
theorem split_window_sum {V : Type} [AddCommMonoid V] (w : ℕ) (f : ℕ → V) :
    (∑ bits : Reg w,∑ active : Bool,f (samplerRound (List.ofFn bits) active)) =
      ∑ bits : Reg (w+1),f (rationalWindowRound w bits).val := by
  calc
    _ = ∑ bits : Reg (w+1),f (sampledRound w bits) := by
      have he := (regSuccEquiv w).sum_comp
        (fun b : Reg w × Bool => f (samplerRound (List.ofFn b.1) b.2))
      simpa only [Fintype.sum_prod_type,sampledRound,samplerRound] using he.symm
    _ = _ := sampled_round_sum w f

/-- Reset comes first in the real controller and sampling first in reference.
Their finite sums may be exchanged while keeping the SAME reset leaf and its
correction-gate ledger. The readout index is never coarsened to a success bit. -/
theorem reset_window_reindex {K V : Type} [Fintype K] [AddCommMonoid V]
    (m w : ℕ) (e : Reg m ≃ K) (f : ℕ → K → FineLabel.Outcome → V) :
    (∑ b : Reg m,∑ bits : Reg w,∑ active : Bool,∑ z : FineLabel.Outcome,
      f (samplerRound (List.ofFn bits) active) (e b) z) =
      ∑ bits : Reg (w+1),∑ κ : K,∑ z : FineLabel.Outcome,
        f (rationalWindowRound w bits).val κ z := by
  calc
    _ = ∑ b : Reg m,∑ bits : Reg (w+1),∑ z : FineLabel.Outcome,
        f (rationalWindowRound w bits).val (e b) z := by
      apply Finset.sum_congr rfl
      intro b _
      exact split_window_sum w (fun r => ∑ z : FineLabel.Outcome,f r (e b) z)
    _ = ∑ bits : Reg (w+1),∑ b : Reg m,∑ z : FineLabel.Outcome,
        f (rationalWindowRound w bits).val (e b) z := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro bits _
      exact e.sum_comp (fun κ => ∑ z : FineLabel.Outcome,
        f (rationalWindowRound w bits).val κ z)

private theorem filtered_sum {α V : Type} [AddCommMonoid V]
    (xs : List α) (p : α → Prop) [DecidablePred p] (g : α → V) :
    ((xs.filter fun x => p x).map g).sum = (xs.map fun x => if p x then g x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : p x <;> simp [hx,ih]

theorem outputOperator_eq_sum {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n)) (o : HybridController.Observation) :
    HybridController.outputOperator xs o =
      (xs.map fun e => if HybridController.observation e=o then e.last.quantum else 0).sum :=
  filtered_sum xs (fun e => HybridController.observation e=o) (fun e => e.last.quantum)

theorem referenceOutput_eq_sum {n : ℕ}
    (xs : List (HybridController.ReferenceLeaf n)) (o : HybridController.Observation) :
    HybridController.referenceOutput xs o =
      (xs.map fun e => if HybridController.referenceObservation e=o then e.quantum else 0).sum :=
  filtered_sum xs (fun e => HybridController.referenceObservation e=o)
    HybridController.ReferenceLeaf.quantum

/-- One concrete reference trial, including its accepted result or the whole
remaining failed continuation. Attempts, all public charges and z::labels are
retained before any observation filtering. -/
def continuation (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (cap : ℕ) (X : Operator (HybridController.Dimension n))
    (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome) :
    List (HybridController.ReferenceLeaf n) :=
  let s := NativeInitialized.windowBits A Ω T E Z
  let Y := (1/(2:ℂ)^(s+1)) • NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X
  let price := HybridController.trialCharge A Ω T E Z n p q i₀ r κ
  if FineLabel.accept z then [⟨Y,true,1,price,[z]⟩]
  else (HybridController.reference A Ω T E Z n p q i₀ B cap Y).map fun rest =>
    ⟨rest.quantum,rest.accepted,rest.attempts+1,price.add rest.charge,z::rest.labels⟩

theorem reference_succ_sum {V : Type} [AddCommMonoid V]
    (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (cap : ℕ) (X : Operator (HybridController.Dimension n))
    (g : HybridController.ReferenceLeaf n → V) :
    ((HybridController.reference A Ω T E Z n p q i₀ B (cap+1) X).map g).sum =
      ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),
        ∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
          ((continuation A Ω T E Z n p q i₀ B cap X
            (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val κ z).map g).sum := by
  simp only [HybridController.reference,continuation,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def,List.map_ofFn,List.sum_ofFn,Finset.sum_map_toList]

/-- Pointwise Observation filtering is preserved by the complete reindexing.
No equality of ordered reference/actual lists, success-only coarsening or
independence from the public ledger is assumed. -/
theorem reference_output_succ_reindex
    (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (cap : ℕ) (X : Operator (HybridController.Dimension n))
    (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n) (o : HybridController.Observation) :
    HybridController.referenceOutput (HybridController.reference A Ω T E Z n p q i₀ B (cap+1) X) o =
      ∑ b : Reg (localPhysicalQubits n),∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z),
        ∑ active : Bool,∑ z : FineLabel.Outcome,
          HybridController.referenceOutput
            (continuation A Ω T E Z n p q i₀ B cap X
              (samplerRound (List.ofFn bits) active) (e b) z) o := by
  let g := fun t : HybridController.ReferenceLeaf n =>
    if HybridController.referenceObservation t=o then t.quantum else 0
  have hreference := reference_succ_sum A Ω T E Z n p q i₀ B cap X g
  have hindex := reset_window_reindex (localPhysicalQubits n)
    (NativeInitialized.windowBits A Ω T E Z) e
    (fun r κ z => ((continuation A Ω T E Z n p q i₀ B cap X r κ z).map g).sum)
  simpa only [g,←referenceOutput_eq_sum] using hreference.trans hindex.symm

/-- Consumer for a real complete trial/retry forest. The local hypotheses
are EXACT per-observation continuation identities, to be discharged by the
executed trial and the retry induction. They are not original-input promises.
Classical path prices may differ and are deliberately not reindexed here. -/
theorem actual_forest_output {pc bankCount : ℕ}
    (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (cap : ℕ) (X : Operator (HybridController.Dimension n))
    (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (F : Bits → Bits → Bool → FineLabel.Outcome →
      List (HybridController.Execution pc bankCount n))
    (hF : ∀ (b : Reg (localPhysicalQubits n))
      (bits : Reg (NativeInitialized.windowBits A Ω T E Z)) (active : Bool)
      (z : FineLabel.Outcome) (o : HybridController.Observation),
      HybridController.outputOperator (F (List.ofFn b) (List.ofFn bits) active z) o =
        HybridController.referenceOutput
          (continuation A Ω T E Z n p q i₀ B cap X
            (samplerRound (List.ofFn bits) active) (e b) z) o) :
    ∀ o : HybridController.Observation,
      HybridController.outputOperator
        (actualForest (localPhysicalQubits n) (NativeInitialized.windowBits A Ω T E Z) F) o =
      HybridController.referenceOutput (HybridController.reference A Ω T E Z n p q i₀ B (cap+1) X) o := by
  intro o
  rw [outputOperator_eq_sum,actual_forest_sum]
  simp_rw [←outputOperator_eq_sum,hF]
  exact (reference_output_succ_reindex A Ω T E Z n p q i₀ B cap X e o).symm

/-- Exact quantum action of the already computed sample scalar, source mask,
ordinary direction-tagged word and four-way fine instrument. No positive mass
or density premise is needed, and zero branches are retained. -/
theorem actual_trial_quantum (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome)
    (X : Operator (HybridController.Dimension n)) :
    (FineLabel.instrument n).branch z
      (NativeInitialized.cpFold n B (NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r)
        (((1/2 : ℂ)^(NativeInitialized.windowBits A Ω T E Z+1)) •
          conjBranch (NativeInitialized.sourceMask n i₀)
            ((wireResetInstrument (localPhysicalQubits n)).branch κ X))) =
      (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1)) •
        NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X := by
  simp only [NativeInitialized.initializedBranch,LinearMap.comp_apply,map_smul,div_pow,one_pow]

theorem mask_ones_eq_flips (n : ℕ) (i₀ : Reg n) :
    Mask.ones (NativeWord.basisBits i₀)=(localPhysicalInitializationFlips n i₀).length := by
  have hdenote := congrArg List.length (NativeWord.sourceFlips_denote n i₀)
  calc
    _ = (Mask.ops 2 (NativeWord.basisBits i₀)).length := (Mask.ops_length _ _).symm
    _ = (NativeWord.sourceFlips i₀).length := congrArg List.length (Mask.ops_basis n i₀)
    _ = _ := by
      simpa only [NativeWord.denote,List.length_map,localPhysicalInitializationFlips] using hdenote

/-- The same reset leaf contributes its actual correction gates. Both query
directions and all fine measurements are included in the original public bill. -/
theorem actual_trial_charge (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ) (κ : LocalResetLeaf n) :
    let reset := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) κ
    (⟨NativeInitialized.windowBits A Ω T E Z+1,0,0,
      reset.gates+Mask.ones (NativeWord.basisBits i₀),reset.measurements⟩ :
      HybridController.PublicCharge).add
      ((NativeDispatch.wordPublicCharge (NativeWord.expectedOps A Ω T E Z n p q i₀ r).reverse).add
        ⟨0,0,0,0,2⟩) = HybridController.trialCharge A Ω T E Z n p q i₀ r κ := by
  dsimp only
  rw [NativeDispatch.wordPublicCharge_counts n,←TrialWord.decoded_steps A Ω T E Z n p q i₀ r,
    mask_ones_eq_flips]
  simp only [HybridController.trialCharge,HybridController.PublicCharge.add,
    Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_comm]

theorem original_cap_pos (A Ω T E Z : BinaryRationalInput)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) :
    0<(computedRawSchedule A Ω T E Z).value.retryFuel := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRetry⟩ := raw_generated_schedule_semantics A Ω T E Z
  rw [hRetry]
  exact (rational_retry_fuel_bounds Z.value hZ hZ1).2.1

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceLaw
