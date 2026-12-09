import QuantumAlgorithmResearch.CouplingWarmStart.NativePaidPreparation
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! Actual fresh-bit histories retain the original joint output/cost laws.
Finite history lists denote instruments; the sampler follows one observed path.
No marginal-only identification or arbitrary-bit/output certificate is used. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder ENNReal
set_option autoImplicit false

/-- The original early-stop decoder constructs the returned path from its
fresh words; no output vertex or fee certificate is sampling input. -/
noncomputable def hcNativeSelectorPathLaw (n : ℕ) (hn : 0<n) :
    ℕ → PMF (HCNativeSelectorPath n)
  | 0 => PMF.pure ⟨⟨0,hn⟩,[]⟩
  | L+1 => (PMF.uniformOfFintype' (Reg (Nat.clog 2 n))).bind (fun bits =>
      match decodeBoundedBits (Nat.clog 2 n) n bits with
      | some v => PMF.pure ⟨v,[bits]⟩
      | none => (hcNativeSelectorPathLaw n hn L).map (fun p => ⟨p.vertex,bits::p.draws⟩))

private theorem scale_cost_bind {A B : Type} (k : ℕ) (p : CostedLaw A)
    (f : A → CostedLaw B) :
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind p f).map (fun z => (z.1,k*z.2)) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind (p.map (fun z => (z.1,k*z.2)))
        (fun a => (f a).map (fun z => (z.1,k*z.2))) := by
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,PMF.map_bind,PMF.bind_map,
    PMF.map_comp,Function.comp_def,Nat.mul_add]

private theorem map_outcome_bind {A B C : Type} (p : CostedLaw A)
    (f : A → CostedLaw B) (g : B → C) :
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind p f).map (fun z => (g z.1,z.2)) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind p (fun a => (f a).map (fun z => (g z.1,z.2))) := by
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,PMF.map_bind,PMF.map_comp,Function.comp_def]

private theorem selector_run_zero (n : ℕ) (hn : 0<n) :
    hcSelectorRun n hn 0=PMF.pure ((⟨0,hn⟩ : Fin n),0) := by
  simp [hcSelectorRun,finiteCoinRun,runFor,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,PMF.pure_map]
  rfl

private theorem selector_run_succ (n : ℕ) (hn : 0<n) (L : ℕ) :
    hcSelectorRun n hn (L+1)=
      (PMF.uniformOfFintype' (Reg (Nat.clog 2 n))).bind (fun bits =>
        match decodeBoundedBits (Nat.clog 2 n) n bits with
        | some v => PMF.pure (v,Nat.clog 2 n)
        | none => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge (Nat.clog 2 n) (hcSelectorRun n hn L)) := by
  unfold hcSelectorRun finiteCoinRun
  rw [runFor,scale_cost_bind,map_outcome_bind]
  simp only [tick,finiteCoinNext,fairBitsCosted_output,PMF.map_comp,
    Function.comp_def,Nat.mul_one,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,PMF.bind_map]
  congr 1
  funext bits
  cases hd : decodeBoundedBits (Nat.clog 2 n) n bits with
  | some v => simp [coinStep,hd,runFor_halted,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,PMF.pure_map]
              rfl
  | none => simp [coinStep,hd,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,PMF.map_comp]

/-- Full joint equality, including vertex-zero timeout mass and every actual
bit count. In particular zero mass at a wrong cost is retained. -/
theorem hcNativeSelectorPathLaw_joint (n : ℕ) (hn : 0<n) (L : ℕ) :
    (hcNativeSelectorPathLaw n hn L).map (fun p => (p.vertex,p.bitCost))=
      hcSelectorRun n hn L := by
  induction L with
  | zero => simpa [hcNativeSelectorPathLaw,HCNativeSelectorPath.bitCost,PMF.pure_map] using
      (selector_run_zero n hn).symm
  | succ L ih =>
    rw [hcNativeSelectorPathLaw,PMF.map_bind,selector_run_succ]
    congr 1
    funext bits
    cases hd : decodeBoundedBits (Nat.clog 2 n) n bits with
    | some v => simp [HCNativeSelectorPath.bitCost,PMF.pure_map]
    | none =>
      rw [← ih]
      simp only [PMF.map_comp,Function.comp_def,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,
        HCNativeSelectorPath.bitCost,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]

abbrev HCNativePreheatSeed (n h : ℕ) := HCNativeSelectorPath n × Reg h

def HCNativePreheatSeed.vertex {n h : ℕ} (s : HCNativePreheatSeed n h) : Fin n := s.1.vertex

def HCNativePreheatSeed.coin {n h : ℕ} (a d : ℕ) (s : HCNativePreheatSeed n h) : Bool :=
  decide ((bitVecEquiv h s.2).val<hcDyadicThreshold a d h)

def HCNativePreheatSeed.bitCost {n h : ℕ} (s : HCNativePreheatSeed n h) : ℕ := s.1.bitCost+h

/-- Fresh coin bits are sampled after the actual early-stopped selector. -/
noncomputable def hcNativePreheatSeedLaw (n : ℕ) (hn : 0<n) (h : ℕ) :
    PMF (HCNativePreheatSeed n h) :=
  (hcNativeSelectorPathLaw n hn h).bind (fun p =>
    (PMF.uniformOfFintype' (Reg h)).map (fun bits => (p,bits)))

private theorem fair_costed_as_uniform (k : ℕ) : fairBitsCosted k =
    (PMF.uniformOfFintype' (Reg k)).map (fun bits => (bits,k)) := by
  ext z
  rcases z with ⟨bits,c⟩
  rw [fair_bit_program_joint_distribution,PMF.map_apply]
  rw [tsum_eq_single bits]
  · simp [eq_comm]
  · intro b hb
    simp [Ne.symm hb]

/-- Both returned seed components and their accumulated actual bit cost. -/
theorem hcNativePreheatSeedLaw_joint (n : ℕ) (hn : 0<n) (a d h : ℕ) :
    (hcNativePreheatSeedLaw n hn h).map
      (fun s => ((s.vertex,s.coin a d),s.bitCost))=hcFiniteSeedRun n hn a d h := by
  unfold hcFiniteSeedRun hcDyadicCoinRun
  rw [← hcNativeSelectorPathLaw_joint,fair_costed_as_uniform]
  simp only [hcNativePreheatSeedLaw,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,
    PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,
    HCNativePreheatSeed.vertex,HCNativePreheatSeed.coin,HCNativePreheatSeed.bitCost]

/-- Computable seed history denotation. The runtime does not enumerate it. -/
def hcNativePreheatSeedPaths (n : ℕ) (hn : 0<n) (h : ℕ) : List (HCNativePreheatSeed n h) :=
  (hcNativeSelectorPaths n hn h).flatMap (fun p =>
    (List.ofFn ((bitVecEquiv h).symm)).map (fun bits => (p,bits)))

def hcNativePreheatPaths (n : ℕ) (hn : 0<n) (h : ℕ) : ℕ → List (List (HCNativePreheatSeed n h))
  | 0 => [[]]
  | r+1 => (hcNativePreheatPaths n hn h r).flatMap (fun tr =>
      (hcNativePreheatSeedPaths n hn h).map (fun s => tr++[s]))

noncomputable def hcNativePreheatPathLaw (n : ℕ) (hn : 0<n) (h : ℕ) :
    ℕ → PMF (List (HCNativePreheatSeed n h))
  | 0 => PMF.pure []
  | r+1 => (hcNativePreheatPathLaw n hn h r).bind (fun tr =>
      (hcNativePreheatSeedLaw n hn h).map (fun s => tr++[s]))

/-- Chronological head-first updates from an actual classical input. -/
def hcNativePreheatTraceRun {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (a d h : ℕ) : List (HCNativePreheatSeed n h) → HCConfig G → HCConfig G
  | [],x => x
  | s::tr,x => hcNativePreheatTraceRun G Ls hmem a d h tr
      (hcListUpdate G s.vertex (Ls s.vertex) (hmem s.vertex) (s.coin a d) x)

def hcNativePreheatTraceCost {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) : ℕ :=
  (tr.map HCNativePreheatSeed.bitCost).sum

def hcNativePreheatTraceState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (a d h : ℕ) (tr : List (HCNativePreheatSeed n h)) : HCConfig G :=
  hcNativePreheatTraceRun G Ls hmem a d h tr (hcEmpty G)

private theorem preheat_trace_append {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (a d h : ℕ) (xs ys : List (HCNativePreheatSeed n h)) (x : HCConfig G) :
    hcNativePreheatTraceRun G Ls hmem a d h (xs++ys) x =
      hcNativePreheatTraceRun G Ls hmem a d h ys (hcNativePreheatTraceRun G Ls hmem a d h xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons s xs ih => exact ih _

/-- Exact original joint (actual legal bit string, fresh-bit cost) law.
This preserves cost/output correlation, not only their separate marginals. -/
theorem hcNativePreheatPathLaw_joint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) :
    (hcNativePreheatPathLaw n hn h r).map
      (fun tr => (hcNativePreheatTraceState G Ls hmem a d h tr,hcNativePreheatTraceCost tr)) =
        hcListPreheatRun G Ls hmem hn a d h r := by
  induction r with
  | zero => simp [hcNativePreheatPathLaw,hcListPreheatRun,hcNativePreheatTraceState,
      hcNativePreheatTraceRun,hcNativePreheatTraceCost,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,PMF.pure_map]
  | succ r ih =>
    rw [hcNativePreheatPathLaw,PMF.map_bind,hcListPreheatRun,
      ← ih,← hcNativePreheatSeedLaw_joint]
    simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,PMF.bind_map,PMF.map_comp,
      Function.comp_def]
    congr 1
    funext tr
    simp only [hcNativePreheatTraceState,
      preheat_trace_append,hcNativePreheatTraceRun,hcNativePreheatTraceCost,
      List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero]

private theorem joint_sum_flatMap {A M : Type} [AddCommMonoid M]
    (xs : List A) (f : A → List M) :
    (xs.flatMap f).sum=(xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem joint_bit_words_sum {M : Type} [AddCommMonoid M]
    (k : ℕ) (f : Reg k → M) :
    ((List.ofFn ((bitVecEquiv k).symm)).map f).sum=∑ bits,f bits := by
  rw [List.map_ofFn,List.sum_ofFn]
  exact (bitVecEquiv k).symm.sum_comp f

private theorem joint_uniform_expectation (k : ℕ) (f : Reg k → ℝ≥0∞) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (PMF.uniformOfFintype' (Reg k)) f =
      ∑ bits,((2 : ℝ≥0∞)^k)⁻¹*f bits := by
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation,tsum_fintype,PMF.uniformOfFintype'_apply,card_reg,
    Nat.cast_pow,Nat.cast_ofNat]

private theorem joint_selector_paths_succ {M : Type} [AddCommMonoid M]
    (n : ℕ) (hn : 0<n) (L : ℕ) (f : HCNativeSelectorPath n → M) :
    ((hcNativeSelectorPaths n hn (L+1)).map f).sum =
      ∑ bits : Reg (Nat.clog 2 n),
        match decodeBoundedBits (Nat.clog 2 n) n bits with
        | some v => f ⟨v,[bits]⟩
        | none => ((hcNativeSelectorPaths n hn L).map (fun p => f ⟨p.vertex,bits::p.draws⟩)).sum := by
  change (((List.ofFn ((bitVecEquiv (Nat.clog 2 n)).symm)).flatMap (fun bits =>
    match decodeBoundedBits (Nat.clog 2 n) n bits with
    | some v => [⟨v,[bits]⟩]
    | none => (hcNativeSelectorPaths n hn L).map (fun p => ⟨p.vertex,bits::p.draws⟩))).map f).sum=_
  rw [List.map_flatMap,joint_sum_flatMap,joint_bit_words_sum]
  apply Finset.sum_congr rfl
  intro bits _
  split <;> simp [Function.comp_def]

private theorem joint_weight_add (a b : ℕ) :
    ((2 : ℝ≥0∞)^(a+b))⁻¹=((2 : ℝ≥0∞)^a)⁻¹*((2 : ℝ≥0∞)^b)⁻¹ := by
  simp [pow_add,ENNReal.mul_inv]

/-- The actual finite selector instrument, including all incurred bit costs,
has exactly its source PMF weights for every nonnegative observable. -/
theorem hcNativeSelectorPathLaw_expectation (n : ℕ) (hn : 0<n) (L : ℕ)
    (f : HCNativeSelectorPath n → ℝ≥0∞) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (hcNativeSelectorPathLaw n hn L) f =
      ((hcNativeSelectorPaths n hn L).map (fun p => ((2 : ℝ≥0∞)^p.bitCost)⁻¹*f p)).sum := by
  induction L generalizing f with
  | zero => simp [hcNativeSelectorPathLaw,hcNativeSelectorPaths,
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_pure,HCNativeSelectorPath.bitCost]
  | succ L ih =>
    rw [hcNativeSelectorPathLaw,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_bind,joint_uniform_expectation,
      joint_selector_paths_succ]
    apply Finset.sum_congr rfl
    intro bits _
    cases hd : decodeBoundedBits (Nat.clog 2 n) n bits with
    | some v => simp [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_pure,HCNativeSelectorPath.bitCost]
    | none =>
      rw [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_map,ih,← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      simp only [HCNativeSelectorPath.bitCost,List.length_cons,Nat.mul_add,Nat.mul_one,
        joint_weight_add]
      simp [mul_assoc,mul_comm]

/-- Chronological actual bits; each coin follows the actually stopped
selector, without consuming unused rejection suffixes. -/
def hcNativePreheatTraceBits {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) : List Bool :=
  tr.flatMap (fun s => s.1.draws.flatMap (fun bits => List.ofFn bits) ++ List.ofFn s.2)

theorem hcNativePreheatTraceBits_length {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) :
    (hcNativePreheatTraceBits tr).length=hcNativePreheatTraceCost tr := by
  have hl (p : HCNativeSelectorPath n) :
      (p.draws.flatMap (fun bits => List.ofFn bits)).length=p.bitCost := by
    unfold HCNativeSelectorPath.bitCost
    induction p.draws with
    | nil => simp
    | cons b bs ih => simp [ih,Nat.mul_add,add_comm]
  induction tr with
  | nil => rfl
  | cons s tr ih =>
    simp only [hcNativePreheatTraceBits,List.flatMap_cons,List.length_append,
      List.length_ofFn,hl,hcNativePreheatTraceCost,List.map_cons,List.sum_cons,
      HCNativePreheatSeed.bitCost] at *
    omega

/-- The same flattened observed outcomes drive the literal fresh-bit word. -/
def hcNativePreheatTraceEvents {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) : List HCNativeEvent :=
  hcNativeFairEvents 0 (hcNativePreheatTraceBits tr).length (hcNativePreheatTraceBits tr).get

noncomputable def hcNativePreheatTraceOutput {I : Type} [Fintype I] [DecidableEq I]
    {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  hcNativeFairOutput (hcNativePreheatTraceBits tr).length (hcNativePreheatTraceBits tr).get X

theorem hcNativePreheatTraceEvents_bill {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) :
    hcNativeBill (hcNativePreheatTraceEvents tr)=
      let c := hcNativePreheatTraceCost tr
      ⟨c,c,c,c,0,0,(if c=0 then 0 else 1)⟩ := by
  rw [hcNativePreheatTraceEvents,hcNativeFairEvents_bill,hcNativePreheatTraceBits_length]

theorem hcNativePreheatTraceOutput_eq {I : Type} [Fintype I] [DecidableEq I]
    {n h : ℕ} (tr : List (HCNativePreheatSeed n h)) (X : Matrix I I ℂ) :
    hcNativePreheatTraceOutput tr X=((2 : ℂ)^hcNativePreheatTraceCost tr)⁻¹ • X := by
  rw [hcNativePreheatTraceOutput,hcNativeFairOutput_eq,hcNativePreheatTraceBits_length]

private theorem preheat_seed_expectation (n : ℕ) (hn : 0<n) (h : ℕ)
    (f : HCNativePreheatSeed n h → ℝ≥0∞) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (hcNativePreheatSeedLaw n hn h) f =
      ((hcNativePreheatSeedPaths n hn h).map (fun s => ((2 : ℝ≥0∞)^s.bitCost)⁻¹*f s)).sum := by
  rw [hcNativePreheatSeedLaw,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_bind,hcNativeSelectorPathLaw_expectation]
  unfold hcNativePreheatSeedPaths
  rw [List.map_flatMap,joint_sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_map,joint_uniform_expectation,← Finset.mul_sum]
  simp only [List.map_map,Function.comp_def]
  rw [joint_bit_words_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  simp only [HCNativePreheatSeed.bitCost,joint_weight_add,mul_assoc]

/-- Exact weighted finite denotation of the same actual chronological history
law; no history is deleted, conditioned on success or charged its mean. -/
theorem hcNativePreheatPathLaw_expectation (n : ℕ) (hn : 0<n) (h r : ℕ)
    (f : List (HCNativePreheatSeed n h) → ℝ≥0∞) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation (hcNativePreheatPathLaw n hn h r) f =
      ((hcNativePreheatPaths n hn h r).map (fun tr =>
        ((2 : ℝ≥0∞)^hcNativePreheatTraceCost tr)⁻¹*f tr)).sum := by
  induction r generalizing f with
  | zero => simp [hcNativePreheatPathLaw,hcNativePreheatPaths,
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_pure,hcNativePreheatTraceCost]
  | succ r ih =>
    rw [hcNativePreheatPathLaw,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_bind,ih]
    conv_rhs => rw [hcNativePreheatPaths]
    rw [List.map_flatMap,joint_sum_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro tr _
    rw [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation_map,preheat_seed_expectation,← List.sum_map_mul_left]
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp [hcNativePreheatTraceCost,List.sum_append,HCNativePreheatSeed.bitCost,
      joint_weight_add,mul_assoc]

private theorem joint_event_point {A : Type} (p : PMF A) (a : A) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z=a)=p a := by
  classical
  simp [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation]

private theorem joint_map_point {A B : Type} [DecidableEq B]
    (p : PMF A) (f : A → B) (z : B) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation p (fun a => if f a=z then 1 else 0)=(p.map f) z := by
  rw [← joint_event_point,Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
  unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
  intro a
  by_cases ha : f a=z <;> simp [ha]

/-- Grouping the actual bit histories by BOTH their output and incurred cost
recovers the original full joint law, including all rejected prefixes. -/
theorem hcNativePreheatPaths_joint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (z : HCConfig G × ℕ) :
    ((hcNativePreheatPaths n hn h r).map (fun tr =>
      if (hcNativePreheatTraceState G Ls hmem a d h tr,hcNativePreheatTraceCost tr)=z
      then ((2 : ℝ≥0∞)^hcNativePreheatTraceCost tr)⁻¹ else 0)).sum =
        hcListPreheatRun G Ls hmem hn a d h r z := by
  classical
  have he := hcNativePreheatPathLaw_expectation n hn h r (fun tr =>
    if (hcNativePreheatTraceState G Ls hmem a d h tr,hcNativePreheatTraceCost tr)=z then 1 else 0)
  have hp := joint_map_point (hcNativePreheatPathLaw n hn h r)
    (fun tr => (hcNativePreheatTraceState G Ls hmem a d h tr,hcNativePreheatTraceCost tr)) z
  rw [hcNativePreheatPathLaw_joint] at hp
  simpa only [mul_ite,mul_one,mul_zero] using he.symm.trans hp

/-- The same finite path/weight statement for the full selector joint law. -/
theorem hcNativeSelectorPaths_joint (n : ℕ) (hn : 0<n) (L : ℕ) (z : Fin n × ℕ) :
    ((hcNativeSelectorPaths n hn L).map (fun p => if (p.vertex,p.bitCost)=z
      then ((2 : ℝ≥0∞)^p.bitCost)⁻¹ else 0)).sum=hcSelectorRun n hn L z := by
  classical
  have he := hcNativeSelectorPathLaw_expectation n hn L (fun p =>
    if (p.vertex,p.bitCost)=z then 1 else 0)
  have hp := joint_map_point (hcNativeSelectorPathLaw n hn L)
    (fun p => (p.vertex,p.bitCost)) z
  rw [hcNativeSelectorPathLaw_joint] at hp
  simpa only [mul_ite,mul_one,mul_zero] using he.symm.trans hp

private theorem joint_filtered_weights_finite {A : Type} (xs : List A)
    (P : A → Prop) [DecidablePred P] (k : A → ℕ) :
    ((xs.map (fun a => if P a then ((2 : ℝ≥0∞)^k a)⁻¹ else 0)).sum)≠⊤ := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ENNReal.add_ne_top]
    exact ⟨by split_ifs <;> simp,ih⟩

private theorem joint_filtered_matrix_sum {A I : Type} [Fintype I] [DecidableEq I]
    (xs : List A) (P : A → Prop) [DecidablePred P] (k : A → ℕ) (X : Matrix I I ℂ) :
    ((xs.map (fun a => if P a then ((2 : ℂ)^k a)⁻¹ • X else 0)).sum)=
      (((xs.map (fun a => if P a then ((2 : ℝ≥0∞)^k a)⁻¹ else 0)).sum).toReal : ℂ) • X := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [ENNReal.toReal_add (by split_ifs <;> simp) (joint_filtered_weights_finite xs P k),
      Complex.ofReal_add,add_smul]
    by_cases ha : P a
    · simp [ha]
    · simp [ha]

/-- Group the actual physical bit instruments by their joint classical output
and cost. Arbitrary retained complex/reference inputs remain unnormalized. -/
noncomputable def hcNativePreheatJointOutput {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (z : HCConfig G × ℕ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ((hcNativePreheatPaths n hn h r).map (fun tr =>
    if (hcNativePreheatTraceState G Ls hmem a d h tr,hcNativePreheatTraceCost tr)=z
    then hcNativePreheatTraceOutput tr X else 0)).sum

theorem hcNativePreheatJointOutput_eq {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (z : HCConfig G × ℕ) (X : Matrix I I ℂ) :
    hcNativePreheatJointOutput G Ls hmem hn a d h r z X =
      ((hcListPreheatRun G Ls hmem hn a d h r z).toReal : ℂ) • X := by
  unfold hcNativePreheatJointOutput
  simp_rw [hcNativePreheatTraceOutput_eq]
  rw [joint_filtered_matrix_sum,hcNativePreheatPaths_joint]

private theorem preheat_paths_marginal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (x : HCConfig G) :
    ((hcNativePreheatPaths n hn h r).map (fun tr =>
      if hcNativePreheatTraceState G Ls hmem a d h tr=x
      then ((2 : ℝ≥0∞)^hcNativePreheatTraceCost tr)⁻¹ else 0)).sum =
        hcListPreheatLaw G Ls hmem hn a d h r x := by
  classical
  have he := hcNativePreheatPathLaw_expectation n hn h r (fun tr =>
    if hcNativePreheatTraceState G Ls hmem a d h tr=x then 1 else 0)
  have hm : (hcNativePreheatPathLaw n hn h r).map
      (hcNativePreheatTraceState G Ls hmem a d h) =
        hcListPreheatLaw G Ls hmem hn a d h r := by
    rw [hcListPreheatLaw,← hcNativePreheatPathLaw_joint,PMF.map_comp]
    rfl
  have hp := joint_map_point (hcNativePreheatPathLaw n hn h r)
    (hcNativePreheatTraceState G Ls hmem a d h) x
  rw [hm] at hp
  simpa only [mul_ite,mul_one,mul_zero] using he.symm.trans hp

/-- Ordinary forgetting of the bit ledger; no conditional normalization. -/
noncomputable def hcNativePreheatOutput {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (x : HCConfig G) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ((hcNativePreheatPaths n hn h r).map (fun tr =>
    if hcNativePreheatTraceState G Ls hmem a d h tr=x then hcNativePreheatTraceOutput tr X else 0)).sum

theorem hcNativePreheatOutput_eq {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (x : HCConfig G) (X : Matrix I I ℂ) :
    hcNativePreheatOutput G Ls hmem hn a d h r x X =
      ((hcListPreheatLaw G Ls hmem hn a d h r x).toReal : ℂ) • X := by
  unfold hcNativePreheatOutput
  simp_rw [hcNativePreheatTraceOutput_eq]
  rw [joint_filtered_matrix_sum,preheat_paths_marginal]

/-- The actual physical bit instruments supply each classical output mass,
then that output runs the original initialized loading/native preparation. -/
noncomputable def hcNativePreheatedPreparedDensity {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (vs : List (Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ x : HCConfig G, (hcNativePreheatOutput G Ls hmem hn a d h r x (1 : Matrix Unit Unit ℂ) () ()) •
    hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val

theorem hcNativePreheatedPreparedDensity_eq {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (hn : 0<n) (a d h r : ℕ) (vs : List (Fin n)) :
    hcNativePreheatedPreparedDensity G Ls hmem hn a d h r vs =
      hcNativePaidPreparedDensity G Ls hmem hn a d h r vs := by
  unfold hcNativePreheatedPreparedDensity hcNativePaidPreparedDensity
  simp_rw [hcNativePreheatOutput_eq]
  simp

end QuantumAlgorithmResearch.CouplingWarmStart
