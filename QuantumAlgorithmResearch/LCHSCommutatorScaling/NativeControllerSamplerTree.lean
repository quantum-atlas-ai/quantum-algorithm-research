import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplerLoop
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual bounded sampler trees. Histories, receipts and the potential below
are proof observations only. Every branch is a real HybridController.step and
all counter words remain at their actual fixed width until the paid drain.
The stopping cut is the live activeCoin instruction, before the last coin.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical BigOperators

namespace SamplerTree
abbrev Leaf (n : ℕ) := HybridController.Frontier.Leaf (Fintype.card Label) (Fintype.card Bank) n
abbrev Receipt (n : ℕ) := HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n

/-- Chronological, false-before-true enumeration, with all 2^k leaves. -/
def histories : ℕ → List Bits
  | 0 => [[]]
  | k+1 => [false,true].flatMap fun bit => (histories k).map (List.cons bit)

theorem history_length (k : ℕ) (bits : Bits) (h : bits ∈ histories k) : bits.length=k := by
  induction k generalizing bits with
  | zero =>
    simp only [histories,List.mem_singleton] at h
    subst bits
    rfl
  | succ k ih =>
    simp only [histories,List.mem_flatMap,List.mem_map] at h
    obtain ⟨bit,_,tail,ht,rfl⟩ := h
    simp only [List.length_cons,ih tail ht]

theorem histories_count (k : ℕ) : (histories k).length=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [histories,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_map,ih,pow_succ]
    omega

/-- This covers classical instructions, coin pushes, and the final zero-word
drain on every path. It is neither machine data nor an added input promise. -/
def potential (k width accumulated : ℕ) : ℕ :=
  40*(k+1)*(width+k+accumulated+1)^2

theorem potential_zero (width accumulated : ℕ) :
    20*(1+width)^2 ≤ potential 0 width accumulated := by
  have hs : (1+width)^2≤(width+0+accumulated+1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  dsimp only [potential]
  nlinarith

theorem potential_step (k width accumulated : ℕ) :
    (10*(1+width)^2+1)+(2*accumulated+4)+potential k width (accumulated+1)≤
      potential (k+1) width accumulated := by
  let q := width+(k+1)+accumulated+1
  have hq : 1≤q := by dsimp only [q]; omega
  have hw : (1+width)^2≤q^2 := Nat.pow_le_pow_left (by dsimp only [q]; omega) 2
  have ha : accumulated+1≤q := by dsimp only [q]; omega
  have hq2 : q≤q^2 := by nlinarith only [hq]
  have he : width+k+(accumulated+1)+1=q := by dsimp only [q]; omega
  dsimp only [potential]
  rw [he]
  change (10*(1+width)^2+1)+(2*accumulated+4)+40*(k+1)*q^2≤40*(k+1+1)*q^2
  nlinarith only [hw,ha,hq2,hq]

def coinHistory (events : List HybridController.Event) : Bits :=
  events.filterMap fun event => match event with
    | .coin bit => some bit
    | _ => none

theorem coinHistory_append (a b : List HybridController.Event) :
    coinHistory (a++b)=coinHistory a++coinHistory b :=
  by simp only [coinHistory,List.filterMap_append]

theorem coinHistory_classical (ticks : ℕ) :
    coinHistory (List.replicate ticks .classical)=[] := by
  induction ticks with
  | zero => rfl
  | succ ticks ih => simpa only [List.replicate_succ,coinHistory,
      List.filterMap_cons_none] using ih

def finalStore (S : Store) (bits : Bits) : Store :=
  Function.update (Function.update S .coinCount []) .sampleReverse
    (bits.reverse++S .sampleReverse)

def finalConfig {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  samplerConfig .activeCoin (putIO (putCounter v (false,none)) none)
    (finalStore S bits) (((1/2 : ℂ)^bits.length) • X)

theorem finalStore_nil (S : Store) : finalStore S []=Function.update S .coinCount [] := by
  simp only [finalStore,List.reverse_nil,List.nil_append]
  apply Function.update_eq_self

theorem finalStore_cons (S : Store) (output : Bits) (bit : Bool) (tail : Bits) :
    finalStore (Function.update (Function.update S .coinCount output)
        .sampleReverse (bit::S .sampleReverse)) tail=finalStore S (bit::tail) := by
  funext bank
  by_cases hc : bank=Bank.coinCount
  · subst bank
    simp [finalStore]
  · by_cases hs : bank=Bank.sampleReverse
    · subst bank
      simp [finalStore,List.reverse_cons,List.append_assoc]
    · simp [finalStore,hc,hs]

theorem finalConfig_cons {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (output : Bits) (bit : Bool) (tail : Bits) :
    finalConfig (putCounter v (true,none))
      (Function.update (Function.update S .coinCount output)
        .sampleReverse (bit::S .sampleReverse)) ((1/2 : ℂ) • X) tail=
      finalConfig v S X (bit::tail) := by
  simp only [finalConfig,finalStore_cons,sampling_put_put_counter,List.length_cons,
    pow_succ,smul_smul]

/-- An exact description of each actual leaf, including its coin trace and
both classical resource counters. Zero-operator leaves are included. -/
structure Good {n : ℕ} (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bound : ℕ) (bits : Bits) (leaf : Leaf n) : Prop where
  last_eq : leaf.receipt.last=finalConfig v S X bits
  public_eq : leaf.receipt.charge.public=⟨bits.length,0,0,0,0⟩
  coins_eq : coinHistory leaf.receipt.events=bits
  elapsed_le : leaf.elapsed≤bound
  classical_le : leaf.receipt.charge.classical≤bound

theorem good_hit {n : ℕ} (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bound : ℕ) (bits : Bits) (leaf : Leaf n) (h : Good v S X bound bits leaf) :
    samplerActiveHit leaf.receipt.last=true := by
  rw [h.last_eq]
  simp [finalConfig,samplerActiveHit,samplerConfig,
    NativeControllerAssembly.mapConfig,sourceConfig]

theorem public_append {n : ℕ} (a b : Receipt n) :
    (HybridController.Frontier.appendReceipt a b).charge.public=
      a.charge.public.add b.charge.public := rfl

theorem good_cons {n : ℕ} (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (k width : ℕ) (output : Bits) (bit : Bool) (tail : Bits) (child : Leaf n)
    (paid : Receipt n) (ticks : ℕ)
    (hc : Good (putCounter v (true,none))
      (Function.update (Function.update S .coinCount output)
        .sampleReverse (bit::S .sampleReverse)) ((1/2 : ℂ) • X)
      (potential k width ((S .sampleReverse).length+1)) tail child)
    (ht : ticks≤10*(1+width)^2+1)
    (hp : paid.charge.classical≤10*(1+width)^2+1)
    (hpub : paid.charge.public=HybridController.zeroPublic)
    (hevents : coinHistory paid.events=[]) :
    Good v S X (potential (k+1) width (S .sampleReverse).length) (bit::tail)
      (HybridController.FrontierCalls.prepend ticks paid
        (HybridController.Frontier.lift
          (samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
            (putCounter v (true,none)) (Function.update S .coinCount output) X bit)
          child)) := by
  constructor
  · change child.receipt.last=finalConfig v S X (bit::tail)
    rw [hc.last_eq,finalConfig_cons]
  · change (paid.charge.add
      ((samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
        (putCounter v (true,none)) (Function.update S .coinCount output) X bit).charge.add
        child.receipt.charge)).public=_
    change paid.charge.public.add
      ((⟨1,0,0,0,0⟩ : HybridController.PublicCharge).add child.receipt.charge.public)=_
    rw [hpub,hc.public_eq]
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,List.length_cons,Nat.zero_add,Nat.add_zero,
      Nat.add_comm]
  · change coinHistory (paid.events++
      ((samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
        (putCounter v (true,none)) (Function.update S .coinCount output) X bit).events++
        child.receipt.events))=_
    rw [coinHistory_append,coinHistory_append,hevents,hc.coins_eq]
    rfl
  · change ticks+(child.elapsed+1)≤_
    have hchild := hc.elapsed_le
    have hbudget := potential_step k width (S .sampleReverse).length
    omega
  · change paid.charge.classical+
      ((samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
        (putCounter v (true,none)) (Function.update S .coinCount output) X bit).charge.classical+
        child.receipt.charge.classical)≤_
    have hchild := hc.classical_le
    have hbudget := potential_step k width (S .sampleReverse).length
    have hcoin : (samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
        (putCounter v (true,none)) (Function.update S .coinCount output) X bit).charge.classical=
        2*(S .sampleReverse).length+4 := by simp [samplerCoinReceipt]
    rw [hcoin]
    omega

/-- Expand one genuinely requested sample coin inside the active-coin cut. -/
theorem coin_frontier {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (depth : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.Frontier.run lowered B samplerActiveHit (depth+1)
        (samplerConfig .sampleCoin v S X)=
      [false,true].flatMap (fun bit =>
        (HybridController.Frontier.run lowered B samplerActiveHit depth
          (samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse v S X bit).last).map
            (HybridController.Frontier.lift
              (samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse v S X bit))) := by
  have hh : samplerActiveHit (samplerConfig .sampleCoin v S X)=false := by
    simp [samplerActiveHit,samplerConfig,NativeControllerAssembly.mapConfig,sourceConfig]
  rw [HybridController.Frontier.run,if_neg (by simpa only [hh] using Bool.false_ne_true),
    sampler_sample_coin]
  simp only [List.flatMap_map]

/-- The actual source sampler reaches the active-coin cut on EVERY history.
The whole ordered frontier is enumerated, not just a chosen positive-mass leaf.
All caller conditions concern its actual internal tapes; original-input
consumers discharge them from the paid setup/reset path. -/
theorem execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (k : ℕ) :
    ∀ (depth : ℕ) (v : Local) (S : Store) (input : Bits)
      (X : Operator (HybridController.Dimension n)),
    potential k input.length (S .sampleReverse).length≤depth →
    S .coinCount=input → S .counterTemporary=[] →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=k →
    ∃ leaves : Bits → Leaf n,
      HybridController.Frontier.run lowered B samplerActiveHit depth
        (samplerConfig (.decrement .coinCount .borrow) v S X)=
          (histories k).map leaves ∧
      ∀ bits ∈ histories k,
        Good v S X (potential k input.length (S .sampleReverse).length) bits (leaves bits) := by
  induction k with
  | zero =>
    intro depth v S input X hdepth hb ht hk
    obtain ⟨ticks,hr,hclock⟩ := sampler_next_active v S input hb ht hk
    have hticks : ticks≤20*(1+input.length)^2 :=
      (sampler_ticks_le_clock ticks _ _ hr).trans hclock
    have hbound := potential_zero input.length (S .sampleReverse).length
    have htd : ticks≤depth := hticks.trans (hbound.trans hdepth)
    let receipt : Receipt n := HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig .activeCoin (putIO (putCounter v (false,none)) none)
          (Function.update S .coinCount []))) X ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (sourceConfig (.decrement .coinCount .borrow) v S))
    let leaf : Leaf n := ⟨ticks,receipt⟩
    refine ⟨fun _ => leaf,?_,?_⟩
    · rw [show depth=ticks+(depth-ticks) by omega,
        sampler_classical_advance B ticks (depth-ticks) _ _ _ _ _ _ X hr]
      have hh : samplerActiveHit
          (samplerConfig .activeCoin (putIO (putCounter v (false,none)) none)
            (Function.update S .coinCount []) X)=true := by
        simp [samplerActiveHit,samplerConfig,NativeControllerAssembly.mapConfig,sourceConfig]
      rw [HybridController.Frontier.run_of_hit lowered B samplerActiveHit _ _ hh]
      change [HybridController.FrontierCalls.prepend ticks receipt
        ⟨0,HybridController.Frontier.emptyReceipt receipt.last⟩]=[leaf]
      simp only [HybridController.FrontierCalls.prepend,Nat.add_zero,
        HybridController.Frontier.appendReceipt_empty_right]
      rfl
    · intro bits hbits
      simp only [histories,List.mem_singleton] at hbits
      subst bits
      constructor
      · simp only [leaf,receipt,HybridController.classicalReceipt,finalConfig,
          List.length_nil,pow_zero,one_smul,finalStore_nil,samplerConfig]
      · rfl
      · exact coinHistory_classical ticks
      · exact hticks.trans hbound
      · exact hclock.trans hbound
  | succ k ih =>
    intro depth v S input X hdepth hb ht hk
    have hp : 0<Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input := by omega
    obtain ⟨output,hlen,hvalue,ticks,hr,hclock⟩ := sampler_next_sample v S input hb ht hp
    have hticks : ticks≤10*(1+input.length)^2+1 :=
      (sampler_ticks_le_clock ticks _ _ hr).trans hclock
    have hchildValue : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue output=k := by omega
    let T := Function.update S .coinCount output
    let paid : Receipt n := HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig .sampleCoin (putCounter v (true,none)) T)) X ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (sourceConfig (.decrement .coinCount .borrow) v S))
    let coin (bit : Bool) : Receipt n :=
      samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
        (putCounter v (true,none)) T X bit
    let restDepth := depth-ticks-1
    have hbudget := potential_step k input.length (S .sampleReverse).length
    have hres : potential k input.length ((S .sampleReverse).length+1)≤restDepth := by
      dsimp only [restDepth]
      omega
    have htd : ticks+1≤depth := by omega
    have children : ∀ bit : Bool,∃ leaves : Bits → Leaf n,
        HybridController.Frontier.run lowered B samplerActiveHit restDepth (coin bit).last=
          (histories k).map leaves ∧
        ∀ bits ∈ histories k,Good (putCounter v (true,none))
          (Function.update T .sampleReverse (bit::S .sampleReverse)) ((1/2 : ℂ) • X)
          (potential k input.length ((S .sampleReverse).length+1)) bits (leaves bits) := by
      intro bit
      have hc := ih restDepth (putCounter v (true,none))
        (Function.update T .sampleReverse (bit::S .sampleReverse)) output ((1/2 : ℂ) • X)
        (by simpa only [hlen,Function.update_self,List.length_cons] using hres)
        (by simp [T]) (by simp [T,ht]) hchildValue
      simpa only [coin,samplerCoinReceipt,T,Function.update_of_ne (by decide :
        Bank.sampleReverse≠Bank.coinCount),hlen,Function.update_self,List.length_cons] using hc
    choose child childRun childGood using children
    let leaves : Bits → Leaf n := fun bits =>
      match bits with
      | [] => HybridController.FrontierCalls.prepend ticks paid
          (HybridController.Frontier.lift (coin false) (child false []))
      | bit::tail => HybridController.FrontierCalls.prepend ticks paid
          (HybridController.Frontier.lift (coin bit) (child bit tail))
    refine ⟨leaves,?_,?_⟩
    · have hpref := sampler_classical_advance B ticks (restDepth+1)
        (.decrement .coinCount .borrow) .sampleCoin v (putCounter v (true,none)) S T X hr
      rw [show ticks+(restDepth+1)=depth by dsimp only [restDepth]; omega] at hpref
      rw [hpref,coin_frontier]
      simp only [List.map_flatMap,List.map_map,Function.comp_def]
      simp_rw [show ∀ bit : Bool,
        HybridController.Frontier.run lowered B samplerActiveHit restDepth
          (samplerCoinReceipt (.decrement .coinCount .borrow) .sampleReverse
            (putCounter v (true,none)) T X bit).last=(histories k).map (child bit) by
          intro bit; exact childRun bit]
      simp only [histories,List.map_flatMap,List.map_map,Function.comp_def,leaves,coin,paid]
    · intro bits hbits
      simp only [histories,List.mem_flatMap,List.mem_map] at hbits
      obtain ⟨bit,_,tail,htail,rfl⟩ := hbits
      change Good v S X _ (bit::tail)
        (HybridController.FrontierCalls.prepend ticks paid
          (HybridController.Frontier.lift (coin bit) (child bit tail)))
      exact good_cons v S X k input.length output bit tail (child bit tail) paid ticks
        (childGood bit tail htail) hticks hclock rfl (coinHistory_classical ticks)

end SamplerTree
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
