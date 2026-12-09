import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerWordPipeline
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSpace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatch
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Resource composition for actual trial components.
Native compilation keeps its already paid H^12 clock. Copies and cleanup use
the exact final byte lengths, never the native machine's coarse peak height.
These statements do not prove the complete capped controller or its retry law.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialResources
open Turing

open scoped Classical BigOperators

def maximalBudget (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ) : ℕ :=
  1+NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^w-1)

theorem sampled_bounds (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w r : ℕ) (hr : r<2^w) :
    let H := maximalBudget A Ω T E Z n p q i₀ w
    1 ≤ H ∧ NativeWord.budgetParameter A Ω T E Z n p q i₀ r ≤ H ∧
      (NativeWord.combinedInput A Ω T E Z n p q i₀ r).length ≤ H ∧ n ≤ H := by
  dsimp only
  have hb := NativeWord.original_budget_bounds A Ω T E Z n p q i₀ r
  have hm := NativeControllerResources.sampled_budget_le A Ω T E Z n p q i₀ w r hr
  have hmax : NativeWord.budgetParameter A Ω T E Z n p q i₀ r ≤
      maximalBudget A Ω T E Z n p q i₀ w := by
    unfold maximalBudget
    omega
  exact ⟨by unfold maximalBudget; omega,hmax,hb.2.1.trans hmax,hb.2.2.2.trans hmax⟩

/-- This linear byte bound comes from the complete original-input producer,
not from a supplied numerical table, output promise, or H^12 peak. -/
theorem original_io_bound :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (w r : ℕ),r<2^w →
    1+(NativeWord.combinedInput A Ω T E Z n p q i₀ r).length+
      (NativeWord.expectedOutput A Ω T E Z n p q i₀ r).length ≤
        C*maximalBudget A Ω T E Z n p q i₀ w := by
  obtain ⟨C,hC,hG⟩ := NativeWord.stack_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ w r hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hIO⟩ :=
    hG A Ω T E Z ha haw he he1 hz hz1 n p q i₀ r
  exact hIO.trans (Nat.mul_le_mul_left C (sampled_bounds A Ω T E Z n p q i₀ w r hr).2.1)

theorem chronological_length (n : ℕ) (ops : List NativeWord.Opcode) :
    (NativeChronology.Parser.chronologicalBytes n ops).length=
      (NativeWord.encode n ops).length := by
  obtain ⟨_,_,hP⟩ := NativeChronology.Parser.parser_execution
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hlen,_,_⟩ := hP n ops
  exact hlen

theorem field_length_le (params : Fin 6 → Bits) (i : Fin 6) :
    (params i).length ≤ (WordPipeline.sixFields params).length := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.entry_length [params 0,params 1,params 2,params 3,params 4,params 5] i.val
  fin_cases i <;> simpa [WordPipeline.sixFields,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.stream] using h

private theorem pack_cube_bound (x H : ℕ) (hx : x ≤ 3*H) :
    10000*x^3 ≤ 270000*H^3 := by
  calc
    10000*x^3 ≤ 10000*(3*H)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3)
    _ = 270000*H^3 := by ring

theorem pack_cost_le (params : Fin 6 → Bits) (H : ℕ)
    (hH : 1 ≤ H) (hI : (WordPipeline.sixFields params).length ≤ H) :
    WordPipeline.packCost params ≤ 1620000*H^3 := by
  have hf0 := (field_length_le params 0).trans hI
  have hf1 := (field_length_le params 1).trans hI
  have hf2 := (field_length_le params 2).trans hI
  have hf3 := (field_length_le params 3).trans hI
  have hf4 := (field_length_le params 4).trans hI
  have hf5 := (field_length_le params 5).trans hI
  have hs := hI
  simp only [WordPipeline.sixFields,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil] at hs
  have p5 := pack_cube_bound (1+(params 5).length) H (by omega)
  have p4 := pack_cube_bound (1+(params 4).length+((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)).length)) H (by omega)
  have p3 := pack_cube_bound (1+(params 3).length+((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)).length)) H (by omega)
  have p2 := pack_cube_bound (1+(params 2).length+((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)).length)) H (by omega)
  have p1 := pack_cube_bound (1+(params 1).length+((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)).length)) H (by omega)
  have p0 := pack_cube_bound (1+(params 0).length+((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 1)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)).length)) H (by omega)
  simp only [Nat.add_assoc] at p0 p1 p2 p3 p4 p5
  simp only [WordPipeline.packCost,List.length_append,List.length_nil,Nat.add_zero,Nat.add_assoc]
  omega

theorem transfer_cost_le (params : Fin 6 → Bits) (H : ℕ)
    (hH : 1 ≤ H) (hI : (WordPipeline.sixFields params).length ≤ H) :
    WordPipeline.transferCost params ≤ 10*H^2 := by
  have hm := Nat.mul_le_mul hI (show
    2*(WordPipeline.sixFields params).length+5 ≤ 2*H+5 by omega)
  dsimp only [WordPipeline.transferCost]
  nlinarith only [hm,hH]

def snapshotCoefficient (a : ℕ) : ℕ := 5*a^2+12*a+7

theorem snapshot_cost_le (output : Bits) (H a : ℕ)
    (hH : 1 ≤ H) (houtput : output.length ≤ a*H) :
    WordPipeline.snapshotCost output ≤ snapshotCoefficient a*H^2 := by
  have hm := Nat.mul_le_mul houtput (show 5*output.length+12 ≤ 5*(a*H)+12 by omega)
  have hh : H ≤ H^2 := by nlinarith only [hH]
  have h1 : 1 ≤ H^2 := Nat.one_le_pow 2 H (by omega)
  have ha := Nat.mul_le_mul_left (12*a) hh
  have h7 := Nat.mul_le_mul_left 7 h1
  calc
    WordPipeline.snapshotCost output ≤ (a*H)*(5*(a*H)+12)+7 :=
      Nat.add_le_add_right hm 7
    _ = 5*a^2*H^2+12*a*H+7 := by ring
    _ ≤ 5*a^2*H^2+12*a*H^2+7*H^2 := by omega
    _ = snapshotCoefficient a*H^2 := by unfold snapshotCoefficient; ring

theorem parser_cost_le (output : Bits) (H a parserC : ℕ)
    (hH : 1 ≤ H) (houtput : output.length ≤ a*H) :
    parserC*(1+output.length)^3 ≤ parserC*(a+1)^3*H^3 := by
  have hb : 1+output.length ≤ (a+1)*H := by nlinarith only [hH,houtput]
  have hp := Nat.mul_le_mul_left parserC (Nat.pow_le_pow_left hb 3)
  simpa only [mul_pow,Nat.mul_assoc] using hp

/-- Each dirty port is explicitly included. Actual mask completion provides
port0=(n+2).bits and empty ports1..4; the generic dispatcher never erases them
for free before this width is measured. -/
theorem mask_ports_length (n H : ℕ) (ports : Fin 5 → Bits)
    (hH : 1 ≤ H) (hn : n ≤ H)
    (h0 : ports 0=(n+2).bits) (hrest : ∀ i : Fin 5,i≠0 → ports i=[]) :
    ∀ i,(ports i).length ≤ 3*H := by
  intro i
  by_cases hi : i=0
  · subst i
    rw [h0]
    have hb := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (n+2)
    omega
  · rw [hrest i hi]
    exact Nat.zero_le _

theorem dispatch_width_le (bytes : Bits) (ports : Fin 5 → Bits) (H a k : ℕ)
    (hH : 1 ≤ H) (hbytes : bytes.length ≤ a*H)
    (hports : ∀ i,(ports i).length ≤ k*H) :
    1+bytes.length+NativeDispatch.portsTicks ports ≤ (a+5*k+6)*H := by
  have h0 := hports 0
  have h1 := hports 1
  have h2 := hports 2
  have h3 := hports 3
  have h4 := hports 4
  simp only [NativeDispatch.portsTicks,NativeDispatch.clearTicks,NativeDispatch.bodyStore]
  nlinarith only [hH,hbytes,h0,h1,h2,h3,h4]

theorem dispatch_cost_le (W H d s a k : ℕ) (hH : 1 ≤ H)
    (hW : W ≤ (a+5*k+6)*H) :
    NativeDispatch.dispatchResourceCoefficient d s*W^2+1 ≤
      (NativeDispatch.dispatchResourceCoefficient d s*(a+5*k+6)^2+1)*H^2 := by
  have hp := Nat.mul_le_mul_left (NativeDispatch.dispatchResourceCoefficient d s)
    (Nat.pow_le_pow_left hW 2)
  have h1 : 1 ≤ H^2 := Nat.one_le_pow 2 H (by omega)
  calc
    _ ≤ NativeDispatch.dispatchResourceCoefficient d s*((a+5*k+6)*H)^2+H^2 :=
      Nat.add_le_add hp h1
    _ = _ := by ring

def nonnativeCoefficient (a parserC : ℕ) : ℕ :=
  1620000+10+2*snapshotCoefficient a+parserC*(a+1)^3+3

/-- Only genuine final byte lengths enter copy costs. The existing native
clock is added once, with its original exponent. -/
theorem word_cost_le (nativeC parserC a H current : ℕ)
    (params : Fin 6 → Bits) (raw chronological : Bits)
    (hH : 1 ≤ H) (hcurrent : current ≤ H)
    (hinput : (WordPipeline.sixFields params).length ≤ H)
    (hraw : raw.length ≤ a*H) (hchrono : chronological.length ≤ a*H) :
    WordPipeline.wordCost nativeC parserC params current raw chronological ≤
      nativeC*H^12+nonnativeCoefficient a parserC*H^3 := by
  have hpack := pack_cost_le params H hH hinput
  have htransfer := transfer_cost_le params H hH hinput
  have hsraw := snapshot_cost_le raw H a hH hraw
  have hschrono := snapshot_cost_le chronological H a hH hchrono
  have hparse := parser_cost_le raw H a parserC hH hraw
  have hn := Nat.mul_le_mul_left nativeC (Nat.pow_le_pow_left hcurrent 12)
  have h23 : H^2 ≤ H^3 := pow_le_pow_right' hH (by decide : 2 ≤ 3)
  have ht3 := Nat.mul_le_mul_left 10 h23
  have hs3 := Nat.mul_le_mul_left (snapshotCoefficient a) h23
  have h1 : 1 ≤ H^3 := Nat.one_le_pow 3 H (by omega)
  dsimp only [WordPipeline.wordCost,nonnativeCoefficient]
  nlinarith only [hpack,htransfer,hsraw,hschrono,hparse,hn,ht3,hs3,h1]

/-- The actual original-input word-stage budget is uniformly H^12 for every
round in the sampled window. All smaller copies keep their cubic or quadratic
costs inside that sum; the numerical producer is never removed from it. -/
theorem original_word_cost_uniform (nativeC parserC : ℕ) :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (w r : ℕ),r<2^w →
    let H := maximalBudget A Ω T E Z n p q i₀ w
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
    let chronological := NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
    WordPipeline.wordCost nativeC parserC
      (WordPipeline.originalParameters A Ω T E Z n p q i₀ r)
      (NativeWord.budgetParameter A Ω T E Z n p q i₀ r) raw chronological ≤ C*H^12 := by
  obtain ⟨a,_,hIO⟩ := original_io_bound
  let C := nativeC+nonnativeCoefficient a parserC
  refine ⟨C,by dsimp [C,nonnativeCoefficient]; omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ w r hr
  dsimp only
  have hBounds := sampled_bounds A Ω T E Z n p q i₀ w r hr
  have hLength := hIO A Ω T E Z ha haw he he1 hz hz1 n p q i₀ w r hr
  let H := maximalBudget A Ω T E Z n p q i₀ w
  have hRaw : (NativeWord.expectedOutput A Ω T E Z n p q i₀ r).length ≤ a*H := by
    dsimp only [H]
    omega
  have hChrono : (NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ r)).length ≤ a*H := by
    rw [chronological_length]
    exact hRaw
  have hInput : (WordPipeline.sixFields
      (WordPipeline.originalParameters A Ω T E Z n p q i₀ r)).length ≤ H := by
    rw [WordPipeline.original_fields]
    exact hBounds.2.2.1
  have hCost := word_cost_le nativeC parserC a H
    (NativeWord.budgetParameter A Ω T E Z n p q i₀ r)
    (WordPipeline.originalParameters A Ω T E Z n p q i₀ r) _ _
    hBounds.1 hBounds.2.1 hInput hRaw hChrono
  have h312 : H^3 ≤ H^12 := pow_le_pow_right' hBounds.1 (by decide : 3 ≤ 12)
  have hm := Nat.mul_le_mul_left (nonnativeCoefficient a parserC) h312
  calc
    _ ≤ nativeC*H^12+nonnativeCoefficient a parserC*H^3 := hCost
    _ ≤ C*H^12 := by dsimp only [C]; nlinarith only [hm]

/-- Exact mask content, preserved by the sampler and word producer, makes
the dispatcher's old-port contribution linear. This is the actual returned
address, rather than a width certificate requested of an original-input caller. -/
theorem original_dispatch_width_uniform :
    ∃ a : ℕ,0<a ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (w r : ℕ),r<2^w →
    ∀ ports : Fin 5 → Bits,ports 0=(n+2).bits →
    (∀ i : Fin 5,i≠0 → ports i=[]) →
    let H := maximalBudget A Ω T E Z n p q i₀ w
    let bytes := NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
    1+bytes.length+NativeDispatch.portsTicks ports ≤ (a+21)*H := by
  obtain ⟨a,ha,hIO⟩ := original_io_bound
  refine ⟨a,ha,?_⟩
  intro A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w r hr ports h0 hRest
  dsimp only
  have hb := sampled_bounds A Ω T E Z n p q i₀ w r hr
  have hL := hIO A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ w r hr
  have hRaw : (NativeWord.expectedOutput A Ω T E Z n p q i₀ r).length ≤
      a*maximalBudget A Ω T E Z n p q i₀ w := by omega
  have hChrono : (NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ r)).length ≤
      a*maximalBudget A Ω T E Z n p q i₀ w := by
    rw [chronological_length]
    exact hRaw
  have hPorts := mask_ports_length n _ ports hb.1 hb.2.2.2 h0 hRest
  simpa only using dispatch_width_le _ ports _ a 3 hb.1 hChrono hPorts

theorem update_lengths_le (S : Store) (b : Bank) (bits : Bits) (bound : ℕ)
    (hS : ∀ k,(S k).length ≤ bound) (hbits : bits.length ≤ bound) :
    ∀ k,(Function.update S b bits k).length ≤ bound := by
  intro k
  by_cases hk : k=b
  · subst k
    simpa only [Function.update_self] using hbits
  · simpa only [Function.update_of_ne hk] using hS k

theorem frame_lengths_le {K : Type} [DecidableEq K]
    (ports : K → Bank) (hinj : Function.Injective ports)
    (S : Store) (data : K → Bits) (bound : ℕ)
    (hS : ∀ b,(S b).length ≤ bound) (hdata : ∀ k,(data k).length ≤ bound) :
    ∀ b,(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S data b).length ≤ bound := by
  intro b
  by_cases hb : ∃ k,ports k=b
  · obtain ⟨k,rfl⟩ := hb
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at ports S data hinj]
    exact hdata k
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside ports S data b (by intro k hk; exact hb ⟨k,hk⟩)]
    exact hS b

/-- The exact clean word-pipeline post, not an H^12 prefix-height estimate,
controls later copies and terminal drains. Saved entrance tapes remain paid. -/
theorem word_post_lengths (S : Store) (raw chronological : Bits) (H k a : ℕ)
    (hS : ∀ b,(S b).length ≤ k*H)
    (hraw : raw.length ≤ a*H) (hchrono : chronological.length ≤ a*H) :
    ∀ b,(WordPipeline.wordPost S raw chronological b).length ≤ (k+a)*H := by
  have hk : k*H ≤ (k+a)*H := Nat.mul_le_mul_right H (by omega)
  have ha : a*H ≤ (k+a)*H := Nat.mul_le_mul_right H (by omega)
  have hN : ∀ b,(WordPipeline.nativePost S raw b).length ≤ (k+a)*H := by
    intro b
    cases b <;> first
      | exact (hS _).trans hk
      | (simp only [WordPipeline.nativePost]; split
         · simpa only [List.length_reverse] using hraw.trans ha
         · exact Nat.zero_le _)
  have hR := update_lengths_le (WordPipeline.nativePost S raw) .rawSnapshot raw
    ((k+a)*H) hN (hraw.trans ha)
  have hQ := frame_lengths_le parserCode WordPipeline.parser_ports_injective
    (Function.update (WordPipeline.nativePost S raw) .rawSnapshot raw)
    (Function.update (fun _ : NativeChronology.Parser.Bank => []) .output chronological.reverse)
    ((k+a)*H) hR (by
      intro b
      by_cases hb : b=NativeChronology.Parser.Bank.output
      · subst b
        simpa only [Function.update_self,List.length_reverse] using hchrono.trans ha
      · simp only [Function.update_of_ne hb,List.length_nil]
        exact Nat.zero_le _)
  exact update_lengths_le _ .chronologicalSnapshot chronological ((k+a)*H) hQ
    (hchrono.trans ha)

/-- A true paid segment gives all-prefix storage with entrance storage kept
separate. A surrounding variable-time trial must instantiate this with its
real same-path receipts; this is not a stopping or retry theorem. -/
theorem prefix_space_of_paid_bound {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount) (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks bound : ℕ) (first : HybridController.Configuration pc bankCount n)
    (hpaid : ∀ e ∈ HybridController.run P B ticks first,e.charge.classical ≤ bound) :
    ∀ j ≤ ticks,∀ e ∈ HybridController.run P B j first,
      HybridController.storedBits e.last.classical ≤
        HybridController.storedBits first.classical+bound :=
  HybridController.Space.all_prefix_storage_le P B ticks bound first hpaid

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialResources
