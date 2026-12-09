import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! A fixed actual dyadic body repeated a runtime number of times. The input
contains the count and the framed original q/zero/one seed. Seed production and
outer framing are separate paid producers. Costs are polynomial in the numerical
count and the original seed-codec length, rather than the count's bit length. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtIteration

abbrev Domain := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac × DyadicSqrtData.State
def item (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : DyadicSqrtData.State) : Domain := (q,s)
def encode (z : Domain) : Bits := DyadicSqrtData.encode z.1 z.2
def step (z : Domain) : Domain := (z.1,DyadicSqrtData.step z.1 z.2)

theorem iterate_item (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : DyadicSqrtData.State) (j : ℕ) :
 (step^[j]) (item q s)=item q ((DyadicSqrtData.step q)^[j] s) := by
 induction j generalizing s with
 | zero=>rfl
 | succ j ih=>
  simpa only [Function.iterate_succ_apply,step,item] using ih (DyadicSqrtData.step q s)

def cap (n j : ℕ) : ℕ := n+4*j+4
def work (P : DyadicSqrtStepResources.Constants) (C : ℕ) (z : Domain) : ℕ :=
 C*DyadicSqrtStepResources.sizeBudget P (encode z).length
def budgetBase (P : DyadicSqrtStepResources.Constants) (C n j : ℕ) : ℕ :=
 10*(1+n+j+cap n j)+j*(C*DyadicSqrtStepResources.sizeBudget P (cap n j))+j*cap n j
def sizeBudget (P : DyadicSqrtStepResources.Constants) (C n j : ℕ) : ℕ :=
 (budgetBase P C n j)^2

theorem cap_mono {n N j J : ℕ} (hn : n ≤ N) (hj : j ≤ J) : cap n j ≤ cap N J := by
 unfold cap
 omega

theorem width_bound (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j t : ℕ) (ht : t ≤ j) :
 (encode ((step^[t]) (item q DyadicSqrtData.seed))).length ≤
 cap (DyadicSqrtData.encode q DyadicSqrtData.seed).length j := by
 rw [iterate_item]
 have h:=DyadicSqrtData.encode_length q t
 have hq : (RedundantGridTable.encode q).length ≤
  (DyadicSqrtData.encode q DyadicSqrtData.seed).length := by
  simp only [DyadicSqrtData.encode,List.length_append]
  omega
 change (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q t)).length ≤ _
 unfold cap
 omega

private theorem framed_length_bound (bits : Bits) : (framed bits).length ≤3*bits.length+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le bits.length
 simp only [framed,List.length_append,natBits_length]
 omega

theorem budgetBase_bound (P : DyadicSqrtStepResources.Constants) (C : ℕ)
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P C) j (item q DyadicSqrtData.seed) ≤
 budgetBase P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length j := by
 let n:=(DyadicSqrtData.encode q DyadicSqrtData.seed).length
 have hlen (t : ℕ) (ht:t ≤ j) :
  (encode ((step^[t]) (item q DyadicSqrtData.seed))).length ≤cap n j := width_bound q j t ht
 have hw (t : ℕ) (ht:t ≤ j) : work P C ((step^[t]) (item q DyadicSqrtData.seed)) ≤
  C*DyadicSqrtStepResources.sizeBudget P (cap n j) :=
  Nat.mul_le_mul_left C (DyadicSqrtStepResources.sizeBudget_mono P (hlen t ht))
 have hs:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (work P C) j (item q DyadicSqrtData.seed)
  (C*DyadicSqrtStepResources.sizeBudget P (cap n j)) (by intro t ht;exact hw t ht.le)
 have hl:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (fun z=>(encode z).length) j (item q DyadicSqrtData.seed)
  (cap n j) (by intro t ht;exact hlen t ht.le)
 have hf:=hlen j le_rfl
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le j
 have hn : (natBits j).length ≤2*j+1 := by rw [natBits_length];omega
 have hframe:=framed_length_bound (encode (item q DyadicSqrtData.seed))
 change (framed (encode (item q DyadicSqrtData.seed))).length ≤3*n+1 at hframe
 have hi : (natBits j++framed (encode (item q DyadicSqrtData.seed))).length ≤3*n+2*j+2 := by
  simp only [List.length_append]
  omega
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase
 change _ ≤10*(1+n+j+cap n j)+j*(C*DyadicSqrtStepResources.sizeBudget P (cap n j))+j*cap n j
 omega

theorem budgetBase_mono (P : DyadicSqrtStepResources.Constants) (C : ℕ)
 {n N j J : ℕ} (hn:n ≤ N) (hj:j ≤ J) : budgetBase P C n j ≤ budgetBase P C N J := by
 have hc:=cap_mono hn hj
 have hb:=DyadicSqrtStepResources.sizeBudget_mono P hc
 unfold budgetBase
 gcongr

theorem sizeBudget_mono (P : DyadicSqrtStepResources.Constants) (C : ℕ)
 {n N j : ℕ} (hn:n ≤ N) : sizeBudget P C n j ≤ sizeBudget P C N j :=
 Nat.pow_le_pow_left (budgetBase_mono P C hn le_rfl) 2

theorem sizeBudget_mono_count (P : DyadicSqrtStepResources.Constants) (C : ℕ)
 {n N j J : ℕ} (hn:n ≤ N) (hj:j ≤ J) : sizeBudget P C n j ≤ sizeBudget P C N J :=
 Nat.pow_le_pow_left (budgetBase_mono P C hn hj) 2

/-- The body and the loop are fixed before every original fraction, state and
runtime count. The exact trajectory allowance also covers arbitrary states. -/
theorem raw_loop :
 ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : DyadicSqrtData.State) (j : ℕ),
  Runs M (natBits j++framed (DyadicSqrtData.encode q s))
   (DyadicSqrtData.encode q ((DyadicSqrtData.step q)^[j] s))
   (coef*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P C) j (item q s))^2)
   (coef*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P C) j (item q s))^2) := by
 obtain ⟨qB,P,C,B,hC,hB⟩:=DyadicSqrtStepResources.raw_step
 have hbody : ∀ z : Domain,Runs B (encode z) (encode (step z)) (work P C z) (work P C z) := by
  intro z
  exact hB z.1 z.2.1 z.2.2
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates B encode step (work P C) (work P C) hbody
 refine ⟨states,P,C,coef,M,hC,hcoef,?_⟩
 intro q s j
 have h:=hM j (item q s)
 rw [iterate_item] at h
 exact h

/-- The sole input is the runtime count and the framed original seed. There
are no external body runs, intermediate states or precomputed endpoint fields. -/
theorem raw_seed_loop :
 ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
  Runs M (natBits j++framed (DyadicSqrtData.encode q DyadicSqrtData.seed))
   (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j))
   (coef*sizeBudget P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length j)
   (coef*sizeBudget P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length j) := by
 obtain ⟨states,P,C,coef,M,hC,hcoef,hM⟩:=raw_loop
 refine ⟨states,P,C,coef,M,hC,hcoef,?_⟩
 intro q j
 have h:=hM q DyadicSqrtData.seed j
 have hb:=budgetBase_bound P C q j
 have hf:=Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hb 2)
 exact runs_mono h hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtIteration
