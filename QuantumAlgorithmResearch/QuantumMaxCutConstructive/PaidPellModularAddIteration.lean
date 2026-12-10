import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Runtime counted modular addition, with the original mesh-address result.
The loop starts from a supplied count and framed q/c/zero triple. It does not
produce q, the coefficient, the literal seed or that framing from k/r. Its
allowance depends on the numerical count r, not merely its encoded bit length. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAddIteration

abbrev Domain := ℕ × ℕ × ℕ
def item (q c a : ℕ) : Domain := (q,c,a)
def encode (a : Domain) : Bits := natBits a.1++(natBits a.2.1++natBits a.2.2)
def step (a : Domain) : Domain :=
 (a.1,a.2.1,PellMeshAddressRecurrence.modularAdd a.1 a.2.1 a.2.2)
theorem iterate_item (q c a r : ℕ) :
 (step^[r]) (item q c a)=item q c (((PellMeshAddressRecurrence.modularAdd q c)^[r]) a) := by
 induction r generalizing a with
 | zero=>rfl
 | succ r ih=>
  simpa only [Function.iterate_succ_apply,step,item] using ih (PellMeshAddressRecurrence.modularAdd q c a)

def cap (n : ℕ) : ℕ := 3*n
def work (P : PellModularAddBounds.Constants) (C : ℕ) (a : Domain) : ℕ :=
 C*PellModularAddBounds.sizeBudget P (encode a).length
def budgetBase (P : PellModularAddBounds.Constants) (C n r : ℕ) : ℕ :=
 10*(1+n+r+cap n)+r*(C*PellModularAddBounds.sizeBudget P (cap n))+r*cap n
def sizeBudget (P : PellModularAddBounds.Constants) (C n r : ℕ) : ℕ := (budgetBase P C n r)^2

theorem residue_lt (q c r : ℕ) (hq : 0<q) (hc : c ≤ q) :
 ((PellMeshAddressRecurrence.modularAdd q c)^[r]) 0<q := by
 rw [PellMeshAddressRecurrence.iterate_modularAdd q c r hq hc]
 exact Nat.mod_lt _ hq

theorem width_bound (q c r : ℕ) (hq : 0<q) (hc : c ≤ q) :
 (encode ((step^[r]) (item q c 0))).length ≤ cap (encode (item q c 0)).length := by
 rw [iterate_item]
 let n:=(encode (item q c 0)).length
 have hr:=PellModularAddBounds.bits_length_mono (residue_lt q c r hq hc).le
 have hcodec : (natBits (((PellMeshAddressRecurrence.modularAdd q c)^[r]) 0)).length ≤(natBits q).length := by
  simp only [natBits_length]
  omega
 have hqLen : (natBits q).length ≤ n := by
  dsimp [n,encode,item]
  simp only [List.length_append]
  omega
 have hcLen : (natBits c).length ≤ n := by
  dsimp [n,encode,item]
  simp only [List.length_append]
  omega
 change (natBits q++(natBits c++natBits (((PellMeshAddressRecurrence.modularAdd q c)^[r]) 0))).length ≤cap n
 simp only [List.length_append]
 unfold cap
 omega

private theorem framed_length_bound (bits : Bits) : (framed bits).length ≤3*bits.length+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le bits.length
 simp only [framed,List.length_append,natBits_length]
 omega

theorem budgetBase_bound (P : PellModularAddBounds.Constants) (C q c r : ℕ)
 (hq : 0<q) (hc : c ≤ q) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P C) r (item q c 0) ≤
 budgetBase P C (encode (item q c 0)).length r := by
 let n:=(encode (item q c 0)).length
 have hlen (j : ℕ) : (encode ((step^[j]) (item q c 0))).length ≤cap n := width_bound q c j hq hc
 have hw (j : ℕ) : work P C ((step^[j]) (item q c 0)) ≤
  C*PellModularAddBounds.sizeBudget P (cap n) :=
  Nat.mul_le_mul_left C (PellModularAddBounds.sizeBudget_mono P (hlen j))
 have hs:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (work P C) r (item q c 0)
  (C*PellModularAddBounds.sizeBudget P (cap n)) (by intro j _;exact hw j)
 have hl:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (fun a=>(encode a).length) r (item q c 0)
  (cap n) (by intro j _;exact hlen j)
 have hf:=hlen r
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le r
 have hn : (natBits r).length ≤2*r+1 := by rw [natBits_length];omega
 have hframe:=framed_length_bound (encode (item q c 0))
 change (framed (encode (item q c 0))).length ≤3*n+1 at hframe
 have hi : (natBits r++framed (encode (item q c 0))).length ≤3*n+2*r+2 := by
  simp only [List.length_append]
  omega
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase
 change _ ≤10*(1+n+r+cap n)+r*(C*PellModularAddBounds.sizeBudget P (cap n))+r*cap n
 omega

/-- The same body and loop machines precede every q/c/a and runtime count.
This generic contract retains the exact trajectory cost for unrestricted inputs. -/
theorem raw_loop :
 ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (C coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q c a r : ℕ,
  Runs L (natBits r++framed (natBits q++(natBits c++natBits a)))
   (natBits q++(natBits c++natBits (((PellMeshAddressRecurrence.modularAdd q c)^[r]) a)))
   (coef*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P C) r (item q c a))^2)
   (coef*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P C) r (item q c a))^2) := by
 obtain ⟨qB,P,C,B,hC,hB⟩:=PellModularAddResources.raw_step
 have hbody : ∀ a : Domain, Runs B (encode a) (encode (step a)) (work P C a) (work P C a) := by
  intro a
  exact hB a.1 a.2.1 a.2.2
 obtain ⟨states,L,coef,hcoef,hL⟩:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates B encode step
  (work P C) (work P C) hbody
 refine ⟨states,P,C,coef,L,hC,hcoef,?_⟩
 intro q c a r
 have h:=hL r (item q c a)
 rw [iterate_item] at h
 exact h

/-- All original mesh parameters are still supplied as real input fields.
No modular-add subroutine run is a premise; the fixed body is obtained internally. -/
theorem raw_prepared_mesh :
 ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (C coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ k r : ℕ,
  Runs L (natBits r++framed (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)))
   (natBits (PellGateParameters.denominator k)++
    (natBits (PellMeshAddressRecurrence.coefficient k)++natBits (PellGateParameters.meshIndex k r)))
   (coef*sizeBudget P C
    (natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)).length r)
   (coef*sizeBudget P C
    (natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)).length r) := by
 obtain ⟨states,P,C,coef,L,hC,hcoef,hL⟩:=raw_loop
 refine ⟨states,P,C,coef,L,hC,hcoef,?_⟩
 intro k r
 let q:=PellGateParameters.denominator k
 let c:=PellMeshAddressRecurrence.coefficient k
 have h:=hL q c 0 r
 have hb:=budgetBase_bound P C q c r (PellGateParameters.positive_and_range k).1
  (PellMeshAddressRecurrence.coefficient_le_denominator k)
 have hf:=Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hb 2)
 have hr:=runs_mono h hf hf
 have he : ((PellMeshAddressRecurrence.modularAdd q c)^[r]) 0=PellGateParameters.meshIndex k r :=
  PellMeshAddressRecurrence.iterate_eq_meshIndex k r
 rw [he] at hr
 exact hr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAddIteration
