import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
set_option backward.isDefEq.respectTransparency false
/-! A natural modular-add recurrence for the original Pell mesh address.
The coefficient follows from the same Pell identity and the original extended
Euclid address identity. These are mathematical identities, not raw-machine
implementations or runtime cost claims. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
open PellGateParameters

def coefficient (k : ℕ) : ℕ :=
 if Even k then 2*denominator k-numerator k else numerator k-denominator k

theorem coefficient_le_denominator (k : ℕ) : coefficient k ≤ denominator k := by
 have hp:=positive_and_range k
 unfold coefficient
 split_ifs <;> omega

private theorem coefficient_modEq (k r : ℕ) :
 (meshIndex k r : ℤ) ≡ (coefficient k*r : ℕ) [ZMOD (denominator k : ℤ)] := by
 let p:=numerator k
 let q:=denominator k
 let m:=meshIndex k r
 let w:=meshWinding k r
 have hm:(m : ℤ)*p=w*q+r:=mesh_identity k r
 have hp:=positive_and_range k
 have he:(p : ℤ)^2+(-1 : ℤ)^k=2*(q : ℤ)^2:=pell_identity k
 by_cases hk:Even k
 · have hsign:(-1 : ℤ)^k=1:=hk.neg_one_pow
   rw [hsign] at he
   have hc:(coefficient k : ℤ)=2*(q : ℤ)-p:=by
    rw [coefficient,if_pos hk,Int.ofNat_sub hp.2.2.le]
    push_cast
    rfl
   apply Int.modEq_iff_dvd.mpr
   refine ⟨(p : ℤ)*w-2*(q : ℤ)*m+2*r,?_⟩
   push_cast
   rw [hc]
   linear_combination (p : ℤ)*hm-(m : ℤ)*he
 · have hsign:(-1 : ℤ)^k = -1:=(Nat.not_even_iff_odd.mp hk).neg_one_pow
   rw [hsign] at he
   have hc:(coefficient k : ℤ)=(p : ℤ)-q:=by
    rw [coefficient,if_neg hk,Int.ofNat_sub hp.2.1]
   apply Int.modEq_iff_dvd.mpr
   refine ⟨-(p : ℤ)*w+2*(q : ℤ)*m-r,?_⟩
   push_cast
   rw [hc]
   linear_combination -(p : ℤ)*hm+(m : ℤ)*he

/-- This is the exact original `address` selected through extended Euclid;
no modular inverse is supplied and the address definition is unchanged. -/
theorem meshIndex_eq_mod (k r : ℕ) :
 meshIndex k r=(coefficient k*r)%denominator k := by
 have h:=Int.natCast_modEq_iff.mp (coefficient_modEq k r)
 have hn:(coefficient k*r)%denominator k ≡ coefficient k*r [MOD denominator k]:=by
  simp only [Nat.ModEq,Nat.mod_mod]
 have hm:=h.trans hn.symm
 exact hm.eq_of_lt_of_lt (meshIndex_lt k r)
  (Nat.mod_lt _ (positive_and_range k).1)

def modularAdd (q c a : ℕ) : ℕ := if q ≤ a+c then a+c-q else a+c

theorem modularAdd_eq_mod (q c a : ℕ) (_hq:0<q) (hc:c ≤ q) (ha:a<q) :
 modularAdd q c a=(a+c)%q := by
 by_cases hs:q ≤ a+c
 · rw [modularAdd,if_pos hs,Nat.mod_eq_sub_mod hs,Nat.mod_eq_of_lt (by omega)]
 · rw [modularAdd,if_neg hs,Nat.mod_eq_of_lt (by omega)]

theorem modularAdd_lt (q c a : ℕ) (hq:0<q) (hc:c ≤ q) (ha:a<q) :
 modularAdd q c a<q := by
 rw [modularAdd_eq_mod q c a hq hc ha]
 exact Nat.mod_lt _ hq

/-- Exactly r mathematical steps, starting from the literal residue zero.
The inclusive coefficient bound intentionally includes q=1 and c=q. -/
theorem iterate_modularAdd (q c r : ℕ) (hq:0<q) (hc:c ≤ q) :
 ((modularAdd q c)^[r]) 0=(c*r)%q := by
 induction r with
 | zero=>simp
 | succ r ih=>
   rw [Function.iterate_succ_apply',ih]
   rw [modularAdd_eq_mod q c ((c*r)%q) hq hc (Nat.mod_lt _ hq)]
   simp only [Nat.mul_succ,Nat.add_mod,Nat.mod_mod]

/-- The same original meshIndex is the result of the r-step natural
recurrence. This theorem does not supply a machine run or initialized tape. -/
theorem iterate_eq_meshIndex (k r : ℕ) :
 ((modularAdd (denominator k) (coefficient k))^[r]) 0=meshIndex k r := by
 rw [iterate_modularAdd _ _ _ (positive_and_range k).1 (coefficient_le_denominator k)]
 exact (meshIndex_eq_mod k r).symm

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
