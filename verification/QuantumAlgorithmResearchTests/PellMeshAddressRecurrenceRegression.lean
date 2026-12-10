import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PellGateParameters PellMeshAddressRecurrence

-- The existing extended-Euclid address, for every original Nat coordinate.
example (k r : ℕ) :
 PellGateParameters.address (numerator k) (denominator k) r=
  ((if Even k then 2*denominator k-numerator k else numerator k-denominator k)*r)%denominator k :=
 meshIndex_eq_mod k r

example (k : ℕ) : coefficient k ≤ denominator k := coefficient_le_denominator k

-- This is an exact r-step mathematical recurrence, not a machine execution.
example (k r : ℕ) :
 ((fun a=>if denominator k ≤ a+coefficient k then a+coefficient k-denominator k else a+coefficient k)^[r]) 0=
 PellGateParameters.meshIndex k r := iterate_eq_meshIndex k r

example (q c a : ℕ) (hq:0<q) (hc:c ≤ q) (ha:a<q) :
 (if q ≤ a+c then a+c-q else a+c)=(a+c)%q ∧ modularAdd q c a<q :=
 ⟨modularAdd_eq_mod q c a hq hc ha,modularAdd_lt q c a hq hc ha⟩

-- q=1 has coefficient=q, so a strict coefficient bound would be false.
example : denominator 0=1 ∧ numerator 0=1 ∧ coefficient 0=1 := by
 norm_num [coefficient,denominator,numerator,pair]
example : ¬coefficient 0<denominator 0 := by
 norm_num [coefficient,denominator,numerator,pair]
example (r : ℕ) : PellGateParameters.meshIndex 0 r=0 := by
 rw [meshIndex_eq_mod]
 simp [denominator,pair]
 omega
example (r : ℕ) : ((modularAdd 1 1)^[r]) 0=0 := by
 rw [iterate_modularAdd 1 1 r (by decide) (by decide)]
 omega
example (q a : ℕ) (hq:0<q) (ha:a<q) : modularAdd q q a=a := by
 rw [modularAdd_eq_mod q q a hq (by omega) ha]
 simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt ha]

-- Both parity branches retain the original literal address values.
example : coefficient 1=1 ∧ coefficient 2=3 ∧ coefficient 3=5 := by
 norm_num [coefficient,denominator,numerator,pair]
example : PellGateParameters.meshIndex 1 1=1 := by
 rw [meshIndex_eq_mod]
 norm_num [coefficient,denominator,numerator,pair]
example : PellGateParameters.meshIndex 2 1=3 := by
 rw [meshIndex_eq_mod]
 norm_num [coefficient,denominator,numerator,pair]
example : PellGateParameters.meshIndex 3 5=1 := by
 rw [meshIndex_eq_mod]
 norm_num [coefficient,denominator,numerator,pair]
example : modularAdd 5 3 4=2 := rfl
example : modularAdd 5 5 0=0 := rfl
example : ((modularAdd (denominator 2) (coefficient 2))^[1]) 0=3 := by
 rw [iterate_eq_meshIndex,meshIndex_eq_mod]
 norm_num [coefficient,denominator,numerator,pair]
