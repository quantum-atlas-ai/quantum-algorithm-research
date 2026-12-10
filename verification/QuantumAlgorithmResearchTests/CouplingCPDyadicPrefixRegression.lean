import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPrefixSchedule
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict actual rational-source/prefix consumers. The whole outer-pattern
word and row-schedule hybrid are deliberately not claimed by these types. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicPrefix
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

example (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x) (bit pref : ℕ) :
    prefixMass row (bit+1) pref = prefixMass row bit (2*pref) + prefixMass row bit (2*pref+1) ∧
    Real.sqrt (prefixMass row (bit+1) pref : ℝ) *
      Real.sqrt (1-(prefixProbability row bit pref : ℝ)) = Real.sqrt (prefixMass row bit (2*pref) : ℝ) ∧
    Real.sqrt (prefixMass row (bit+1) pref : ℝ) *
      Real.sqrt (prefixProbability row bit pref : ℝ) = Real.sqrt (prefixMass row bit (2*pref+1) : ℝ) :=
  ⟨prefixMass_split row bit pref, prefix_branch_amplitudes row hn bit pref⟩

example {R : Type*} [Fintype R] [DecidableEq R] {n q N : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hs : ∀ a, ∑ x, P a x * π x = π a) (a : Fin n) (bit pref : ℕ) (hq : 2 ≤ q)
    (label : Fin q → Fin N) (hinj : Function.Injective label) (c extra flag target : Fin N)
    (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q-1 ≤ ws.length) :
    (rationalReverseRow P π a).sum = 1 ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (prefixControlledRotationCode (rationalReverseRow P π a) bit pref label c extra flag target ws) -
      coherentMatrix c (wireGate N target
        (realRotation (signedRoot false (1-prefixProbability (rationalReverseRow P π a) bit pref))
          (signedRoot false (prefixProbability (rationalReverseRow P π a) bit pref))))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) :=
  rationalReversePrefix_physical_reference_error P π hP hπ hs a bit pref hq label hinj c extra flag target ws hd hw

example (n precision : ℕ) :
    n ≤ 2^rowAddressBits n ∧
    12*(rowRotationSlots n : ℝ)/((2^rowSelectorBits n precision : ℕ) : ℝ) ≤
      1/((2^precision : ℕ) : ℝ) :=
  ⟨rowAddressBits_capacity n, row_slot_error_budget n precision⟩

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) :
    (reversePrefixSchedule P π).length ≤ rowRotationSlots n := reversePrefixSchedule_length_le P π

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (a : Fin n) (bit pref : ℕ) (p : ℚ) (h : (a,bit,pref,p) ∈ reversePrefixSchedule P π) :
    prefixRequest (rationalReverseRow P π a) bit pref = some p ∧
      p = prefixProbability (rationalReverseRow P π a) bit pref ∧ 0 ≤ p ∧ p ≤ 1 :=
  reversePrefixSchedule_request P π hP hπ a bit pref p h

private def P : Fin 3 → Fin 3 → ℚ := !![5/6, 0, 1/2; 1/6, 3/4, 0; 0, 1/4, 1/2]
private def π : Fin 3 → ℚ := ![1/2, 1/3, 1/6]
private theorem stationary : ∀ a, ∑ x, P a x * π x = π a := by
  intro a
  fin_cases a <;> norm_num [Fin.sum_univ_succ, P, π]

-- Literal nonreversible reverse rows, independent of the Python helper.
example : rationalReverseRow P π 0 = [5/6,0,1/6] := by decide +kernel
example : rationalReverseRow P π 1 = [1/4,3/4,0] := by decide +kernel
example : rationalReverseRow P π 2 = [0,1/2,1/2] := by decide +kernel
example (a : Fin 3) : prefixMass (rationalReverseRow P π a) (rowAddressBits 3) 0 = 1 :=
  rationalReverseRow_root P π (by intro x; fin_cases x <;> norm_num [π]) stationary a

example : prefixRequest [1,0] 0 0 = some 0 := by decide +kernel
example : prefixRequest [0,0] 0 0 = none := by decide +kernel
example : prefixRequest [0,1] 0 0 = some 1 := by decide +kernel
example : prefixMass [1/4,1/4,1/2] 2 0 = 1 := by decide +kernel
example : prefixMass [1/4,1/4,1/2] 0 3 = 0 := by decide +kernel
example : rowAddressBits 1 = 0 ∧ rowRotationSlots 1 = 0 ∧ rowSelectorBits 1 1 = 6 := by decide +kernel
example : rowPrefixSchedule [1] 0 = [] := by decide +kernel
example : rowPrefixSchedule [1,0] 1 = [(0,0,0)] := by decide +kernel
example : rowPrefixSchedule [0,1] 1 = [(0,0,1)] := by decide +kernel
example : rowPrefixSchedule [0,0] 1 = [] := by decide +kernel

example (a pref s bit : ℕ) (ha : a < 2^s) :
    (prefixRegister a pref s bit).testBit (s+bit) = false := prefixRegister_target_zero a pref s bit ha
example (a pref s bit j : ℕ) (ha : a < 2^s) :
    (prefixRegister a pref s bit).testBit (s+bit+1+j) =
      (rowPrefixPattern a pref s).testBit (s+j) := prefixRegister_high_bits a pref s bit j ha

-- Reversing the two higher control wires changes the tested bit.
example : (prefixRegister 0 1 3 0).testBit 4 = true ∧
    (prefixRegister 0 1 3 0).testBit 5 = false ∧
    (rowPrefixPattern 0 1 3).testBit 3 = true := by decide +kernel

end Tests.CouplingCPDyadicPrefix
