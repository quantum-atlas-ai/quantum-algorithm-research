import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecision
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example {r : ℕ} (M : TM0.Machine Symbol (Fin (r+1))) (c : ℕ)
 (h : ∀ N : ℕ,0<N → Runs M (natBits N) (natBits (Nat.clog 2 N))
  (c*(1+(natBits N).length)^6) (c*(1+(natBits N).length)^6))
 (q : ℕ) (hq : 0<q) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellPrecision.program M)
  (TM2.init PaidPellPrecision.rawSlot (natBits q).reverse)
  ⟨none,default,Function.update (fun _ => []) PaidPellPrecision.outputSlot
   (natBits q++natBits (Nat.clog 2 (18000*q^2))).reverse⟩
  (PaidPellPrecision.budget c q) :=
 PaidPellPrecision.source_exec M c h q hq

-- The final fixed machine internally selects the actual proved clog machine.
-- No supplied N, updated q, precision, duplication, header or Runs remains.
example :
 ∃ (states c coefficient : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<c ∧ 0<coefficient ∧ ∀ q : ℕ,0<q →
 Runs M (natBits q) (natBits q++natBits (Nat.clog 2 (18000*q^2)))
 (coefficient*PaidPellPrecision.sizeBudget c (natBits q).length)
 (coefficient*PaidPellPrecision.sizeBudget c (natBits q).length) :=
 PaidPellPrecision.raw_parameters

example {r : ℕ} (q : ℕ) :
 (PaidPellPrecision.initial (qM:=r) q).stk =
  Function.update (fun _ => []) PaidPellPrecision.rawSlot (natBits q).reverse :=
 PaidPellPrecision.initial_state q
example (c q : ℕ) (hq : 0<q) :
 PaidPellPrecision.budget c q ≤ PaidPellPrecision.sourceSize c (natBits q).length :=
 PaidPellPrecision.budget_bound c q hq
example (c : ℕ) {m n : ℕ} (h : m≤n) :
 PaidPellPrecision.sizeBudget c m ≤ PaidPellPrecision.sizeBudget c n :=
 PaidPellPrecision.sizeBudget_mono c h
example (q : ℕ) (hq : 0<q) :
 (PaidPellPrecision.outputWord q).length ≤ 2*PaidPellPrecision.width (natBits q).length :=
 PaidPellPrecision.output_length q hq
example (q : ℕ) : PaidPellPrecision.number q=18000*q^2 := PaidPellPrecision.number_eq q
example : (natBits 18000).length=31 := rfl
example : PaidPellPrecision.precision 1=15 := rfl
example : PaidPellPrecision.precision 2=17 := rfl
example : PaidPellPrecision.precision 3=18 := rfl
example : PaidPellPrecision.rawSlot ≠ PaidPellPrecision.outputSlot := by decide
