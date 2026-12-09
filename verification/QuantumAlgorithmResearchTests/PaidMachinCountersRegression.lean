import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCounters
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (base power odd : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidMachinCounters.program base)
      (TM2.init .raw (natBits power ++ natBits odd).reverse)
      ⟨none, default, Function.update (fun _ => []) .output
        (natBits (power * (base * base)) ++ natBits (odd + 2)).reverse⟩
      (PaidMachinCounters.budget base power odd) :=
  PaidMachinCounters.source_exec base power odd

example (base : ℕ) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (power odd : ℕ), Runs M (natBits power ++ natBits odd)
        (natBits (power * (base * base)) ++ natBits (odd + 2))
        (coef * (1 + (natBits power ++ natBits odd).length) ^ 3)
        (coef * (1 + (natBits power ++ natBits odd).length) ^ 3) :=
  PaidMachinCounters.raw_counters base

example : Fintype PaidMachinCounters.Slot := inferInstance
example : Fintype PaidMachinCounters.Label := inferInstance
example : Fintype PaidMachinCounters.Local := inferInstance

-- These are the actual fixed constants emitted by the two Machin branches.
example : PaidMachinCounters.output 5 5 1 = natBits 125 ++ natBits 3 := rfl
example : PaidMachinCounters.output 239 239 1 = natBits 13651919 ++ natBits 3 := rfl
example : PaidMachinCounters.output 0 7 0 = natBits 0 ++ natBits 2 := rfl

-- One real source transition writes the two constant codecs after the original
-- fields. The payloads are nonpalindromic; the reversal is not omitted.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidMachinCounters.program 5) 1
      ⟨some .constants, default,
        PaidMachinCounters.state [] [] PaidMachinCounters.emptyArgs
          (PaidMachinCounters.rawMul (natBits 5).reverse)
          (PaidMachinCounters.rawAdd (natBits 1).reverse) [] []⟩).map
      (fun c => (c.l, c.stk (.mul .raw), c.stk (.add .raw), c.stk .output)) =
      some (some (.drain false 0), (natBits 5 ++ natBits 25).reverse,
        (natBits 1 ++ natBits 2).reverse, []) := rfl

example (base power odd : ℕ) : PaidMachinCounters.budget base power odd ≤
    100000 * (9 + (natBits power ++ natBits odd).length + (natBits (base * base)).length) ^ 3 :=
  PaidMachinCounters.budget_bound base power odd
