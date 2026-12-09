import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
example (n : ℕ) :
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.emit .count), default, state n.bits [] []⟩
    ⟨none, none, state [] [] (natBits n).reverse⟩
    (100 * (1+n.bits.length)^2 + n.bits.length^2 + 3*n.bits.length + 4) := source_exec n

example :
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some (.emit .count), default, state (0 : ℕ).bits [] []⟩).map
      (fun c => (c.stk .arg, c.stk .temp, c.stk .output)) =
    some ([], [], [false]) := by decide +kernel

example :
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 15
      ⟨some (.emit .count), default, state (3 : ℕ).bits [] []⟩).map
      (fun c => (c.stk .arg, c.stk .temp, c.stk .output)) =
    some ([], [], [true, true, false, true, true]) := by decide +kernel
