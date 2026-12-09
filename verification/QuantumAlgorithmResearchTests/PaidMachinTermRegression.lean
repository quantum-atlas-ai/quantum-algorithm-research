import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinTerm
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Both signs are actual tape data for one finite source, with only output left.
example (power odd : ℕ) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMachinTerm.program
      (TM2.init (.work .raw) ((natBits power ++ natBits odd) ++ [negative]).reverse)
      ⟨none, default, Function.update (fun _ => []) .output
        ((natBits (if negative then 0 else 1) ++ natBits (if negative then 1 else 0)) ++
          natBits (power * odd) ++ natBits 0).reverse⟩
      (PaidMachinTerm.budget power odd) := PaidMachinTerm.source_exec power odd negative

example :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (power odd : ℕ) (negative : Bool),
        Runs M ((natBits power ++ natBits odd) ++ [negative])
          ((natBits (if negative then 0 else 1) ++ natBits (if negative then 1 else 0)) ++
            natBits (power * odd) ++ natBits 0)
          (coef * (1 + ((natBits power ++ natBits odd) ++ [negative]).length) ^ 3)
          (coef * (1 + ((natBits power ++ natBits odd) ++ [negative]).length) ^ 3) :=
  PaidMachinTerm.raw_term

example : Fintype PaidMachinTerm.Slot := inferInstance
example : Fintype PaidMachinTerm.Label := inferInstance
example : Fintype PaidMachinTerm.Local := inferInstance

-- Removing the actual trailing sign leaves the original nonpalindromic payload.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidMachinTerm.program 1
      (TM2.init (.work .raw) [true, false, true, true, false])).map
      (fun c => (c.var.2, c.stk (.work .raw), c.stk .output)) =
      some (true, [false, true, true, false], []) := rfl

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidMachinTerm.program 1
      ⟨some .suffix, (default, true), PaidMachinTerm.store [] [] [] [true, false]⟩).map
      (fun c => (c.l, c.stk .output)) = some (some .done, [false, true, false]) := rfl

example : PaidMachinTerm.output 125 3 true =
    natBits 0 ++ natBits 1 ++ natBits 375 ++ natBits 0 := rfl

-- Zero arguments have a byte-level execution, without pretending a legal Frac.
example : PaidMachinTerm.output 0 3 false =
    natBits 1 ++ natBits 0 ++ natBits 0 ++ natBits 0 := rfl

-- The same raw machine returns the original term's unreduced codec, rather
-- than a rationally equivalent normalized representation.
example :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (v L : ℕ) (_hv : 0 < v),
        Runs M
          ((natBits (v ^ (2 * L + 1)) ++ natBits (2 * L + 1)) ++
            [RedundantMachinRecurrence.parity L])
          (RedundantGridTable.encode
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.pow
                (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)) L)
                (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.pow (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div
                  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) (2 * L + 1)))
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * L + 1))))
          (coef * (1 + ((natBits (v ^ (2 * L + 1)) ++ natBits (2 * L + 1)) ++
            [RedundantMachinRecurrence.parity L]).length) ^ 3)
          (coef * (1 + ((natBits (v ^ (2 * L + 1)) ++ natBits (2 * L + 1)) ++
            [RedundantMachinRecurrence.parity L]).length) ^ 3) :=
  PaidMachinTerm.raw_originalTerm
