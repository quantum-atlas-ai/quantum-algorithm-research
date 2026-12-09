import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Same value as the original recursive bracket and original comparison count,
-- without restricting q merely to prove this exact recurrence identity.
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j=
 (DyadicSqrtData.lower (DyadicSqrtData.trajectory q j),
  DyadicSqrtData.upper (DyadicSqrtData.trajectory q j),j) := DyadicSqrtData.bracket_eq q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (DyadicSqrtData.trajectory q j).2=2^j := DyadicSqrtData.trajectory_denominator q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (DyadicSqrtData.trajectory q j).1<(DyadicSqrtData.trajectory q j).2 :=
 DyadicSqrtData.trajectory_numerator_lt q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (DyadicSqrtData.trajectory q j).1.bits.length≤j ∧
 (DyadicSqrtData.trajectory q j).2.bits.length=j+1 := DyadicSqrtData.bits_bounds q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j)).length≤
 (RedundantGridTable.encode q).length+4*j+4 := DyadicSqrtData.encode_length q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : DyadicSqrtData.State) (hb:0<s.2)
 (h:DyadicSqrtData.midpoint s*DyadicSqrtData.midpoint s=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) : DyadicSqrtData.guard q s=false :=
 DyadicSqrtData.guard_tie q s hb h
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : DyadicSqrtData.trajectory q 0=(0,1) := rfl

-- Boundary data: q=0, q=1, and an exact midpoint square. In the last case
-- strict reverse comparison is false and the lower endpoint moves to 1/2.
example : DyadicSqrtData.guard (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) DyadicSqrtData.seed=true := by decide
example : DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 3=(0,8) := by decide
example : DyadicSqrtData.guard (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) DyadicSqrtData.seed=false := by decide
example : DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) 3=(7,8) := by decide
example : DyadicSqrtData.guard (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4)) DyadicSqrtData.seed=false := by
 rw [DyadicSqrtData.guard_spec]
 norm_num [DyadicSqrtData.seed,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat]
example : DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4)) 1=(1,2) := by
 norm_num [DyadicSqrtData.trajectory,Function.iterate_succ_apply',DyadicSqrtData.step,DyadicSqrtData.guard_spec,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat,DyadicSqrtData.seed,DyadicSqrtData.lower,DyadicSqrtData.upper]
example : DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4)) 2=(2,4) := by
 norm_num [DyadicSqrtData.trajectory,Function.iterate_succ_apply',DyadicSqrtData.step,DyadicSqrtData.guard_spec,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat,DyadicSqrtData.seed,DyadicSqrtData.lower,DyadicSqrtData.upper]
example : DyadicSqrtData.lower (DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4)) 1)=(1/2:ℚ) := by
 norm_num [DyadicSqrtData.trajectory,Function.iterate_succ_apply',DyadicSqrtData.step,DyadicSqrtData.guard_spec,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat,DyadicSqrtData.seed,DyadicSqrtData.lower,DyadicSqrtData.upper]
example : DyadicSqrtData.upper (DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4)) 2)=(3/4:ℚ) := by
 norm_num [DyadicSqrtData.trajectory,Function.iterate_succ_apply',DyadicSqrtData.step,DyadicSqrtData.guard_spec,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat,DyadicSqrtData.seed,DyadicSqrtData.lower,DyadicSqrtData.upper]
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : DyadicSqrtData.encode q (0,1)=RedundantGridTable.encode q++(natBits 0++natBits 1) := rfl
