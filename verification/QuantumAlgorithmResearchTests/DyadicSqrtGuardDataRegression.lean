import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtGuardData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : DyadicSqrtGuardData.flag q (2*a+1) (2*b)=DyadicSqrtData.guard q (a,b) :=
 DyadicSqrtGuardData.flag_eq_guard q a b
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : DyadicSqrtGuardData.flag q c d=
 decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q*((d:ℚ)*(d:ℚ))<(c:ℚ)*(c:ℚ)) := DyadicSqrtGuardData.flag_spec q c d
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q*((d:ℚ)*(d:ℚ))=(c:ℚ)*(c:ℚ)) :
 DyadicSqrtGuardData.flag q c d=false := DyadicSqrtGuardData.flag_tie q c d h
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : DyadicSqrtGuardData.input q c d=
 RedundantGridTable.encode q++(natBits c++natBits d) := rfl
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : (DyadicSqrtGuardData.productInput q d).length≤
 1000*(1+(DyadicSqrtGuardData.input q c d).length) := DyadicSqrtGuardData.product_input_length q c d
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : (DyadicSqrtGuardData.compareInput q c d).length≤
 1000*(1+(DyadicSqrtGuardData.input q c d).length) := DyadicSqrtGuardData.compare_input_length q c d
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : (RedundantGridTable.encode (DyadicSqrtGuardData.square c)).length≤
 1000*(1+(DyadicSqrtGuardData.input q c d).length) := DyadicSqrtGuardData.square_c_length q c d
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : (RedundantGridTable.encode (DyadicSqrtGuardData.square d)).length≤
 1000*(1+(DyadicSqrtGuardData.input q c d).length) := DyadicSqrtGuardData.square_d_length q c d
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ) : (RedundantGridTable.encode (DyadicSqrtGuardData.product q d)).length≤
 1000*(1+(DyadicSqrtGuardData.input q c d).length) := DyadicSqrtGuardData.product_length q c d
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : (DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b))).length≤
 1000*(1+(DyadicSqrtData.encode q (a,b)).length) := DyadicSqrtGuardData.step_encode_length q a b

-- Four original fields with a negative denominator, including a cancellation
-- zero. There is no normalization or positive-denominator input restriction.
def positiveQuarterNegativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(0,1),(0,4),by decide⟩
def negativeQuarter : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(1,0),(0,4),by decide⟩
def cancelledNegativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(7,7),(2,5),by decide⟩
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value positiveQuarterNegativeDen=(1/4:ℚ) := by norm_num [positiveQuarterNegativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example : DyadicSqrtGuardData.flag positiveQuarterNegativeDen 1 2=false := by decide
example : DyadicSqrtGuardData.flag negativeQuarter 1 2=true := by decide
example : DyadicSqrtGuardData.flag cancelledNegativeDen 1 2=true := by decide
example : DyadicSqrtGuardData.flag cancelledNegativeDen 0 0=false := by decide
example : DyadicSqrtGuardData.flag (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 1 2=true := by decide
example : DyadicSqrtGuardData.flag (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) 1 2=false := by decide
