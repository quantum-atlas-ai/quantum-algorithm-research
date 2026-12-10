import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtGuardData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtCandidates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original-input width and fee envelopes for the actual dyadic step.
Numerical numerator and denominator values are never used as length bounds.
The guard allowance is a natural parameter, retaining its raw-call simulation square. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepBounds
abbrev input (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) := DyadicSqrtData.encode q (a,b)
abbrev width := DyadicSqrtGuardData.width

theorem candidate_lengths (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (RedundantGridTable.encode q).length ≤ width (input q a b).length ∧
 (natBits a).length ≤ width (input q a b).length ∧
 (natBits b).length ≤ width (input q a b).length ∧
 (natBits (2*a)).length ≤ width (input q a b).length ∧
 (natBits (2*a+1)).length ≤ width (input q a b).length ∧
 (natBits (2*b)).length ≤ width (input q a b).length := by
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 have h2:(natBits 2).length=5:=by decide
 have ha:=PaidNaturalAffine.output_length 2 0 a
 have hc:=PaidNaturalAffine.output_length 2 1 a
 have hb:=PaidNaturalAffine.output_length 2 0 b
 simp only [Nat.add_zero,h0,h1,h2] at ha hc hb
 simp only [input,DyadicSqrtData.encode,List.length_append,width,DyadicSqrtGuardData.width]
 omega

theorem guard_input_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (DyadicSqrtGuardData.input q (2*a+1) (2*b)).length ≤ 3*width (input q a b).length := by
 obtain ⟨hq,_,_,_,hc,hd⟩:=candidate_lengths q a b
 simp only [DyadicSqrtGuardData.input,List.length_append]
 omega

theorem output_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b))).length ≤ width (input q a b).length :=
 DyadicSqrtGuardData.step_encode_length q a b

def sourceSize (c20 c21 n guardTime : ℕ) :=
 10000*(1+n)^2+PaidDyadicSqrtCandidates.sizeBudget c20 c21 n+
 300*(1+width n)^2+600*(1+3*width n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (3*width n) guardTime+20+
 2*((width n)^2+3*width n+3)+1

def sizeBudget (c20 c21 n guardTime : ℕ) :=
 (1+n)^2+sourceSize c20 c21 n guardTime+(1+width n)^2

theorem sourceSize_mono (c20 c21 : ℕ) {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 sourceSize c20 c21 m t ≤ sourceSize c20 c21 n u := by
 unfold sourceSize PaidDyadicSqrtCandidates.sizeBudget Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget width DyadicSqrtGuardData.width
 gcongr

theorem sizeBudget_mono (c20 c21 : ℕ) {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 sizeBudget c20 c21 m t ≤ sizeBudget c20 c21 n u := by
 unfold sizeBudget
 exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2)
  (sourceSize_mono c20 c21 hm ht)) (Nat.pow_le_pow_left (by unfold width DyadicSqrtGuardData.width;omega) 2)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepBounds
