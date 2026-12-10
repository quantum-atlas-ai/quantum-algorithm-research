import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonFrameInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonSignedVector
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSingletonFrameInputRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonFrameData PaidSingletonFrameInput

-- Both actual child bounds and the original b/vector field enter the source.
example {q : ℕ} (D : TM0.Machine Symbol (Fin (q+1))) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec)
 (time space : ℕ) (hD:Runs D (SingletonSignedVectorData.input b x)
  (SingletonSignedVectorData.output b x) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho b x)
  ⟨none,default,finalState z rho b x⟩ (budget z rho b x time) :=
 source_exec D z rho b x time space hD

-- One fixed actual signed-vector child implements the two branches; it is not
-- supplied separately for each original bit or vector.
example : ∃ (q c : ℕ) (D : TM0.Machine Symbol (Fin (q+1))), 0<c ∧
 ∀ (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec),
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho b x) ⟨none,default,finalState z rho b x⟩
  (budget z rho b x (c*(1+(signInput b x).length)^2)) := by
 obtain ⟨q,c,D,hc,hD⟩:=PaidSingletonSignedVector.raw_signed
 exact ⟨q,c,D,hc,fun z rho b x=>source_exec D z rho b x _ _ (hD b x)⟩

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) : PaidSingletonFrameInput.input z rho b x =
 RedundantGridTable.encode z++(RedundantGridTable.encode rho++([b]++VectorNormRadiusData.encode x)) := by
 simp only [PaidSingletonFrameInput.input,SingletonFrameData.input,SingletonSignedVectorData.input,
  GaussianCodec.encode,List.append_assoc]

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) : output z rho b x =
 DyadicFrameData.input z rho (SingletonSignedVectorData.signed b x) := rfl
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) :
 finalState z rho b x outputSlot=(output z rho b x).reverse := output_only z rho b x
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) (k : Slot) (h:k≠outputSlot) :
 finalState z rho b x k=[] := outside z rho b x k h

-- Include signed/cancelled stored fields; the bit selects unchanged vs actual
-- fieldwise negation, not a precomputed semantic sign.
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def signed : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,1),(0,2),by decide⟩
def vector : Vec | 0=>cancelled | 1=>signed | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1
example : signInput true vector=[true]++VectorNormRadiusData.encode vector := rfl
example : signInput false vector=[false]++VectorNormRadiusData.encode vector := rfl
example : signOutput true vector=VectorNormRadiusData.encode vector := rfl
example (i : Fin 3) : SingletonSignedVectorData.signed false vector i=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (vector i) := rfl
example : output cancelled signed false vector=
 GaussianCodec.encode (cancelled,signed)++VectorNormRadiusData.encode (SingletonSignedVectorData.signed false vector) := rfl

end QuantumAlgorithmResearchTests.PaidSingletonFrameInputRegression
