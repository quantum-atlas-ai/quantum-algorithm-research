import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPowerOfTwo
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The actual inverse, ceiling-log and power-of-two machines are composed on
their actual output tapes. No exponent or denominator is supplied by the caller. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicAccuracyData

def sizeBudget (P : ClogCeilResources.Constants) (n : ℕ) :=
 (1+n)^2+ClogCeilResources.sizeBudget P (n+2)+(n+6)^3+2

private theorem inverse_input (z : Frac) : RedundantGridTable.encode z =
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input z.num.1 z.num.2 z.den.1 z.den.2 := by
 simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input,List.append_assoc]

private theorem inverse_output (z : Frac) : RedundantGridTable.encode (inverse z) =
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output z.num.1 z.num.2 z.den.1 z.den.2 := by
 by_cases hz : z.num.1=z.num.2
 · simp only [inverse,RedundantGridTable.encode,inv,dif_pos hz,ofNat,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,if_pos hz,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.zeroCodec,List.append_assoc]
 · simp only [inverse,RedundantGridTable.encode,inv,dif_neg hz,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,if_neg hz,List.append_assoc]

theorem inverse_length (z : Frac) :
 (RedundantGridTable.encode (inverse z)).length ≤ (RedundantGridTable.encode z).length+2 := by
 rw [inverse_output,inverse_input]
 exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output_length _ _ _ _

theorem output_length (z : Frac) :
 (natBits (denominator z)).length ≤ 2*(RedundantGridTable.encode z).length+9 := by
 have h:=exponent_le_length z
 have hi:=inverse_length z
 change (natBits (PaidCayleyPowerOfTwo.denominator (exponent z))).length ≤ _
 rw [PaidCayleyPowerOfTwo.natBits_denominator_length]
 omega

theorem sizeBudget_mono (P : ClogCeilResources.Constants) {m n : ℕ} (h:m≤n) :
 sizeBudget P m ≤ sizeBudget P n := by
 have hc:=ClogCeilResources.sizeBudget_mono P (show m+2≤n+2 by omega)
 unfold sizeBudget
 gcongr

/-- The three machines are selected before the fraction, including zero and
negative values. The positive-accuracy guarantees are separate data lemmas. -/
theorem raw_denominator :
 ∃ (states : ℕ) (P : ClogCeilResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z : Frac, Runs M (RedundantGridTable.encode z) (natBits (denominator z))
  (coef*sizeBudget P (RedundantGridTable.encode z).length)
  (coef*sizeBudget P (RedundantGridTable.encode z).length) := by
 obtain ⟨qI,CI,I,hCI,hI⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.raw_inverse
 obtain ⟨qC,P,CC,C,hCC,hC⟩:=ClogCeilResources.raw_clog_ceil
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidCayleyPowerOfTwo.raw_denominator
 let coef:=CI+CC+CD+2
 let IC:=@composeMachine qI qC I C
 refine ⟨(((qI+1)+qC)+1)+qD,P,coef,@composeMachine ((qI+1)+qC) qD IC D,by dsimp [coef];omega,?_⟩
 intro z
 let n:=(RedundantGridTable.encode z).length
 let U:=(1+n)^2
 let V:=ClogCeilResources.sizeBudget P (n+2)
 let W:=(n+6)^3
 let B:=sizeBudget P n
 have hi:Runs I (RedundantGridTable.encode z) (RedundantGridTable.encode (inverse z)) (CI*U) (CI*U):=by
  have h:=hI z.num.1 z.num.2 z.den.1 z.den.2
  rw [←inverse_input z,←inverse_output z] at h
  exact h
 have hcf:=Nat.mul_le_mul_left CC (ClogCeilResources.sizeBudget_mono P (inverse_length z))
 have hc:Runs C (RedundantGridTable.encode (inverse z)) (natBits (exponent z)) (CC*V) (CC*V):=
  runs_mono (hC (inverse z)) hcf hcf
 have hdlen:exponent z+4 ≤ n+6:=by
  have h:=exponent_le_length z
  have hiLen:=inverse_length z
  omega
 have hdf:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left hdlen 3)
 have hd:Runs D (natBits (exponent z)) (natBits (denominator z)) (CD*W) (CD*W):=by
  exact runs_mono (hD (exponent z)) hdf hdf
 let tic:=CI*U+CC*V+1
 have hic:Runs IC (RedundantGridTable.encode z) (natBits (exponent z)) tic tic:=by
  exact compose_runs I C _ _ _ _ _ _ _ _ _ hi hc le_rfl (by dsimp [tic];omega) (by dsimp [tic];omega)
 have hb:B=U+V+W+2:=rfl
 have hu:U≤B:=by omega
 have hv:V≤B:=by omega
 have hw:W≤B:=by omega
 have h2:2≤2*B:=by omega
 have ht:tic+CD*W+1≤coef*B:=by
  calc
   _=CI*U+CC*V+CD*W+2:=by dsimp [tic];omega
   _≤CI*B+CC*B+CD*B+2*B:=by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu)
     (Nat.mul_le_mul_left CC hv)) (Nat.mul_le_mul_left CD hw)) h2
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine ((qI+1)+qC) qD IC D) (RedundantGridTable.encode z)
  (natBits (denominator z)) (coef*B) (coef*B)
 exact compose_runs IC D _ _ _ _ _ _ _ _ _ hic hd ht (by omega) (by omega)

theorem raw_certified :
 ∃ (states : ℕ) (P : ClogCeilResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z : Frac, Runs M (RedundantGridTable.encode z) (natBits (denominator z))
  (coef*sizeBudget P (RedundantGridTable.encode z).length)
  (coef*sizeBudget P (RedundantGridTable.encode z).length) ∧
  0<denominator z ∧
  (0<value z → (0:ℚ)<1/(denominator z:ℚ) ∧ 1/(denominator z:ℚ) ≤ value z) ∧
  (0<value z → value z≤1 → (denominator z:ℚ) ≤ 4/value z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_denominator
 exact ⟨states,P,coef,M,hcoef,fun z=>⟨hM z,denominator_pos z,finer z,denominator_le z⟩⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyResources
