import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.DyadicAccuracyRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicAccuracyData

def half : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(1,0),(2,0),by decide⟩
def minusHalf : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,1),(2,0),by decide⟩
def negativeFieldsHalf : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,1),(0,2),by decide⟩
def cancelledZero : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩

private theorem exponent_zero (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse z) ≤ 1) : exponent z=0 := by
 apply Nat.eq_zero_of_le_zero
 exact (ClogCeilData.target_le_iff (inverse z) 0).2 (by simpa using h)

private theorem exponent_one (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse z)=2) : exponent z=1 := by
 apply Nat.le_antisymm
 · exact (ClogCeilData.target_le_iff (inverse z) 1).2 (by rw [h];norm_num)
 · have hn : ¬exponent z ≤ 0 := by
    intro he
    have hh: Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse z) ≤ (2:ℚ)^0 := (ClogCeilData.target_le_iff (inverse z) 0).1 he
    rw [h] at hh
    norm_num at hh
   omega

example : denominator (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=2 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)) ≤ 1 := by simp [inverse,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 simp [denominator,exponent_zero _ h]
example : denominator cancelledZero=2 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse cancelledZero) ≤ 1 := by
  norm_num [inverse,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,cancelledZero,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 simp [denominator,exponent_zero _ h]
example : denominator (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)=2 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)) ≤ 1 := by simp [inverse,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 simp [denominator,exponent_zero _ h]
example : denominator minusHalf=2 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse minusHalf) ≤ 1 := by
  rw [inverse,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv]
  norm_num [minusHalf,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 simp [denominator,exponent_zero _ h]
example : denominator half=4 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse half)=2 := by
  rw [inverse,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv]
  norm_num [half,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 simp [denominator,exponent_one _ h]
example : denominator negativeFieldsHalf=4 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (inverse negativeFieldsHalf)=2 := by
  rw [inverse,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv]
  norm_num [negativeFieldsHalf,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 simp [denominator,exponent_one _ h]
example (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) : (0:ℚ)<1/(denominator z:ℚ) ∧
 1/(denominator z:ℚ) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := finer z hz
example (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1) :
 (denominator z:ℚ) ≤ 4/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := denominator_le z hz hz1
example (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (natBits (denominator z)).length ≤
 2*(RedundantGridTable.encode z).length+9 := DyadicAccuracyResources.output_length z

-- The existing Schmidt consumer accepts this finer reciprocal; this is a
-- mathematical composition, not yet a paid combined producer for its inputs.
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtReciprocalData.Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ‖LocalMacroCompiler.oneWordMatrix (SchmidtReciprocalData.codes (denominator z) rho x y)-
  SchmidtReciprocalData.phase (denominator z) rho x y • UPMMacroPreparation.schmidtGate
   (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
 have h:=SchmidtReciprocalData.compile_schmidt (denominator z) rho x y (denominator_pos z) hρ hx hy hg
 have hf : (1:ℝ)/(denominator z:ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  have hcast : ((1/(denominator z:ℚ)):ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by exact_mod_cast (finer z hz).2
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hcast
 exact lt_of_lt_of_le h.2.1 hf

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtReciprocalData.Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ((SchmidtReciprocalData.codes (denominator z) rho x y).length:ℚ) < 1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by
 have hl:((SchmidtReciprocalData.codes (denominator z) rho x y).length:ℚ) < 288*(denominator z:ℚ) := by
  exact_mod_cast (SchmidtReciprocalData.compile_schmidt (denominator z) rho x y (denominator_pos z) hρ hx hy hg).2.2
 have hb:=denominator_le z hz hz1
 have hm:=mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ)≤288)
 have he : (288:ℚ)*(4/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z)=1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by ring
 exact lt_of_lt_of_le hl (he ▸ hm)

-- One fixed machine really emits the same denominator whose quality is proved.
example :
 ∃ (states : ℕ) (P : ClogCeilResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac, Runs M (RedundantGridTable.encode z) (natBits (denominator z))
  (coef*DyadicAccuracyResources.sizeBudget P (RedundantGridTable.encode z).length)
  (coef*DyadicAccuracyResources.sizeBudget P (RedundantGridTable.encode z).length) ∧
  0<denominator z ∧
  (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z → (0:ℚ)<1/(denominator z:ℚ) ∧ 1/(denominator z:ℚ) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) ∧
  (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1 → (denominator z:ℚ) ≤ 4/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) :=
 DyadicAccuracyResources.raw_certified

end QuantumAlgorithmResearchTests.DyadicAccuracyRegression
