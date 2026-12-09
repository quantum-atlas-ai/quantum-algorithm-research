import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Total redundant phase data for the original Schmidt construction.
The correction term handles zero through the actual total inverse; this
data module itself does not claim that any machine has been executed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley
abbrev Vec := SchmidtWedgeData.Vec

def input (z : Gaussian) := GaussianCodec.encode z
def denominator (z : Gaussian) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 z.2)
def prepOutput (z : Gaussian) := GaussianCodec.encode (square z) ++ RedundantGridTable.encode (denominator z)
def finishInput (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := GaussianCodec.encode (n,m) ++ RedundantGridTable.encode d
def finishResult (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Gaussian :=
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub d n) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv d)), Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul m (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv d))
def phaseResult (z : Gaussian) := finishResult (square z).1 (square z).2 (denominator z)
def output (z : Gaussian) := GaussianCodec.encode (phaseResult z)
def originalPhase (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := phaseResult (SchmidtWedgeData.originalWedge rho delta x y)
def originalInput := SchmidtWedgeData.originalInput
def originalOutput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := GaussianCodec.encode (originalPhase rho delta x y)
def prepWidth (n : ℕ) := 96*n+132
def outputWidth (n : ℕ) := 192*n+296
def originalWidth (n : ℕ) := 192*(8*SchmidtSpinorData.frameOutputWidth n+10)+296

theorem prepOutput_eq_finishInput (z : Gaussian) :
 prepOutput z=finishInput (square z).1 (square z).2 (denominator z) := rfl

theorem denominator_value (z : Gaussian) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (denominator z)=(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.1)^2+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.2)^2 := by
 simp only [denominator,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,pow_two]

theorem denominator_zero_iff (z : Gaussian) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (denominator z)=0 ↔ values z=(0,0) := by
 rw [denominator_value]
 constructor
 · intro h
   have h1 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.1=0 := by nlinarith [sq_nonneg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.2)]
   have h2 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.2=0 := by nlinarith [sq_nonneg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.1)]
   exact Prod.ext h1 h2
 · intro h
   have h1 := congrArg Prod.fst h
   have h2 := congrArg Prod.snd h
   change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.1=0 at h1
   change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.2=0 at h2
   rw [h1,h2]
   norm_num

theorem finishResult_values (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : values (finishResult n m d)=
 if Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value d=0 then (1,0) else (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value n/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value d,value m/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value d) := by
 simp only [finishResult,values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 by_cases h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value d=0
 · simp [h]
 · simp only [if_neg h]
   apply Prod.ext
   · field_simp
     ring
   · simp only [div_eq_mul_inv]

theorem phaseResult_values (z : Gaussian) :
 values (phaseResult z)=RationalSchmidtCoordinates.phasePair (values z) := by
 rw [phaseResult,finishResult_values]
 by_cases hz : values z=(0,0)
 · have hd : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (denominator z)=0 := (denominator_zero_iff z).mpr hz
   simp only [hd,if_pos, RationalSchmidtCoordinates.phasePair,hz]
 · have hd : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (denominator z)≠0 := fun h=>hz ((denominator_zero_iff z).mp h)
   rw [if_neg hd,RationalSchmidtCoordinates.phasePair,if_neg hz]
   simp only [denominator_value,square,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,values,pow_two]
   apply Prod.ext <;> ring

theorem originalPhase_values (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 values (originalPhase rho delta x y)=RationalSchmidtCoordinates.phaseData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := by
 rw [originalPhase,phaseResult_values,SchmidtWedgeData.originalWedge_value]
 rfl

theorem phaseResult_norm (z : Gaussian) : ‖gaussianRatComplex (values (phaseResult z))‖=1 := by
 rw [phaseResult_values]
 exact RationalSchmidtCoordinates.phasePair_norm (values z)

theorem originalPhase_error (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) (hδ1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ‖gaussianRatComplex (values (originalPhase rho delta x y))-
  RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)‖ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/8 := by
 rw [originalPhase_values]
 exact RationalSchmidtCoordinates.phaseData_error _ _ _ _ hρ hδ hδ1 hx hy hg

theorem denominator_bound {b : ℕ} {z : Gaussian} (hz : PairBound b z) :
 Bound (4*b+4) (denominator z) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 hz.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 hz.2)
 convert h using 1 <;> first | rfl | omega

theorem finishResult_bound {b : ℕ} {n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
 (hn:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b n) (hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b m) (hd:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b d) :
 PairBound (3*b+5) (finishResult n m d) := by
 have h1:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (b:=0) (n:=1) (by decide))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound hd hn) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hd))
 have h2:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hm (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hd)
 constructor
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h1 (by omega)
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h2 (by omega)

theorem phaseResult_bound {b : ℕ} {z : Gaussian} (hz : PairBound b z) :
 PairBound (12*b+17) (phaseResult z) := by
 have hs:=square_bound hz
 have hd:=denominator_bound hz
 have h:=finishResult_bound hs.1 hs.2 hd
 convert h using 1 <;> first | rfl | omega

theorem denominator_length (z : Gaussian) :
 (RedundantGridTable.encode (denominator z)).length ≤ 32*(input z).length+44 := by
 have h:=RedundantGridTable.encode_length (denominator_bound (GaussianCodec.encode_bound z))
 change (RedundantGridTable.encode (denominator z)).length ≤ 8*(4*(input z).length+4)+12 at h
 omega

theorem prepOutput_length (z : Gaussian) : (prepOutput z).length ≤ prepWidth (input z).length := by
 have hs:=GaussianCodec.encode_length (square_bound (GaussianCodec.encode_bound z))
 change (GaussianCodec.encode (square z)).length ≤ 16*(4*(input z).length+4)+24 at hs
 have hd:=denominator_length z
 simp only [prepOutput,List.length_append,prepWidth]
 omega

theorem output_length (z : Gaussian) : (output z).length ≤ outputWidth (input z).length := by
 have h:=GaussianCodec.encode_length (phaseResult_bound (GaussianCodec.encode_bound z))
 change (GaussianCodec.encode (phaseResult z)).length ≤ 16*(12*(input z).length+17)+24 at h
 unfold output outputWidth
 omega

theorem originalPhase_bound (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 PairBound (12*(8*SchmidtSpinorData.frameOutputWidth (originalInput rho delta x y).length+10)+17)
  (originalPhase rho delta x y) := phaseResult_bound (SchmidtWedgeData.originalWedge_bound rho delta x y)

theorem originalOutput_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (originalOutput rho delta x y).length ≤ originalWidth (originalInput rho delta x y).length := by
 have h:=GaussianCodec.encode_length (originalPhase_bound rho delta x y)
 unfold originalOutput originalWidth
 omega

theorem prepWidth_mono {m n : ℕ} (h:m ≤ n) : prepWidth m ≤ prepWidth n := by unfold prepWidth;omega
theorem outputWidth_mono {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n := by unfold outputWidth;omega
theorem originalWidth_mono {m n : ℕ} (h:m ≤ n) : originalWidth m ≤ originalWidth n := by
 have hf:=SchmidtSpinorData.frameOutputWidth_mono h
 unfold originalWidth
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseData
