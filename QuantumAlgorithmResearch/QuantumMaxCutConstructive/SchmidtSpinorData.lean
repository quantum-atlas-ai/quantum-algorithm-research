import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalSchmidtCoordinates
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The original two-spinor data obtained from the first columns of the
executed rational frames. The input is eight original fractions in a fixed
row-major carrier; no spinor, radius, count or phase is supplied. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := VectorNormRadiusData.Vec

def carrier (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : MatrixCodec.Matrix := fun i j=>
 if i=0 then (if j=0 then (rho,delta) else (x 0,x 1))
 else if j=0 then (x 2,y 0) else (y 1,y 2)
def input (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := MatrixCodec.encode (carrier rho delta x y)
def epsilon (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div delta (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2048)
def frameInput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := OriginalFrameData.input rho (epsilon delta) x
def frameMatrix (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := OriginalFrameData.matrix rho (epsilon delta) x
def frameWord (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := OriginalFrameData.output rho (epsilon delta) x
def columnWord (A : MatrixCodec.Matrix) := GaussianCodec.encode (A 0 0)++GaussianCodec.encode (A 1 0)
def spinor (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (i : Fin 2) := frameMatrix rho delta x i 0
def output (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := columnWord (frameMatrix rho delta x)++columnWord (frameMatrix rho delta y)
def frameInputWidth (n : ℕ) := 9*n+108
def frameOutputWidth (n : ℕ) := OriginalFrameData.outputWidth (frameInputWidth n)
def outputWidth (n : ℕ) := 2*frameOutputWidth n

theorem input_eq (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : input rho delta x y=
 GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) := by
 simp [input,carrier,MatrixCodec.encode,GaussianCodec.encode,VectorNormRadiusData.encode,List.append_assoc]

theorem epsilon_value (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (epsilon delta)=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048 := by
 simp [epsilon,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

theorem frameWord_eq_encode (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : frameWord rho delta x=MatrixCodec.encode (frameMatrix rho delta x) :=
 OriginalFrameData.output_eq_encode rho (epsilon delta) x

theorem columnWord_length (A : MatrixCodec.Matrix) : (columnWord A).length ≤ (MatrixCodec.encode A).length := by
 simp only [columnWord,MatrixCodec.encode,List.length_append]
 omega

theorem spinor_value (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (i : Fin 2) :
 RedundantCayley.values (spinor rho delta x i)=RationalSchmidtCoordinates.spinorData
  (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) i := by
 have h:=congrFun (congrFun (OriginalFrameData.valuesMatrix_eq_data rho (epsilon delta) x) i) 0
 calc
  _=RationalFrameCoordinates.data (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (epsilon delta)) i 0:=h
  _=RationalSchmidtCoordinates.spinorData (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (epsilon delta)) i:=by
    fin_cases i <;> rfl
  _=_:=by rw [epsilon_value]

theorem spinor_error (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (i : Fin 2)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖gaussianRatComplex (RedundantCayley.values (spinor rho delta x i))-
  cartesianSpinor (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) i‖ ≤
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/1024 := by
 rw [spinor_value]
 have h:=RationalSchmidtCoordinates.spinorData_error (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048)
  hρ (by positivity) hlo i
 calc
  _ ≤ 2*((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048:ℚ):ℝ):=h
  _=(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/1024:=by push_cast;ring

theorem input_lengths (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (RedundantGridTable.encode rho).length ≤ (input rho delta x y).length ∧
 (RedundantGridTable.encode delta).length ≤ (input rho delta x y).length ∧
 (VectorNormRadiusData.encode x).length ≤ (input rho delta x y).length ∧
 (VectorNormRadiusData.encode y).length ≤ (input rho delta x y).length := by
 rw [input_eq]
 simp only [GaussianCodec.encode,List.length_append]
 omega

theorem rho_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : (RedundantGridTable.encode rho).length ≤ (input rho delta x y).length := (input_lengths rho delta x y).1
theorem delta_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : (RedundantGridTable.encode delta).length ≤ (input rho delta x y).length := (input_lengths rho delta x y).2.1
theorem x_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : (VectorNormRadiusData.encode x).length ≤ (input rho delta x y).length := (input_lengths rho delta x y).2.2.1
theorem y_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : (VectorNormRadiusData.encode y).length ≤ (input rho delta x y).length := (input_lengths rho delta x y).2.2.2

theorem epsilon_bound (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input rho delta x y).length+12) (epsilon delta) :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (ScaledDyadicSqrtData.codec_bound delta) (delta_length rho delta x y))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide:2048 ≤ 2^11))

theorem epsilon_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (RedundantGridTable.encode (epsilon delta)).length ≤ 8*(input rho delta x y).length+108 := by
 have h:=RedundantGridTable.encode_length (epsilon_bound rho delta x y)
 omega

theorem frameInput_length_x (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (frameInput rho delta x).length ≤ frameInputWidth (input rho delta x y).length := by
 have he:=epsilon_length rho delta x y
 have hi:(RedundantGridTable.encode rho).length+(VectorNormRadiusData.encode x).length ≤ (input rho delta x y).length:=by
  rw [input_eq]
  simp only [GaussianCodec.encode,List.length_append]
  omega
 simp only [frameInput,OriginalFrameData.input,GaussianCodec.encode,List.length_append,frameInputWidth]
 omega

theorem frameInput_length_y (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (frameInput rho delta y).length ≤ frameInputWidth (input rho delta x y).length := by
 have he:=epsilon_length rho delta x y
 have hi:(RedundantGridTable.encode rho).length+(VectorNormRadiusData.encode y).length ≤ (input rho delta x y).length:=by
  rw [input_eq]
  simp only [GaussianCodec.encode,List.length_append]
  omega
 simp only [frameInput,OriginalFrameData.input,GaussianCodec.encode,List.length_append,frameInputWidth]
 omega

theorem frameWord_length_x (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (frameWord rho delta x).length ≤ frameOutputWidth (input rho delta x y).length :=
 (OriginalFrameData.output_length rho (epsilon delta) x).trans
  (OriginalFrameData.outputWidth_mono (frameInput_length_x rho delta x y))

theorem frameWord_length_y (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (frameWord rho delta y).length ≤ frameOutputWidth (input rho delta x y).length :=
 (OriginalFrameData.output_length rho (epsilon delta) y).trans
  (OriginalFrameData.outputWidth_mono (frameInput_length_y rho delta x y))

theorem column_length_x (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (columnWord (frameMatrix rho delta x)).length ≤ frameOutputWidth (input rho delta x y).length := by
 have h:=columnWord_length (frameMatrix rho delta x)
 rw [← frameWord_eq_encode] at h
 exact h.trans (frameWord_length_x rho delta x y)

theorem column_length_y (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (columnWord (frameMatrix rho delta y)).length ≤ frameOutputWidth (input rho delta x y).length := by
 have h:=columnWord_length (frameMatrix rho delta y)
 rw [← frameWord_eq_encode] at h
 exact h.trans (frameWord_length_y rho delta x y)

theorem output_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (output rho delta x y).length ≤ outputWidth (input rho delta x y).length := by
 have hx:=column_length_x rho delta x y
 have hy:=column_length_y rho delta x y
 simp only [output,List.length_append,outputWidth]
 omega

theorem frameInputWidth_mono {m n : ℕ} (h:m ≤ n) : frameInputWidth m ≤ frameInputWidth n := by unfold frameInputWidth;omega
theorem frameOutputWidth_mono {m n : ℕ} (h:m ≤ n) : frameOutputWidth m ≤ frameOutputWidth n :=
 OriginalFrameData.outputWidth_mono (frameInputWidth_mono h)
theorem outputWidth_mono {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n := Nat.mul_le_mul_left 2 (frameOutputWidth_mono h)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorData
