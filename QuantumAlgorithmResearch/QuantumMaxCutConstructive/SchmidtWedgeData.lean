import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Stored Gaussian products and the original two-spinor wedge. All value
identities are total; only the separate error and lower bound use the original
positive-radius, tolerance, norm and retained-gain hypotheses. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley
abbrev Vec := SchmidtSpinorData.Vec

def product (z w : Gaussian) : Gaussian :=
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 w.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 w.2),Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 w.2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 w.1))
def subGaussian (z w : Gaussian) : Gaussian := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub z.1 w.1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub z.2 w.2)
def productInput (z w : Gaussian) := GaussianCodec.encode z++GaussianCodec.encode w
def matrixProduct (A : MatrixCodec.Matrix) (i : Fin 2) :=
 if i=0 then product (A 0 0) (A 1 1) else product (A 0 1) (A 1 0)
def wedgeMatrix (A : MatrixCodec.Matrix) := subGaussian (matrixProduct A 0) (matrixProduct A 1)
def matrixOutput (A : MatrixCodec.Matrix) := GaussianCodec.encode (wedgeMatrix A)
def spinorMatrix (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : MatrixCodec.Matrix := fun i j=>
 if i=0 then SchmidtSpinorData.spinor rho delta x j else SchmidtSpinorData.spinor rho delta y j
def originalWedge (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := wedgeMatrix (spinorMatrix rho delta x y)
def originalInput := SchmidtSpinorData.input
def originalOutput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := GaussianCodec.encode (originalWedge rho delta x y)
def width (n : ℕ) := 1000*(1+n)
def originalWidth (n : ℕ) := 128*SchmidtSpinorData.frameOutputWidth n+184

theorem product_values (z w : Gaussian) : values (product z w)=RationalSchmidtCoordinates.mulPair (values z) (values w) := by
 simp [product,values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add,RationalSchmidtCoordinates.mulPair]
theorem subGaussian_values (z w : Gaussian) : values (subGaussian z w)=values z-values w := by
 simp [subGaussian,values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub]
theorem wedgeMatrix_values (A : MatrixCodec.Matrix) : values (wedgeMatrix A)=
 RationalSchmidtCoordinates.mulPair (values (A 0 0)) (values (A 1 1))-
 RationalSchmidtCoordinates.mulPair (values (A 0 1)) (values (A 1 0)) := by
 simp [wedgeMatrix,subGaussian_values,matrixProduct,product_values]

theorem spinorMatrix_encode_eq_output (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 MatrixCodec.encode (spinorMatrix rho delta x y)=SchmidtSpinorData.output rho delta x y := by
 simp [spinorMatrix,MatrixCodec.encode,SchmidtSpinorData.output,SchmidtSpinorData.columnWord,
  SchmidtSpinorData.spinor,List.append_assoc]

theorem originalWedge_value (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : values (originalWedge rho delta x y)=
 RationalSchmidtCoordinates.wedgeData (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) := by
 simp [originalWedge,wedgeMatrix_values,spinorMatrix,SchmidtSpinorData.spinor_value,RationalSchmidtCoordinates.wedgeData]

theorem originalWedge_error (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) (hδ1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
 ‖gaussianRatComplex (values (originalWedge rho delta x y))-
  RationalSchmidtCoordinates.wedge (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)‖ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/128 := by
 rw [originalWedge_value]
 have he:=RationalSchmidtCoordinates.wedgeData_error (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) hρ (by positivity) (by linarith) hx hy
 calc
  _ ≤ 16*((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048:ℚ):ℝ):=he
  _=(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/128:=by push_cast;ring

theorem originalWedge_norm_lower (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) (hδ1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 1/8 ≤ ‖gaussianRatComplex (values (originalWedge rho delta x y))‖ := by
 have he:=originalWedge_error rho delta x y hρ hδ hδ1 hx hy
 have hl:=RationalSchmidtCoordinates.wedge_lower (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) hg
 have ht:=norm_add_le (RationalSchmidtCoordinates.wedge (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)-
  gaussianRatComplex (values (originalWedge rho delta x y)))
  (gaussianRatComplex (values (originalWedge rho delta x y)))
 rw [sub_add_cancel,norm_sub_rev] at ht
 have hd:(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ) ≤ 1:=by exact_mod_cast hδ1
 linarith

theorem product_bound {b c : ℕ} {z w : Gaussian} (hz:PairBound b z) (hw:PairBound c w) :
 PairBound (2*b+2*c+4) (product z w) := by
 have hr:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 hw.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 hw.2)
 have hi:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 hw.2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 hw.1)
 constructor
 · convert hr using 1 <;> first | rfl | omega
 · convert hi using 1 <;> first | rfl | omega

theorem subGaussian_bound {b c : ℕ} {z w : Gaussian} (hz:PairBound b z) (hw:PairBound c w) :
 PairBound (b+c+2) (subGaussian z w) := ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound hz.1 hw.1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound hz.2 hw.2⟩

theorem matrixProduct_bound {b : ℕ} {A : MatrixCodec.Matrix} (hA:RedundantPellSelection.MatrixBound b A) (i : Fin 2) :
 PairBound (4*b+4) (matrixProduct A i) := by
 fin_cases i
 · simpa [matrixProduct,show 2*b+2*b+4=4*b+4 by omega] using product_bound (hA 0 0) (hA 1 1)
 · simpa [matrixProduct,show 2*b+2*b+4=4*b+4 by omega] using product_bound (hA 0 1) (hA 1 0)

theorem wedgeMatrix_bound {b : ℕ} {A : MatrixCodec.Matrix} (hA:RedundantPellSelection.MatrixBound b A) :
 PairBound (8*b+10) (wedgeMatrix A) := by
 have h:=subGaussian_bound (matrixProduct_bound hA 0) (matrixProduct_bound hA 1)
 convert h using 1 <;> first | rfl | omega

theorem productInput_bound (z w : Gaussian) :
 PairBound (productInput z w).length z ∧ PairBound (productInput z w).length w := by
 have hz:=GaussianCodec.encode_bound z
 have hw:=GaussianCodec.encode_bound w
 have hlz:(GaussianCodec.encode z).length ≤ (productInput z w).length:=by simp [productInput]
 have hlw:(GaussianCodec.encode w).length ≤ (productInput z w).length:=by simp [productInput]
 exact ⟨pair_mono hz hlz,pair_mono hw hlw⟩

theorem product_output_length (z w : Gaussian) : (GaussianCodec.encode (product z w)).length ≤ 64*(productInput z w).length+88 := by
 obtain ⟨hz,hw⟩:=productInput_bound z w
 have h:=GaussianCodec.encode_length (product_bound hz hw)
 omega

theorem matrix_output_length (A : MatrixCodec.Matrix) : (matrixOutput A).length ≤ 128*(MatrixCodec.encode A).length+184 := by
 have h:=GaussianCodec.encode_length (wedgeMatrix_bound (MatrixCodec.encode_bound A))
 unfold matrixOutput
 omega

theorem matrix_output_width (A : MatrixCodec.Matrix) : (matrixOutput A).length ≤ width (MatrixCodec.encode A).length := by
 have h:=matrix_output_length A
 unfold width
 omega

theorem spinorMatrix_bound (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 RedundantPellSelection.MatrixBound (SchmidtSpinorData.frameOutputWidth (originalInput rho delta x y).length) (spinorMatrix rho delta x y) := by
 have hX:=MatrixCodec.encode_bound (SchmidtSpinorData.frameMatrix rho delta x)
 have hY:=MatrixCodec.encode_bound (SchmidtSpinorData.frameMatrix rho delta y)
 rw [← SchmidtSpinorData.frameWord_eq_encode] at hX hY
 intro i j
 fin_cases i
 · exact pair_mono (hX j 0) (SchmidtSpinorData.frameWord_length_x rho delta x y)
 · exact pair_mono (hY j 0) (SchmidtSpinorData.frameWord_length_y rho delta x y)

theorem originalWedge_bound (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 PairBound (8*SchmidtSpinorData.frameOutputWidth (originalInput rho delta x y).length+10) (originalWedge rho delta x y) :=
 wedgeMatrix_bound (spinorMatrix_bound rho delta x y)

theorem original_matrix_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (MatrixCodec.encode (spinorMatrix rho delta x y)).length ≤ SchmidtSpinorData.outputWidth (originalInput rho delta x y).length := by
 rw [spinorMatrix_encode_eq_output]
 exact SchmidtSpinorData.output_length rho delta x y

theorem original_output_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (originalOutput rho delta x y).length ≤ originalWidth (originalInput rho delta x y).length := by
 have h:=GaussianCodec.encode_length (originalWedge_bound rho delta x y)
 unfold originalOutput originalWidth
 omega

theorem width_mono {m n : ℕ} (h:m ≤ n) : width m ≤ width n := by unfold width;omega
theorem originalWidth_mono {m n : ℕ} (h:m ≤ n) : originalWidth m ≤ originalWidth n :=
 Nat.add_le_add_right (Nat.mul_le_mul_left 128 (SchmidtSpinorData.frameOutputWidth_mono h)) 184
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeData
