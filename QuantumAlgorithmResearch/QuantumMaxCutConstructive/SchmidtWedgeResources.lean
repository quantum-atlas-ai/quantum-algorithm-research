import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtWedge
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianProductResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual original Schmidt wedge from the original rho, delta and vectors.
Both complete spinors are produced internally and their original word is
consumed by the complete matrix-wedge machine. All arithmetic residues are
physically drained before the sole Gaussian output is returned. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtWedgeData
structure Constants where
 spinors : SchmidtSpinorResources.Constants

def sizeBudget (P : Constants) (n : ℕ) :=
 SchmidtSpinorResources.sizeBudget P.spinors n+
 (1+SchmidtSpinorData.outputWidth n)^6+1

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 have hs:=SchmidtSpinorResources.sizeBudget_mono P.spinors h
 have hw:=SchmidtSpinorData.outputWidth_mono h
 unfold sizeBudget
 gcongr

/-- Actual matrix entries, two complete product sources, both component
subtractions and all arithmetic residues are included in this clean raw run. -/
theorem raw_matrix_wedge :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ A : MatrixCodec.Matrix,Runs M (MatrixCodec.encode A) (matrixOutput A)
  (coef*(1+(MatrixCodec.encode A).length)^6) (coef*(1+(MatrixCodec.encode A).length)^6) := by
 obtain ⟨states,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler
  PaidSchmidtWedge.program PaidSchmidtWedge.inputSlot PaidSchmidtWedge.outputSlot
 let D:=100000000000000000000
 let R:=Fintype.card PaidSchmidtWedge.Slot
 let H:=GaussianProductResources.rawCoefficient R D
 refine ⟨states,C*H,M,Nat.mul_pos hC (by dsimp only [H,GaussianProductResources.rawCoefficient];omega),?_⟩
 intro A
 have e:=PaidSchmidtWedge.source_exec A
 have hr:=hM (MatrixCodec.encode A) (matrixOutput A) (PaidSchmidtWedge.budget A)
  default (PaidSchmidtWedge.finalState A) e (PaidSchmidtWedge.output_correct A)
 have ho:(matrixOutput A).length ≤ 160*(MatrixCodec.encode A).length+200:=by
  have h:=matrix_output_length A
  omega
 have hb:PaidSchmidtWedge.budget A ≤ D*(1+(MatrixCodec.encode A).length)^3:=PaidSchmidtWedge.budget_cubic A
 have hf:=Nat.mul_le_mul_left C (GaussianProductResources.residual_budget_bound (K:=PaidSchmidtWedge.Slot)
  (MatrixCodec.encode A) (matrixOutput A) (PaidSchmidtWedge.budget A) D ho hb)
 have he:C*(H*(1+(MatrixCodec.encode A).length)^6)=C*H*(1+(MatrixCodec.encode A).length)^6:=by ring
 exact runs_mono hr (hf.trans_eq he) (hf.trans_eq he)

/-- The original eight fractions produce both spinors, then the actual wedge.
The ordinary bridge retains the complete spinor and wedge clocks and spaces. -/
theorem raw_wedge :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (originalOutput rho delta x y)
  (coef*sizeBudget P (originalInput rho delta x y).length)
  (coef*sizeBudget P (originalInput rho delta x y).length) := by
 obtain ⟨qS,PS,CS,S,hCS,hS⟩:=SchmidtSpinorResources.raw_spinors
 obtain ⟨qW,CW,W,hCW,hW⟩:=raw_matrix_wedge
 let P:Constants:=⟨PS⟩
 let coef:=CS+CW+1
 refine ⟨(qS+1)+qW,P,coef,@composeMachine qS qW S W,by dsimp only [coef];omega,?_⟩
 intro rho delta x y
 let n:=(originalInput rho delta x y).length
 let U:=SchmidtSpinorResources.sizeBudget PS n
 let V:=(1+SchmidtSpinorData.outputWidth n)^6
 let B:=sizeBudget P n
 have hs:Runs S (originalInput rho delta x y) (SchmidtSpinorData.output rho delta x y) (CS*U) (CS*U):=hS rho delta x y
 have hl:(MatrixCodec.encode (spinorMatrix rho delta x y)).length ≤ SchmidtSpinorData.outputWidth n:=by
  rw [spinorMatrix_encode_eq_output]
  exact SchmidtSpinorData.output_length rho delta x y
 have hwFee:=Nat.mul_le_mul_left CW (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 6)
 have hw:Runs W (SchmidtSpinorData.output rho delta x y) (originalOutput rho delta x y) (CW*V) (CW*V):=by
  rw [←spinorMatrix_encode_eq_output]
  exact runs_mono (hW (spinorMatrix rho delta x y)) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CS*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CS*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CS hu) (Nat.mul_le_mul_left CW hv)) hb
   _=coef*B:=by dsimp only [coef];ring
 have hsS:CS*U ≤ coef*B:=by omega
 have hsW:CW*V ≤ coef*B:=by omega
 exact compose_runs S W _ _ _ _ _ _ _ _ _ hs hw ht hsS hsW

/-- The same produced Gaussian has the exact original wedge value, with the
original conditional error and gain-conditioned nonzero lower bound. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (originalOutput rho delta x y)
  (coef*sizeBudget P (originalInput rho delta x y).length)
  (coef*sizeBudget P (originalInput rho delta x y).length) ∧
 RedundantCayley.values (originalWedge rho delta x y)=RationalSchmidtCoordinates.wedgeData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1 →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  ‖gaussianRatComplex (RedundantCayley.values (originalWedge rho delta x y))-
   RationalSchmidtCoordinates.wedge (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)‖ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/128 ∧
  (0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
   1/8 ≤ ‖gaussianRatComplex (RedundantCayley.values (originalWedge rho delta x y))‖)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wedge
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 refine ⟨hM rho delta x y,originalWedge_value rho delta x y,?_⟩
 intro hr hd hd1 hx hy
 exact ⟨originalWedge_error rho delta x y hr hd hd1 hx hy,
  fun hg=>originalWedge_norm_lower rho delta x y hr hd hd1 hx hy hg⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeResources
