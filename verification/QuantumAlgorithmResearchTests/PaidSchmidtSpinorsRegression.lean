import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtSpinors
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidSchmidtSpinorsRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtSpinorData
example {qD qF qC : ℕ} (D : TM0.Machine Symbol (Fin (qD+1)))
 (F : TM0.Machine Symbol (Fin (qF+1))) (C : TM0.Machine Symbol (Fin (qC+1)))
 (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (tD sD tF sF tC sC : ℕ)
 (hD:Runs D (RedundantGridTable.encode delta++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2048)) (RedundantGridTable.encode (epsilon delta)) tD sD)
 (hX:Runs F (frameInput rho delta x) (frameWord rho delta x) tF sF)
 (hY:Runs F (frameInput rho delta y) (frameWord rho delta y) tF sF)
 (hCX:Runs C (frameWord rho delta x) (columnWord (frameMatrix rho delta x)) tC sC)
 (hCY:Runs C (frameWord rho delta y) (columnWord (frameMatrix rho delta y)) tC sC) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidSchmidtSpinors.program D F C) (PaidSchmidtSpinors.initial rho delta x y)
  ⟨none,default,PaidSchmidtSpinors.finalState rho delta x y⟩ (PaidSchmidtSpinors.budget rho delta x y tD tF tC) :=
 PaidSchmidtSpinors.source_exec D F C rho delta x y tD sD tF sF tC sC hD hX hY hCX hCY
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : input rho delta x y=
 GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) := input_eq rho delta x y
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : carrier rho delta x y 0 0=(rho,delta) ∧
 carrier rho delta x y 0 1=(x 0,x 1) ∧ carrier rho delta x y 1 0=(x 2,y 0) ∧
 carrier rho delta x y 1 1=(y 1,y 2) := ⟨rfl,rfl,rfl,rfl⟩
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 PaidSchmidtSpinors.finalState rho delta x y PaidSchmidtSpinors.outputSlot=
 (columnWord (OriginalFrameData.matrix rho (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div delta (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2048)) x)++
  columnWord (OriginalFrameData.matrix rho (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div delta (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2048)) y)).reverse := PaidSchmidtSpinors.output_only rho delta x y
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (s : PaidSchmidtSpinors.Slot) (h:s≠PaidSchmidtSpinors.outputSlot) :
 PaidSchmidtSpinors.finalState rho delta x y s=[] := PaidSchmidtSpinors.outside rho delta x y s h
end QuantumAlgorithmResearchTests.PaidSchmidtSpinorsRegression
