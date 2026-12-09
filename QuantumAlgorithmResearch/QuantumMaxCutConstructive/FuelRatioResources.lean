import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFuelRatio
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual rational fuel argument from the sole twelve stored natural fields.
The fixed division, addition and multiplication machines are selected internally.
Four handoffs, the two real literal emissions, every outer raw-call square and
both raw I/O charges remain in an original-stored-length polynomial envelope. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational FuelRatioData
structure Constants where
 division : ℕ
 addition : ℕ
 product : ℕ

def divisionTime (P : Constants) (n : ℕ) := P.division*(1+2*width n)^3
def additionTime (P : Constants) (n : ℕ) := P.addition*(1+2*width n)^6
def productTime (P : Constants) (n : ℕ) := P.product*(1+2*width n)^3
def sourceSize (P : Constants) (n : ℕ) :=
 20000*(1+n)^2+1000*(1+width n)^2+
 2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (divisionTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (additionTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (productTime P n)+1000

def sizeBudget (P : Constants) (n : ℕ) := (1+n)^2+sourceSize P n+(1+width n)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem binary_budget_bound (left right : Bits) (time W : ℕ)
 (hl:left.length ≤ W) (hr:right.length ≤ W) :
 PaidBinaryMachineCall.budget left right time ≤ 100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) time+1 := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by omega : left.length+right.length ≤ 2*W) (le_refl time)
 unfold PaidBinaryMachineCall.budget
 omega

theorem source_budget_bound (P : Constants) (x : VectorNormRadiusData.Vec) :
 PaidFuelRatio.budget x (divisionTime P (encode x).length) (additionTime P (encode x).length)
  (productTime P (encode x).length) ≤ sourceSize P (encode x).length := by
 let n:=(encode x).length
 let W:=width n
 let U:=(1+W)^2
 have hq:=quotient_length x
 have hp:=plus_length x
 have hs:=scaled_length x
 have h1:=literal1_length x
 have h8:=literal8_length x
 change (RedundantGridTable.encode (quotient x)).length ≤ W at hq
 change (RedundantGridTable.encode (plus x)).length ≤ W at hp
 change (RedundantGridTable.encode (scaled x)).length ≤ W at hs
 change (RedundantGridTable.encode (ofNat 1)).length ≤ W at h1
 change (RedundantGridTable.encode (ofNat 8)).length ≤ W at h8
 have hD0:=binary_budget_bound (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 0))
  (divisionTime P n) W (coordinate_length x 1) (coordinate_length x 0)
 have hA:=binary_budget_bound (RedundantGridTable.encode (quotient x)) (RedundantGridTable.encode (ofNat 1))
  (additionTime P n) W hq h1
 have hM:=binary_budget_bound (RedundantGridTable.encode (ofNat 8)) (RedundantGridTable.encode (plus x))
  (productTime P n) W h8 hp
 have hD1:=binary_budget_bound (RedundantGridTable.encode (scaled x)) (RedundantGridTable.encode (x 2))
  (divisionTime P n) W hs (coordinate_length x 2)
 have hf:PaidVectorTripleInput.budget x ≤ 20000*(1+n)^2:=le_rfl
 unfold PaidFuelRatio.budget sourceSize
 change PaidVectorTripleInput.budget x+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 0)) (divisionTime P n)+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (quotient x)) (RedundantGridTable.encode (ofNat 1)) (additionTime P n)+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat 8)) (RedundantGridTable.encode (plus x)) (productTime P n)+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (scaled x)) (RedundantGridTable.encode (x 2)) (divisionTime P n)+82+226+1 ≤
  20000*(1+n)^2+1000*U+2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (additionTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (productTime P n)+1000
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 have hw:=FuelRatioData.width_mono h
 unfold sizeBudget sourceSize divisionTime additionTime productTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- One fixed actual machine precedes all twelve-field inputs. Both divisions
and both other arithmetic stages are internally supplied; no positive-denominator,
nonzero-input, intermediate codec or child execution premise is exposed. -/
theorem raw_ratio :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : VectorNormRadiusData.Vec,Runs M (encode x) (RedundantGridTable.encode (ratio x))
  (coef*sizeBudget P (encode x).length) (coef*sizeBudget P (encode x).length) := by
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidRedundantFractionDivision.raw_division
 obtain ⟨qA,CA,A,hCA,hA⟩:=PaidRedundantFractionAddition.raw_addition
 obtain ⟨qM,CM,R,hCM,hR⟩:=PaidRedundantFractionProduct.raw_product
 let P:Constants:=⟨CD,CA,CM⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidFuelRatio.program D A R)
  PaidFuelRatio.rawSlot PaidFuelRatio.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro x
 let n:=(encode x).length
 let W:=width n
 let tD:=divisionTime P n
 let tA:=additionTime P n
 let tM:=productTime P n
 have hlenD0:(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 0)).length ≤ 2*W:=by
  have h0:=coordinate_length x 0
  have h1:=coordinate_length x 1
  change (RedundantGridTable.encode (x 0)).length ≤ W at h0
  change (RedundantGridTable.encode (x 1)).length ≤ W at h1
  simp only [List.length_append]
  omega
 have hlenA:(RedundantGridTable.encode (quotient x)++RedundantGridTable.encode (ofNat 1)).length ≤ 2*W:=by
  have hq:=quotient_length x
  have h1:=literal1_length x
  change (RedundantGridTable.encode (quotient x)).length ≤ W at hq
  change (RedundantGridTable.encode (ofNat 1)).length ≤ W at h1
  simp only [List.length_append]
  omega
 have hlenM:(RedundantGridTable.encode (ofNat 8)++RedundantGridTable.encode (plus x)).length ≤ 2*W:=by
  have h8:=literal8_length x
  have hp:=plus_length x
  change (RedundantGridTable.encode (ofNat 8)).length ≤ W at h8
  change (RedundantGridTable.encode (plus x)).length ≤ W at hp
  simp only [List.length_append]
  omega
 have hlenD1:(RedundantGridTable.encode (scaled x)++RedundantGridTable.encode (x 2)).length ≤ 2*W:=by
  have hs:=scaled_length x
  have h2:=coordinate_length x 2
  change (RedundantGridTable.encode (scaled x)).length ≤ W at hs
  change (RedundantGridTable.encode (x 2)).length ≤ W at h2
  simp only [List.length_append]
  omega
 have hfD0:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left hlenD0 1) 3)
 have hfA:=Nat.mul_le_mul_left CA (Nat.pow_le_pow_left (Nat.add_le_add_left hlenA 1) 6)
 have hfM:=Nat.mul_le_mul_left CM (Nat.pow_le_pow_left (Nat.add_le_add_left hlenM 1) 3)
 have hfD1:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left hlenD1 1) 3)
 have hDiv1:Runs D (RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 0))
  (RedundantGridTable.encode (quotient x)) tD tD:=runs_mono (hD (x 1) (x 0)) hfD0 hfD0
 have hAdd:Runs A (RedundantGridTable.encode (quotient x)++RedundantGridTable.encode (ofNat 1))
  (RedundantGridTable.encode (plus x)) tA tA:=runs_mono (hA (quotient x) (ofNat 1)) hfA hfA
 have hMul:Runs R (RedundantGridTable.encode (ofNat 8)++RedundantGridTable.encode (plus x))
  (RedundantGridTable.encode (scaled x)) tM tM:=runs_mono (hR (ofNat 8) (plus x)) hfM hfM
 have hDiv2:Runs D (RedundantGridTable.encode (scaled x)++RedundantGridTable.encode (x 2))
  (RedundantGridTable.encode (ratio x)) tD tD:=runs_mono (hD (scaled x) (x 2)) hfD1 hfD1
 obtain ⟨ticks,hrun,hclock⟩:=PaidFuelRatio.source_exec D A R x tD tD tA tA tM tM hDiv1 hAdd hMul hDiv2
 have hh:=hM (encode x) (RedundantGridTable.encode (ratio x)) ticks default hrun
 have hb:=source_budget_bound P x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidFuelRatio.program D A R) ticks
  (TM2.init PaidFuelRatio.rawSlot (encode x).reverse) ≤ PaidFuelRatio.budget x tD tA tM at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (ratio_length x) 1) 2
 have hf:(1+(encode x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidFuelRatio.program D A R) ticks
  (TM2.init PaidFuelRatio.rawSlot (encode x).reverse)+(1+(RedundantGridTable.encode (ratio x)).length)^2 ≤ sizeBudget P n := by
  unfold sizeBudget
  dsimp only [n,tD,tA,tM] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

/-- The semantic fuel argument is attached to the exact representative
produced by the same actual run, including total zero-division cases. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : VectorNormRadiusData.Vec,Runs M (encode x) (RedundantGridTable.encode (ratio x))
  (coef*sizeBudget P (encode x).length) (coef*sizeBudget P (encode x).length) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ratio x)=8*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 1)/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 0)+1)/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 2) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_ratio
 exact ⟨states,P,coef,M,hcoef,fun x=>⟨hM x,ratio_value x⟩⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioResources
