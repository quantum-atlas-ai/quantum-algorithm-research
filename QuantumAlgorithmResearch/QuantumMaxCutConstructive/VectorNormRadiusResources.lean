import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorNormRadius
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAbsolute
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionAddition
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One actual machine produces the original redundant norm and radius from
the sole twelve-field vector. All arithmetic implementations are selected
internally. Copying, addition handoffs, literal emission, final assembly and
raw I/O are retained in a bound on the original stored-field bit length. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusResources
open VectorNormRadiusData

structure Constants where
 square : ℕ
 sign : ℕ
 absolute : ℕ
 addition : ℕ

def squareTime (P : Constants) (n : ℕ) := P.square*(1+width n)^3
def absTime (P : Constants) (n : ℕ) := P.absolute*PaidFractionAbsolute.sizeBudget P.sign (width n)
def addTime (P : Constants) (n : ℕ) := P.addition*(1+2*width n)^6
def sourceSize (P : Constants) (n : ℕ) :=
 20000*(1+n)^2+5000*(1+width n)^2+
 3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n) (squareTime P n)+
 3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n) (absTime P n)+
 5*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (addTime P n)+8
def sizeBudget (P : Constants) (n : ℕ) := (1+n)^2+sourceSize P n+(1+width n)^2

theorem add_input_lengths (x : Vec) (i : Fin 5) :
 (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i)).length ≤ width (encode x).length ∧
 (RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i)).length ≤ width (encode x).length := by
 fin_cases i
 · exact ⟨square_length x 1,square_length x 2⟩
 · exact ⟨square_length x 0,normTail_length x⟩
 · exact ⟨abs_length x 1,abs_length x 2⟩
 · exact ⟨abs_length x 0,radiusTail_length x⟩
 · refine ⟨?_,radiusSum_length x⟩
   have hlen : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length ≤ width (encode x).length := by
    change 8 ≤ width (encode x).length
    unfold width
    omega
   simpa only [PaidVectorNormRadius.addInputLeft] using hlen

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

theorem source_budget_bound (P : Constants) (x : Vec) :
 PaidVectorNormRadius.budget x (fun _=>squareTime P (encode x).length)
  (fun _=>absTime P (encode x).length) (fun _=>addTime P (encode x).length) ≤ sourceSize P (encode x).length := by
 let n:=(encode x).length
 let W:=width n
 let U:=(1+W)^2
 have hnW:n ≤ W:=by unfold W width;omega
 have hx (i : Fin 3) : (RedundantGridTable.encode (x i)).length ≤ W :=
  (coordinate_length x i).trans hnW
 have hc (i : Fin 3) : PaidWordCopy.budget (RedundantGridTable.encode (x i)) ≤ 100*U :=
  (PaidWordCopy.budget_bound _).trans
   (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left (hx i) 1) 2))
 have hs (i : Fin 3) := raw_budget_mono (hx i) (le_refl (squareTime P n))
 have ha (i : Fin 3) := raw_budget_mono (hx i) (le_refl (absTime P n))
 have hsum : (∑i : Fin 3, (PaidWordCopy.budget (RedundantGridTable.encode (x i))+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x i)).length (squareTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x i)).length (absTime P n))) ≤
  3*(100*U+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (squareTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (absTime P n)) := by
  calc
   _ ≤ ∑_i : Fin 3,(100*U+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (squareTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (absTime P n)):=
    Finset.sum_le_sum (by intro i _;exact Nat.add_le_add (Nat.add_le_add (hc i) (hs i)) (ha i))
   _=_:=by simp
 have hb (i : Fin 5) :=binary_budget_bound
  (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i))
  (RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i)) (addTime P n) W
  (add_input_lengths x i).1 (add_input_lengths x i).2
 have hsumB : (∑i : Fin 5,PaidBinaryMachineCall.budget
  (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i))
  (RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i)) (addTime P n)) ≤
  5*(100*U+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (addTime P n)+1) := by
  calc
   _ ≤ ∑_i : Fin 5,(100*U+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (addTime P n)+1):=
    Finset.sum_le_sum (by intro i _;exact hb i)
   _=_:=by simp
 have hp : PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (norm x))
  (RedundantGridTable.encode (radius x)) [] [] ≤ 800*U := by
  have hl:=norm_length x
  have hr:=radius_length x
  change (RedundantGridTable.encode (norm x)).length ≤ W at hl
  change (RedundantGridTable.encode (radius x)).length ≤ W at hr
  have hsum:1+(RedundantGridTable.encode (norm x)).length+(RedundantGridTable.encode (radius x)).length ≤ 2*(1+W):=by omega
  have h2:=Nat.pow_le_pow_left hsum 2
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  change _ ≤ 800*(1+W)^2
  nlinarith only [h2]
 have hL:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length=8:=rfl
 have hU:1 ≤ U:=Nat.one_le_pow 2 _ (by omega)
 unfold PaidVectorNormRadius.budget sourceSize
 rw [hL]
 change 20000*(1+n)^2+
  (∑i : Fin 3,(PaidWordCopy.budget (RedundantGridTable.encode (x i))+
   Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x i)).length (squareTime P n)+
   Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (x i)).length (absTime P n)))+
  (∑i : Fin 5,PaidBinaryMachineCall.budget
   (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i))
   (RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i)) (addTime P n))+82+
  PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (norm x)) (RedundantGridTable.encode (radius x)) [] []+1 ≤
  20000*(1+n)^2+5000*U+3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (squareTime P n)+
  3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (absTime P n)+5*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (addTime P n)+8
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (hm:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 have hw:=width_mono hm
 have ha:=PaidFractionAbsolute.sizeBudget_mono P.sign hw
 unfold sizeBudget sourceSize squareTime absTime addTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- The same actual machine precedes every vector. The sole input is its
original twelve-field codec; no sign, square, sum, radius or child run is given. -/
theorem raw_output :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : Vec,Runs M (encode x) (output x)
  (coef*sizeBudget P (encode x).length) (coef*sizeBudget P (encode x).length) := by
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidFractionSquareRaw.raw_square
 obtain ⟨qA,CA,AA,A,hCA,hAA,hA⟩:=PaidFractionAbsolute.raw_abs
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidRedundantFractionAddition.raw_addition
 let P:Constants:=⟨CS,CA,AA,CD⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidVectorNormRadius.program S A D)
  PaidVectorNormRadius.rawSlot PaidVectorNormRadius.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro x
 let n:=(encode x).length
 let tS:=squareTime P n
 let tA:=absTime P n
 let tD:=addTime P n
 have hnW:n ≤ width n:=by unfold width;omega
 have hx (i : Fin 3) : (RedundantGridTable.encode (x i)).length ≤ width n :=
  (coordinate_length x i).trans hnW
 have hs (i : Fin 3) : Runs S (RedundantGridTable.encode (x i)) (RedundantGridTable.encode (square x i)) tS tS := by
  have hf:=Nat.mul_le_mul_left CS (Nat.pow_le_pow_left (Nat.add_le_add_left (hx i) 1) 3)
  exact runs_mono (hS (x i)) hf hf
 have ha (i : Fin 3) : Runs A (RedundantGridTable.encode (x i)) (RedundantGridTable.encode (absFrac (x i))) tA tA := by
  have hf:=Nat.mul_le_mul_left AA (PaidFractionAbsolute.sizeBudget_mono CA (hx i))
  exact runs_mono (hA (x i)) hf hf
 have hd (i : Fin 5) : Runs D
  (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i)++RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i))
  (RedundantGridTable.encode (PaidVectorNormRadius.addOutput x i)) tD tD := by
  obtain ⟨hl,hr⟩:=add_input_lengths x i
  change (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i)).length ≤ width n at hl
  change (RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i)).length ≤ width n at hr
  have hlen:(RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i)++RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i)).length ≤ 2*width n:=by
   simp only [List.length_append]
   omega
  have hf:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 6)
  exact runs_mono (hD (PaidVectorNormRadius.addInputLeft x i) (PaidVectorNormRadius.addInputRight x i)) hf hf
 obtain ⟨ticks,hr,hclock⟩:=PaidVectorNormRadius.source_exec S A D x (fun _=>tS) (fun _=>tS)
  (fun _=>tA) (fun _=>tA) (fun _=>tD) (fun _=>tD) hs ha hd
 have h:=hM (encode x) (output x) ticks default hr
 have hb:=source_budget_bound P x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidVectorNormRadius.program S A D) ticks
  (TM2.init PaidVectorNormRadius.rawSlot (encode x).reverse) ≤
  PaidVectorNormRadius.budget x (fun _=>tS) (fun _=>tA) (fun _=>tD) at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length x) 1) 2
 have hf:(1+(encode x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidVectorNormRadius.program S A D) ticks
  (TM2.init PaidVectorNormRadius.rawSlot (encode x).reverse)+(1+(output x).length)^2 ≤ sizeBudget P n:=by
  unfold sizeBudget
  dsimp only [n,tS,tA,tD] at hclock ⊢
  omega
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

/-- The values certified here belong to the exact representatives emitted by
the same raw run, rather than an independently chosen normalized pair. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : Vec,Runs M (encode x) (output x)
  (coef*sizeBudget P (encode x).length) (coef*sizeBudget P (encode x).length) ∧
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x)=RationalDirectionIntervals.rationalNormSq (values x) ∧
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x)=RationalFrameCoordinates.radius (values x) ∧
  0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x) ∧ 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x) ∧
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x)^2 := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_output
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro x
 refine ⟨hM x,norm_value x,radius_value x,radius_pos x,?_,norm_le_radius_sq x⟩
 rw [norm_value]
 unfold RationalDirectionIntervals.rationalNormSq
 positivity

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusResources
