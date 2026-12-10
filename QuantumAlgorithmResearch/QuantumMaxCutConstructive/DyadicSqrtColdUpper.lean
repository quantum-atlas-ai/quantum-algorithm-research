import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtUpper
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.ScaledSqrt.SqrtBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! An actual cold upper bracket from a count and the original fraction.
The output keeps the dyadic denominator instead of invoking host rational
normalization. Its interpreted value is the original executed upper endpoint. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdUpper
structure Constants where
 state : DyadicSqrtColdResources.Constants
 upper : ℕ

def input := DyadicSqrtColdResources.input
def stateWidth (n j : ℕ) := n+4*j+4
def sizeBudget (P : Constants) (n j : ℕ) := DyadicSqrtColdResources.sizeBudget P.state n j+
 PaidDyadicSqrtUpper.sizeBudget P.upper (stateWidth n j)+1

def endpoint (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :=
 PaidDyadicSqrtUpper.upperFrac (DyadicSqrtData.trajectory q j).1 (DyadicSqrtData.trajectory q j).2
  (DyadicSqrtData.trajectory_denominator_pos q j)

theorem endpoint_value (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j)=(rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).2.1 := by
 unfold endpoint
 rw [PaidDyadicSqrtUpper.upper_value]
 exact DyadicSqrtData.upper_eq q j

theorem endpoint_pos (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j) := by
 unfold endpoint
 rw [PaidDyadicSqrtUpper.upper_value]
 apply div_pos
 · positivity
 · exact_mod_cast DyadicSqrtData.trajectory_denominator_pos q j

theorem state_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j)).length ≤ stateWidth (input q j).length j := by
 have h:=DyadicSqrtData.encode_length q j
 unfold stateWidth input DyadicSqrtColdResources.input
 simp only [List.length_append]
 omega

/-- The fixed machine computes the original upper word without a supplied
state, endpoint, comparison flag, framing header or child run. -/
theorem raw_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (input q j)
  (PaidDyadicSqrtUpper.upperBits (DyadicSqrtData.trajectory q j).1 (DyadicSqrtData.trajectory q j).2)
  (coef*sizeBudget P (input q j).length j) (coef*sizeBudget P (input q j).length j) := by
 obtain ⟨qS,PS,CS,S,hCS,hS⟩:=DyadicSqrtColdResources.raw_state
 obtain ⟨qU,C,CU,U,hC,hCU,hU⟩:=PaidDyadicSqrtUpper.raw_upper
 let P:Constants:=⟨PS,C⟩
 let coef:=CS+CU+1
 refine ⟨(qS+1)+qU,P,coef,@composeMachine qS qU S U,by dsimp [coef];omega,?_⟩
 intro q j
 let n:=(input q j).length
 let T:=DyadicSqrtColdResources.sizeBudget PS n j
 let V:=PaidDyadicSqrtUpper.sizeBudget C (stateWidth n j)
 let D:=sizeBudget P n j
 have hs:=hS q j
 have hlen:=state_length q j
 have hfee:=Nat.mul_le_mul_left CU (PaidDyadicSqrtUpper.sizeBudget_mono C hlen)
 have hu:=runs_mono (hU q (DyadicSqrtData.trajectory q j).1 (DyadicSqrtData.trajectory q j).2) hfee hfee
 have ht:T ≤ D:=by dsimp [D,sizeBudget,P];omega
 have hv:V ≤ D:=by dsimp [D,sizeBudget,P];omega
 have hd:1 ≤ D:=by dsimp [D,sizeBudget];omega
 have htime:CS*T+CU*V+1 ≤ coef*D:=by
  calc
   _ ≤ CS*D+CU*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CS ht) (Nat.mul_le_mul_left CU hv)) hd
   _=coef*D:=by dsimp [coef];ring
 have hss:CS*T ≤ coef*D:=by omega
 have hus:CU*V ≤ coef*D:=by omega
 exact compose_runs S U _ _ _ _ _ _ _ _ _ hs hu htime hss hus

/-- The same machine writes a valid fraction codec whose value is exactly
that of the original rational bisection; no free `ofRat` conversion is used. -/
theorem raw_certified_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (input q j) (RedundantGridTable.encode (endpoint q j))
  (coef*sizeBudget P (input q j).length j) (coef*sizeBudget P (input q j).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j)=(rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).2.1 := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q j
 have h:=hM q j
 rw [PaidDyadicSqrtUpper.upperBits_eq_encode _ _ (DyadicSqrtData.trajectory_denominator_pos q j)] at h
 exact ⟨h,endpoint_value q j⟩

/-- Accuracy concerns the value written by the actual producer. Real square
root is used only in this semantic certificate, never by its finite control. -/
theorem endpoint_accuracy (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ)
 (hq0:0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (hq1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ 1) :
 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j) ≤ 1 ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j)^2 ∧
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ≤ 1/(2:ℝ)^j := by
 rw [endpoint_value]
 have h:=Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) 1 j (by norm_num) hq0 (by simpa using hq1)
 simp only [Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket,one_mul,mul_one,div_one] at h
 have hw:((rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).2.1:ℝ)-
  ((rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).1:ℝ)=1/(2:ℝ)^j:=by
  have hh:=congrArg (fun x : ℚ => (x : ℝ)) h.2.2.2.2.2.1
  push_cast at hh
  exact hh
 exact ⟨h.1.trans h.2.1,h.2.2.1,h.2.2.2.2.1,by linarith [h.2.2.2.2.2.2.2.2],
  by linarith [h.2.2.2.2.2.2.2.1]⟩

/-- The same actual output has unit-interval square-root accuracy. The
interval hypotheses certify quality and do not provide a run or endpoint. -/
theorem raw_unit_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ 1 →
 Runs M (input q j) (RedundantGridTable.encode (endpoint q j))
  (coef*sizeBudget P (input q j).length j) (coef*sizeBudget P (input q j).length j) ∧
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ≤ 1/(2:ℝ)^j := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_certified_upper
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q j hq0 hq1
 have h:=endpoint_accuracy q j hq0 hq1
 exact ⟨(hM q j).1,h.2.2.2.1,h.2.2.2.2⟩

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 unfold sizeBudget
 apply Nat.add_le_add_right
 apply Nat.add_le_add (DyadicSqrtColdResources.sizeBudget_mono P.state hm hi)
 apply PaidDyadicSqrtUpper.sizeBudget_mono P.upper
 unfold stateWidth
 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdUpper
