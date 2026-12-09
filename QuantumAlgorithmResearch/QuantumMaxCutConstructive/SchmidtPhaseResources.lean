import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhasePrep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseFinish
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianProductResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual total Schmidt phase from a Gaussian or the original parameters.
The original zero case is handled by the actual fraction inverse, and every
intermediate word and both residual cleanups are charged. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtPhaseData

def prepWidth (n : ℕ) := 96*n+132
def phaseBudget (n : ℕ) := (1+n)^6+(1+prepWidth n)^6+1
structure Constants where
 wedge : SchmidtWedgeResources.Constants

def sizeBudget (P : Constants) (n : ℕ) :=
 SchmidtWedgeResources.sizeBudget P.wedge n+
 phaseBudget (SchmidtWedgeData.originalWidth n)+1

theorem prepWidth_mono {m n : ℕ} (h:m ≤ n) : prepWidth m ≤ prepWidth n := by
 unfold prepWidth
 omega

theorem phaseBudget_mono {m n : ℕ} (h:m ≤ n) : phaseBudget m ≤ phaseBudget n := by
 have hw:=prepWidth_mono h
 unfold phaseBudget
 gcongr

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 have hw:=SchmidtWedgeResources.sizeBudget_mono P.wedge h
 have hp:=phaseBudget_mono (SchmidtWedgeData.originalWidth_mono h)
 unfold sizeBudget
 omega

/-- The prep reads one actual Gaussian, executes the complete square and
addition, then pays for joining and cleaning every retained workspace. -/
theorem raw_prep :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z : RedundantCayley.Gaussian,Runs M (input z) (prepOutput z)
  (coef*(1+(input z).length)^6) (coef*(1+(input z).length)^6) := by
 obtain ⟨states,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler
  PaidSchmidtPhasePrep.program PaidSchmidtPhasePrep.inputSlot PaidSchmidtPhasePrep.outputSlot
 let D:=10100000000000000
 let R:=Fintype.card PaidSchmidtPhasePrep.Slot
 let H:=GaussianProductResources.rawCoefficient R D
 refine ⟨states,C*H,M,Nat.mul_pos hC (by dsimp only [H,GaussianProductResources.rawCoefficient];omega),?_⟩
 intro z
 have e:=PaidSchmidtPhasePrep.source_exec z
 have hr:=hM (input z) (prepOutput z) (PaidSchmidtPhasePrep.budget z)
  default (PaidSchmidtPhasePrep.finalState z) e (PaidSchmidtPhasePrep.output_correct z)
 have ho:(prepOutput z).length ≤ 160*(input z).length+200:=by
  have h:=prepOutput_length z
  unfold SchmidtPhaseData.prepWidth at h
  omega
 have hb:PaidSchmidtPhasePrep.budget z ≤ D*(1+(input z).length)^3:=PaidSchmidtPhasePrep.budget_cubic z
 have hf:=Nat.mul_le_mul_left C (GaussianProductResources.residual_budget_bound (K:=PaidSchmidtPhasePrep.Slot)
  (input z) (prepOutput z) (PaidSchmidtPhasePrep.budget z) D ho hb)
 have he:C*(H*(1+(input z).length)^6)=C*H*(1+(input z).length)^6:=by ring
 exact runs_mono hr (hf.trans_eq he) (hf.trans_eq he)

private theorem finish_output_length (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (GaussianCodec.encode (finishResult n m d)).length ≤ 160*(finishInput n m d).length+200 := by
 let L:=(finishInput n m d).length
 have hnm:=GaussianCodec.encode_bound (n,m)
 have hnmLen:(GaussianCodec.encode (n,m)).length ≤ L:=by
  dsimp only [L,finishInput]
  simp only [List.length_append]
  omega
 have hdLen:(RedundantGridTable.encode d).length ≤ L:=by
  dsimp only [L,finishInput]
  simp only [List.length_append]
  omega
 have hn:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound L n:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono hnm.1 hnmLen
 have hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound L m:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono hnm.2 hnmLen
 have hd:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound L d:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (ScaledDyadicSqrtData.codec_bound d) hdLen
 have h:=GaussianCodec.encode_length (finishResult_bound hn hm hd)
 omega

/-- The actual numerical inverse, copies, two multiplies and subtractions
are compiled with all retained source banks physically cleared. -/
theorem raw_finish :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (finishInput n m d) (GaussianCodec.encode (finishResult n m d))
  (coef*(1+(finishInput n m d).length)^6) (coef*(1+(finishInput n m d).length)^6) := by
 obtain ⟨states,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler
  PaidSchmidtPhaseFinish.program PaidSchmidtPhaseFinish.inputSlot PaidSchmidtPhaseFinish.outputSlot
 let D:=PaidSchmidtPhaseFinish.sourceCoefficient
 let R:=Fintype.card PaidSchmidtPhaseFinish.Slot
 let H:=GaussianProductResources.rawCoefficient R D
 refine ⟨states,C*H,M,Nat.mul_pos hC (by dsimp only [H,GaussianProductResources.rawCoefficient];omega),?_⟩
 intro n m d
 have e:=PaidSchmidtPhaseFinish.source_exec n m d
 have hr:=hM (finishInput n m d) (GaussianCodec.encode (finishResult n m d))
  (PaidSchmidtPhaseFinish.budget n m d) default (PaidSchmidtPhaseFinish.finalState n m d)
  e (PaidSchmidtPhaseFinish.output_correct n m d)
 have hf:=Nat.mul_le_mul_left C (GaussianProductResources.residual_budget_bound (K:=PaidSchmidtPhaseFinish.Slot)
  (finishInput n m d) (GaussianCodec.encode (finishResult n m d)) (PaidSchmidtPhaseFinish.budget n m d) D
  (finish_output_length n m d) (PaidSchmidtPhaseFinish.budget_cubic n m d))
 have he:C*(H*(1+(finishInput n m d).length)^6)=C*H*(1+(finishInput n m d).length)^6:=by ring
 exact runs_mono hr (hf.trans_eq he) (hf.trans_eq he)

/-- Both actual phases are selected before the Gaussian input; the inverse
inside the finish machine performs the total numerical-zero case. -/
theorem raw_phase :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z : RedundantCayley.Gaussian,Runs M (input z) (output z)
  (coef*phaseBudget (input z).length) (coef*phaseBudget (input z).length) := by
 obtain ⟨qP,CP,P,hCP,hP⟩:=raw_prep
 obtain ⟨qF,CF,F,hCF,hF⟩:=raw_finish
 let coef:=CP+CF+1
 refine ⟨(qP+1)+qF,coef,@composeMachine qP qF P F,by dsimp only [coef];omega,?_⟩
 intro z
 let n:=(input z).length
 let U:=(1+n)^6
 let V:=(1+prepWidth n)^6
 let B:=phaseBudget n
 have hp:Runs P (input z) (prepOutput z) (CP*U) (CP*U):=hP z
 have hl:(finishInput (RedundantCayley.square z).1 (RedundantCayley.square z).2 (denominator z)).length ≤ prepWidth n:=by
  rw [←prepOutput_eq_finishInput]
  exact prepOutput_length z
 have hfFee:=Nat.mul_le_mul_left CF (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 6)
 have hf:Runs F (prepOutput z) (output z) (CF*V) (CF*V):=by
  rw [prepOutput_eq_finishInput]
  exact runs_mono (hF (RedundantCayley.square z).1 (RedundantCayley.square z).2 (denominator z)) hfFee hfFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CP*U+CF*V+1 ≤ coef*B:=by
  calc
   _ ≤ CP*B+CF*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CP hu) (Nat.mul_le_mul_left CF hv)) hb
   _=coef*B:=by dsimp only [coef];ring
 have hsP:CP*U ≤ coef*B:=by omega
 have hsF:CF*V ≤ coef*B:=by omega
 exact compose_runs P F _ _ _ _ _ _ _ _ _ hp hf ht hsP hsF

/-- No wedge, norm, zero flag or machine execution is supplied: a single
fixed machine produces the original phase from the original fractions. -/
theorem raw_original_phase :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (originalOutput rho delta x y)
  (coef*sizeBudget P (originalInput rho delta x y).length)
  (coef*sizeBudget P (originalInput rho delta x y).length) := by
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=SchmidtWedgeResources.raw_wedge
 obtain ⟨qP,CP,P,hCP,hP⟩:=raw_phase
 let K:Constants:=⟨PW⟩
 let coef:=CW+CP+1
 refine ⟨(qW+1)+qP,K,coef,@composeMachine qW qP W P,by dsimp only [coef];omega,?_⟩
 intro rho delta x y
 let n:=(originalInput rho delta x y).length
 let U:=SchmidtWedgeResources.sizeBudget PW n
 let V:=phaseBudget (SchmidtWedgeData.originalWidth n)
 let B:=sizeBudget K n
 have hw:Runs W (originalInput rho delta x y) (SchmidtWedgeData.originalOutput rho delta x y) (CW*U) (CW*U):=
  hW rho delta x y
 have hl:(input (SchmidtWedgeData.originalWedge rho delta x y)).length ≤ SchmidtWedgeData.originalWidth n:=
  SchmidtWedgeData.original_output_length rho delta x y
 have hpFee:=Nat.mul_le_mul_left CP (phaseBudget_mono hl)
 have hp:Runs P (SchmidtWedgeData.originalOutput rho delta x y) (originalOutput rho delta x y) (CP*V) (CP*V):=
  runs_mono (hP (SchmidtWedgeData.originalWedge rho delta x y)) hpFee hpFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CW*U+CP*V+1 ≤ coef*B:=by
  calc
   _ ≤ CW*B+CP*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CW hu) (Nat.mul_le_mul_left CP hv)) hb
   _=coef*B:=by dsimp only [coef];ring
 have hsW:CW*U ≤ coef*B:=by omega
 have hsP:CP*V ≤ coef*B:=by omega
 exact compose_runs W P _ _ _ _ _ _ _ _ _ hw hp ht hsW hsP

/-- The exact same original-input run carries the original total phase,
its unit norm and its original conditional phase approximation. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (originalOutput rho delta x y)
  (coef*sizeBudget P (originalInput rho delta x y).length)
  (coef*sizeBudget P (originalInput rho delta x y).length) ∧
 RedundantCayley.values (originalPhase rho delta x y)=RationalSchmidtCoordinates.phaseData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) ∧
 ‖gaussianRatComplex (RedundantCayley.values (originalPhase rho delta x y))‖=1 ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1 →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  ‖gaussianRatComplex (RedundantCayley.values (originalPhase rho delta x y))-
   RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)‖ ≤
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/8) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_original_phase
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 exact ⟨hM rho delta x y,originalPhase_values rho delta x y,
  phaseResult_norm (SchmidtWedgeData.originalWedge rho delta x y),
  originalPhase_error rho delta x y⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseResources
