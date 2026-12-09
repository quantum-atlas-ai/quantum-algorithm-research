import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshCoefficient
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientBounds
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSubtraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Compute the original Pell modulus and modular coefficient from k alone.
Every arithmetic machine is selected internally; neither the pair, parity,
coefficient, prepared bank nor a child execution is an input premise. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientResources

theorem raw_coefficient :
 ∃ (states : ℕ) (P : PellMeshCoefficientBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k : ℕ,
 Runs M (natBits k) (natBits (PellGateParameters.denominator k)++natBits (PellMeshAddressRecurrence.coefficient k))
 (coef*PellMeshCoefficientBounds.sizeBudget P (PellGateParameters.denominator k))
 (coef*PellMeshCoefficientBounds.sizeBudget P (PellGateParameters.denominator k)) := by
 obtain ⟨qP,H,CP,Pair,hH,hCP,hPair⟩:=PaidPellParameters.raw_pair
 obtain ⟨qF,CF,First,hCF,hFirst⟩:=PaidNaturalPrefix.raw_prefix
 obtain ⟨qQ,CQ,Second,hCQ,hSecond⟩:=PaidNaturalPairSecond.raw_second_quadratic
 obtain ⟨qA,CA,Add,hCA,hAdd⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder
 obtain ⟨qS,CS,Sub,hCS,hSub⟩:=PaidNaturalSubtraction.raw_subtraction
 let P:PellMeshCoefficientBounds.Constants:=⟨H,CP,CF,CQ,CA,CS⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellMeshCoefficient.program Pair First Second Add Sub)
  PaidPellMeshCoefficient.rawSlot PaidPellMeshCoefficient.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k
 let p:=PellGateParameters.numerator k
 let q:=PellGateParameters.denominator k
 obtain ⟨hk,hpair,hp,hq,h2q,hc⟩:=PellMeshCoefficientBounds.component_widths k
 let tP:=PellMeshCoefficientBounds.pairTime P q
 let tF:=PellMeshCoefficientBounds.projectionTime CF q
 let tQ:=PellMeshCoefficientBounds.projectionTime CQ q
 let tA:=PellMeshCoefficientBounds.arithmeticTime CA q
 let tS:=PellMeshCoefficientBounds.arithmeticTime CS q
 have hPR:=runs_mono (hPair k) (PellMeshCoefficientBounds.pair_time_bound P k)
  (PellMeshCoefficientBounds.pair_time_bound P k)
 have hFR:=runs_mono (hFirst p (natBits q))
  (PellMeshCoefficientBounds.projection_time_bound CF q _ hpair)
  (PellMeshCoefficientBounds.projection_time_bound CF q _ hpair)
 have hQR:=runs_mono (hSecond p q)
  (PellMeshCoefficientBounds.projection_time_bound CQ q _ hpair)
  (PellMeshCoefficientBounds.projection_time_bound CQ q _ hpair)
 have hAR:=runs_mono (hAdd q q)
  (PellMeshCoefficientBounds.arithmetic_time_bound CA q _ _ hq hq)
  (PellMeshCoefficientBounds.arithmetic_time_bound CA q _ _ hq hq)
 have hSER:=runs_mono (hSub (2*q) p)
  (PellMeshCoefficientBounds.arithmetic_time_bound CS q _ _ h2q hp)
  (PellMeshCoefficientBounds.arithmetic_time_bound CS q _ _ h2q hp)
 have hSOR:=runs_mono (hSub p q)
  (PellMeshCoefficientBounds.arithmetic_time_bound CS q _ _ hp hq)
  (PellMeshCoefficientBounds.arithmetic_time_bound CS q _ _ hp hq)
 obtain ⟨ticks,hr,hclock⟩:=PaidPellMeshCoefficient.source_exec Pair First Second Add Sub k tP tF tQ tA tS tS
  hPR hFR hQR (by simpa only [two_mul] using hAR) hSER hSOR
 have h:=hM (natBits k) (PaidPellMeshCoefficient.output k) ticks default hr
 have hb:=PellMeshCoefficientBounds.sourceBudget_bound P k
 change PaidPellMeshCoefficient.budget k tP tF tQ tA tS tS ≤
  PellMeshCoefficientBounds.sourceSize P q at hb
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellMeshCoefficient.program Pair First Second Add Sub) ticks
  (TM2.init PaidPellMeshCoefficient.rawSlot (natBits k).reverse) ≤
  PaidPellMeshCoefficient.budget k tP tF tQ tA tS tS at hclock
 have hf:=Nat.mul_le_mul_left coef (PellMeshCoefficientBounds.compiler_fee_bound P k _ (hclock.trans hb))
 exact runs_mono h hf hf
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientResources
