import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Certificate
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalPellIndex
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireWord
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Reciprocal-accuracy semantics on an arbitrary physical wire. Quality
requires positive N; the producer itself remains total. The matrix, target
and normalized entangled state are semantic data, not machine certificates. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireCertificate
open FixedGateExecution LocalMacroCompiler
noncomputable abbrev phase := PellSelectedR05Certificate.phase

theorem reciprocal_pos (N : ℕ) (hN : 0<N) : 0<(1/(N:ℚ)) := by
 exact one_div_pos.mpr (by exact_mod_cast hN)
theorem reciprocal_le_one (N : ℕ) (hN : 0<N) : (1/(N:ℚ)) ≤ 1 := by
 have hpos : 0<(N:ℚ):=by exact_mod_cast hN
 have hone : 1 ≤ (N:ℚ):=by exact_mod_cast (show 1 ≤ N by omega)
 exact (div_le_iff₀ hpos).2 (by simpa using hone)

theorem precision_certificate (N : ℕ) (hN : 0<N)
 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det=1)
 (A : MatrixCodec.Matrix)
 (hA : PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PaidReciprocalPellIndex.index N))) :
 let k:=PaidReciprocalPellIndex.index N
 ‖phase k A‖=1 ∧ ‖oneWordMatrix (RedundantPellSelection.codes k A)-phase k A • U‖<1/(N:ℝ) ∧
 (RedundantPellSelection.codes k A).length<288*N := by
 have hA' : PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PellGateParameters.precisionIndex (1/(N:ℚ)))) := by
  simpa only [PaidReciprocalPellIndex.precisionIndex_eq] using hA
 have h:=PellSelectedR05Certificate.precision_certificate (1/(N:ℚ))
  (reciprocal_pos N hN) (reciprocal_le_one N hN) U hU hdet A hA'
 dsimp only at h ⊢
 rw [PaidReciprocalPellIndex.precisionIndex_eq] at h
 refine ⟨h.1,?_,?_⟩
 · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using h.2.1
 · have hq : ((RedundantPellSelection.codes (PaidReciprocalPellIndex.index N) A).length:ℚ)<288*(N:ℚ) := by
    simpa only [div_div_eq_mul_div,div_one] using h.2.2
   exact_mod_cast hq

theorem density_certificate {d : ℕ} (w : Fin d) (N : ℕ) (hN : 0<N)
 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det=1)
 (A : MatrixCodec.Matrix)
 (hA : PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PaidReciprocalPellIndex.index N)))
 (ψ : QState (Fin d → Fin 2)) (hψ : Normalized ψ) :
 let k:=PaidReciprocalPellIndex.index N
 (outerProduct (Run 1 (fixedCircuit (onWire w (RedundantPellSelection.codes k A))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm<2/(N:ℝ) := by
 have hA' : PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PellGateParameters.precisionIndex (1/(N:ℚ)))) := by
  simpa only [PaidReciprocalPellIndex.precisionIndex_eq] using hA
 have h:=PellGridTable.compile_wire_density w (1/(N:ℚ))
  (reciprocal_pos N hN) (reciprocal_le_one N hN) U hU hdet (RedundantPellSelection.valuesMatrix A) hA' ψ hψ
 dsimp only at h ⊢
 rw [PaidReciprocalPellIndex.precisionIndex_eq] at h
 simpa only [RedundantPellSelection.codes_eq,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
  mul_one_div] using h

/-- The same fixed actual producer, decoded word and wire execution. No
precision index, threshold, score, selected answer or machine run is supplied.
The phase witnesses projective quality only and is never a machine input. -/
theorem raw_certified_word :
 ∃ (states : ℕ) (P : PellReciprocalR05WireWord.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ),0<N →
 ∀ (U : Matrix (Fin 2) (Fin 2) ℂ),U ∈ Matrix.unitaryGroup (Fin 2) ℂ → U.det=1 →
 ∀ (A : MatrixCodec.Matrix),
 PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PaidReciprocalPellIndex.index N)) →
 ∀ (ψ : QState (Fin d → Fin 2)),Normalized ψ →
 let k:=PaidReciprocalPellIndex.index N
 let word:=onWire w (RedundantPellSelection.codes k A)
 Runs M (natBits w.val++(MatrixCodec.encode A++natBits N)) (FiniteAlgorithmContract.wordBits word)
  (coef*PellReciprocalR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits N)).length N)
  (coef*PellReciprocalR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits N)).length N) ∧
 FiniteAlgorithmContract.decodeWord d (FiniteAlgorithmContract.wordBits word)=some word ∧
 (‖phase k A‖=1 ∧ ‖oneWordMatrix (RedundantPellSelection.codes k A)-phase k A • U‖<1/(N:ℝ) ∧
  word.length<288*N) ∧
 (outerProduct (Run 1 (fixedCircuit word) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm<2/(N:ℝ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellReciprocalR05WireWord.raw_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w N hN U hU hdet A hA ψ hψ
 have hp:=precision_certificate N hN U hU hdet A hA
 have hcount : (onWire w (RedundantPellSelection.codes (PaidReciprocalPellIndex.index N) A)).length<288*N := by
  simpa only [onWire,List.length_map] using hp.2.2
 exact ⟨hM d w A N,FiniteAlgorithmContract.decodeWord_wordBits _,⟨hp.1,hp.2.1,hcount⟩,
  density_certificate w N hN U hU hdet A hA ψ hψ⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireCertificate
