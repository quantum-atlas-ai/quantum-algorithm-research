import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrecision
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailCost
import QuantumAlgorithmResearch.DenseHistory.PauliClockSignalExpectation
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryPrefixLift
import QuantumAlgorithmResearch.DenseHistory.FilteredHamiltonian
import Qatlib.Concepts.WalkSearch.Spectral.SzegedySpectral
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.HhlAlgorithms.GridExactHHL
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Paid preparation and computational readout of the same finite Majorana array.
The actual word first runs the supplied Pprep on data/purifier and then the
actual finite measurement word on the first n data wires. The physical input
is the complete zero seed. No work register or purification existence oracle
is added. The density is precisely rhoPrep of this Pprep, including arbitrary
data/purifier entanglement.

The signed physical Born mean, multiplied by the generated rational upper
normalization, approximates the expectation of the supplied finite array's
observable to eps/8. This is not yet a claim about an ODE integral, sampling,
AE, fixed-alphabet synthesis of arbitrary rotations, or classical bit cost.
The physical consumer requires n>0; the original empty-chain TI branch is
separate. All literal identity payloads remain charged.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPreparedReadout

open Matrix Qatlib TaylorFiniteInstructions FiniteKnownControlWord
open PauliClockSignalExpectation BoundaryMajoranaLinear
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

def dataInstructions {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (e : ℕ) : List (Instruction (n+e)) :=
  TaylorPrefixLift.prefixWord e (BoundaryMajoranaPrecision.measurementInstructions x eps hn)

def instructions {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    List (Instruction (n+e)) := Pprep++dataInstructions x eps hn e

def readoutWire (n e : ℕ) (hn : 0<n) : Fin (n+e) := Fin.castAdd e ⟨0,hn⟩

def event (n e : ℕ) (hn : 0<n) (c : Bool) : Finset (Reg (n+e)) :=
  Finset.univ.filter (fun z => z (readoutWire n e hn)=c)

noncomputable def output {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) : QState (Reg (n+e)) :=
  matrix (instructions x eps hn Pprep)*ᵥKet (ZeroStr (n+e))

noncomputable def probability {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) (c : Bool) : ℝ :=
  MeasureProb (output x eps hn Pprep) (event n e hn c)

noncomputable def mean {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) : ℝ :=
  probability x eps hn Pprep false-probability x eps hn Pprep true

noncomputable def scaledMean {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) : ℝ :=
  (BoundaryMajoranaPrecision.upper x.v eps:ℝ)*mean x eps hn Pprep

noncomputable def targetMean {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (Pprep : List (Instruction (n+e))) : ℝ :=
  (Matrix.trace (rhoPrep Pprep*observable (BoundaryMajoranaArrayNorm.arrayCoefficients x))).re

theorem dataInstructions_legal {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (e : ℕ) :
    reflectionLegal ((dataInstructions x eps hn e).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources e _
    (BoundaryMajoranaPrecision.measurementInstructions_legal x eps hn)).1

theorem instructions_legal {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x eps hn Pprep).map interpret) := by
  rw [instructions,List.map_append,reflectionLegal_append]
  exact ⟨hP,dataInstructions_legal x eps hn e⟩

theorem output_execution {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    Run 1 (reflectionCompile ((instructions x eps hn Pprep).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (n+e)))=output x eps hn Pprep := by
  rw [run_reflectionCompile]
  rfl

theorem output_normalized {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) : Normalized (output x eps hn Pprep) :=
  normalized_applyGate (reflectionProgramMatrix_unitary _ (instructions_legal x eps hn Pprep hP))
    (normalized_ket _)

theorem dataInstructions_matrix {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (e : ℕ) :
    matrix (dataInstructions x eps hn e)=TaylorQueryPrefixLift.matrixLift n e
      (matrix (BoundaryMajoranaPrecision.measurementInstructions x eps hn)) :=
  TaylorPrefixLift.prefixWord_matrix e _
    (BoundaryMajoranaPrecision.measurementInstructions_legal x eps hn)

theorem output_eq {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    output x eps hn Pprep=matrix (dataInstructions x eps hn e)*ᵥ
      PaidClockPurifierPreparation.localState Pprep := by
  rw [output,instructions,matrix_append,← Matrix.mulVec_mulVec]
  rfl

private theorem single_z_diagonal {N : ℕ} (t : Fin N) :
    FilteredEvolution.PauliChain.single N .Z t.val=
      Matrix.diagonal (fun z : Reg N => if z t then (-1:ℂ) else 1) := by
  ext z w
  have hh := congrFun (PauliSparseSemantics.single_basis N .Z t w) z
  change (FilteredEvolution.PauliChain.single N .Z t.val*ᵥKet w) z=_ at hh
  simp only [mulVec_ket_apply,FinitePauliCentral.pauliPhase,
    FinitePauliCentral.pauliBit,Function.update_eq_self,Pi.smul_apply,smul_eq_mul] at hh
  by_cases hz : z=w
  · subst w
    simpa [Matrix.diagonal_apply,Qatlib.Foundations.PureStateMath.Ket] using hh
  · simpa [Matrix.diagonal_apply,Qatlib.Foundations.PureStateMath.Ket,hz] using hh

private theorem diagonal_signed_mean {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : QState I) (f : I → Bool) :
    (Inner ψ (Matrix.diagonal (fun z => if f z then (-1:ℂ) else 1)*ᵥψ)).re=
      MeasureProb ψ (Finset.univ.filter (fun z => f z=false))-
        MeasureProb ψ (Finset.univ.filter (fun z => f z=true)) := by
  have hn (z : ℂ) : (star z*z).re=‖z‖^2 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp only [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Matrix.mulVec_diagonal,Pi.star_apply,Complex.re_sum,
    MeasureProb,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  cases f z
  · change (star (ψ z)*(1*ψ z)).re=‖ψ z‖^2-0
    rw [one_mul,hn,sub_zero]
  · change (star (ψ z)*(-1*ψ z)).re=0-‖ψ z‖^2
    rw [neg_one_mul,mul_neg,Complex.neg_re,hn,zero_sub]

private theorem physical_z_lift (n e : ℕ) (hn : 0<n) :
    Matrix.diagonal (fun z : Reg (n+e) => if z (readoutWire n e hn) then (-1:ℂ) else 1)=
      TaylorQueryPrefixLift.matrixLift n e (FilteredEvolution.PauliChain.single n .Z 0) := by
  have hs := single_z_diagonal (⟨0,hn⟩ : Fin n)
  change FilteredEvolution.PauliChain.single n .Z 0=_ at hs
  rw [hs]
  ext z w
  change (Matrix.diagonal (fun z : Reg (n+e) =>
      if z (readoutWire n e hn) then (-1:ℂ) else 1)) z w=
    TensorGate (Matrix.diagonal (fun d : Reg n => if d ⟨0,hn⟩ then (-1:ℂ) else 1))
      (1 : Matrix (Reg e) (Reg e) ℂ)
      (((regAppendEquiv n e) z).1,((regAppendEquiv n e) z).2)
      (((regAppendEquiv n e) w).1,((regAppendEquiv n e) w).2)
  simp only [TensorGate,Matrix.kronecker_apply,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases hd : ((regAppendEquiv n e) z).1=((regAppendEquiv n e) w).1 <;>
    by_cases hr : ((regAppendEquiv n e) z).2=((regAppendEquiv n e) w).2
  · have hzw : z=w := (regAppendEquiv n e).injective (Prod.ext hd hr)
    subst w
    simp only [ite_true,mul_one]
    rfl
  · have hzw : z≠w := fun h => hr (congrArg (fun t => ((regAppendEquiv n e) t).2) h)
    simp only [if_neg hzw,if_pos hd,if_neg hr,mul_zero]
  · have hzw : z≠w := fun h => hd (congrArg (fun t => ((regAppendEquiv n e) t).1) h)
    simp only [if_neg hzw,if_neg hd,zero_mul]
  · have hzw : z≠w := fun h => hd (congrArg (fun t => ((regAppendEquiv n e) t).1) h)
    simp only [if_neg hzw,if_neg hd,zero_mul]

/-- Full joint-state expectation of an arbitrary data operator, with the
purifier summed rather than averaged. No normalization is needed here. -/
theorem prepared_lift_expectation {n e : ℕ} (Pprep : List (Instruction (n+e)))
    (K : Matrix (Reg n) (Reg n) ℂ) :
    Inner (PaidClockPurifierPreparation.localState Pprep)
      (TaylorQueryPrefixLift.matrixLift n e K*ᵥPaidClockPurifierPreparation.localState Pprep)=
      Matrix.trace (rhoPrep Pprep*K) := by
  let ψ := PaidClockPurifierPreparation.localState Pprep
  have hact (d : Reg n) (r : Reg e) :
      (TaylorQueryPrefixLift.matrixLift n e K*ᵥψ) ((regAppendEquiv n e).symm (d,r))=
        (K*ᵥdataSlice Pprep r) d := by
    change (∑ y : Reg (n+e), TaylorQueryPrefixLift.matrixLift n e K
      ((regAppendEquiv n e).symm (d,r)) y*ψ y)=_
    rw [← (regAppendEquiv n e).symm.sum_comp (fun y =>
      TaylorQueryPrefixLift.matrixLift n e K ((regAppendEquiv n e).symm (d,r)) y*ψ y)]
    simp only [TaylorQueryPrefixLift.matrixLift,relabelGate,Matrix.reindex_apply,
      Equiv.symm_symm,TensorGate,Fintype.sum_prod_type]
    simp [Matrix.one_apply,mul_ite,ite_mul,Matrix.mulVec,dotProduct,dataSlice,envDataState_apply,ψ]
  change (∑ y : Reg (n+e), star (ψ y)*
    (TaylorQueryPrefixLift.matrixLift n e K*ᵥψ) y)=_
  rw [← (regAppendEquiv n e).symm.sum_comp (fun y => star (ψ y)*
    (TaylorQueryPrefixLift.matrixLift n e K*ᵥψ) y)]
  simp only [Fintype.sum_prod_type,hact]
  rw [Finset.sum_comm,rhoPrep_expectation]
  apply Finset.sum_congr rfl
  intro r _
  rfl

private theorem lift_z_expectation {n e : ℕ} (hn : 0<n)
    (Pprep : List (Instruction (n+e))) (M : Matrix (Reg n) (Reg n) ℂ) :
    (Inner (TaylorQueryPrefixLift.matrixLift n e M*ᵥ
      PaidClockPurifierPreparation.localState Pprep)
      (Matrix.diagonal (fun z : Reg (n+e) =>
        if z (readoutWire n e hn) then (-1:ℂ) else 1)*ᵥ
        (TaylorQueryPrefixLift.matrixLift n e M*ᵥ
          PaidClockPurifierPreparation.localState Pprep))).re=
      (Matrix.trace (rhoPrep Pprep*(Mᴴ*FilteredEvolution.PauliChain.single n .Z 0*M))).re := by
  let U := TaylorQueryPrefixLift.matrixLift n e M
  let Z := Matrix.diagonal (fun z : Reg (n+e) =>
    if z (readoutWire n e hn) then (-1:ℂ) else 1)
  have hpull : Uᴴ*Z*U=TaylorQueryPrefixLift.matrixLift n e
      (Mᴴ*FilteredEvolution.PauliChain.single n .Z 0*M) := by
    dsimp only [U,Z]
    rw [physical_z_lift,TaylorQueryPrefixLift.matrixLift_mul,
      TaylorQueryPrefixLift.matrixLift_mul,TaylorQueryPrefixLift.matrixLift_adjoint]
  calc
    _ = (Inner (PaidClockPurifierPreparation.localState Pprep)
        ((Uᴴ*Z*U)*ᵥPaidClockPurifierPreparation.localState Pprep)).re := by
      rw [inner_mulVec_left_rect]
      simp only [← Matrix.mulVec_mulVec]
      rfl
    _ = _ := by rw [hpull,prepared_lift_expectation]

/-- Exact physical wire-zero Born difference of this actual emitted word.
There is no supplied state, expectation law, or output reset hypothesis. -/
theorem mean_eq_trace {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    mean x eps hn Pprep=
      (Matrix.trace (rhoPrep Pprep*
        ((matrix (BoundaryMajoranaPrecision.measurementInstructions x eps hn))ᴴ*
          FilteredEvolution.PauliChain.single n .Z 0*
          matrix (BoundaryMajoranaPrecision.measurementInstructions x eps hn)))).re := by
  have hm : mean x eps hn Pprep=
      (Inner (output x eps hn Pprep)
        (Matrix.diagonal (fun z : Reg (n+e) =>
          if z (readoutWire n e hn) then (-1:ℂ) else 1)*ᵥoutput x eps hn Pprep)).re :=
    (diagonal_signed_mean (output x eps hn Pprep)
      (fun z : Reg (n+e) => z (readoutWire n e hn))).symm
  rw [hm]
  simpa only [output_eq,dataInstructions_matrix] using
    lift_z_expectation hn Pprep
      (matrix (BoundaryMajoranaPrecision.measurementInstructions x eps hn))

theorem probability_sum {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    probability x eps hn Pprep false+probability x eps hn Pprep true=1 := by
  calc
    _ = ∑ z, BornProb (output x eps hn Pprep) z := by
      simp only [probability,event,MeasureProb,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      cases z (readoutWire n e hn) <;> simp
    _ = 1 := bornProb_sum_eq_one (output_normalized x eps hn Pprep hP)

theorem probability_false {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    probability x eps hn Pprep false=(1+mean x eps hn Pprep)/2 := by
  have hh := probability_sum x eps hn Pprep hP
  unfold mean
  linarith

/-- Dimension-free density sensitivity is applied to the same actual Pprep
marginal and the same actual finite measurement word. -/
theorem scaledMean_error {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (heps : 0<eps) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    |scaledMean x eps hn Pprep-targetMean x Pprep|≤(eps:ℝ)/8 := by
  let A := observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)
  let B := (matrix (BoundaryMajoranaPrecision.measurementInstructions x eps hn))ᴴ*
    FilteredEvolution.PauliChain.single n .Z 0*
    matrix (BoundaryMajoranaPrecision.measurementInstructions x eps hn)
  let lam : ℝ := (BoundaryMajoranaPrecision.upper x.v eps:ℝ)
  have hread := FilteredEvolution.density_readout_error A (lam • B) (rhoPrep Pprep)
    (rhoPrep_positive Pprep) (rhoPrep_trace Pprep hP)
  have hs : (Matrix.trace ((lam • B)*rhoPrep Pprep)).re=
      lam*(Matrix.trace (rhoPrep Pprep*B)).re := by
    rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_mul_comm]
    simp
  rw [hs,Matrix.trace_mul_comm A (rhoPrep Pprep)] at hread
  have hop := BoundaryMajoranaPrecision.measurementInstructions_error x eps heps hn
  have hh := hread.trans hop
  rw [abs_sub_comm] at hh
  simpa only [scaledMean,targetMean,mean_eq_trace,A,B,lam] using hh

theorem instructions_length {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    (instructions x eps hn Pprep).length=Pprep.length+(14*n-2) := by
  rw [instructions,List.length_append,dataInstructions,TaylorPrefixLift.prefixWord_length]
  exact congrArg (fun L => Pprep.length+L)
    (BoundaryMajoranaTailCost.measurementWord_length_exact x
      (BoundaryMajoranaPrecision.planeBits x.v eps) hn)

theorem resources {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x eps hn Pprep).map interpret) ∧
      QueryCount (reflectionCompile ((instructions x eps hn Pprep).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x eps hn Pprep).map interpret))=
        Pprep.length+(14*n-2) ∧
      reflectionLegal ((wordAdjoint (instructions x eps hn Pprep)).map interpret) ∧
      (wordAdjoint (instructions x eps hn Pprep)).length=Pprep.length+(14*n-2) ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x eps hn Pprep)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x eps hn Pprep)).map interpret))=
        Pprep.length+(14*n-2) := by
  refine ⟨instructions_legal x eps hn Pprep hP,queryCount_reflectionCompile _,?_,?_,?_,
    queryCount_reflectionCompile _,?_⟩
  · rw [gateCount_reflectionCompile,List.length_map,instructions_length]
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal x eps hn Pprep hP)
  · rw [wordAdjoint_length,instructions_length]
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length,instructions_length]

theorem inverse_matrix {n e : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (instructions x eps hn Pprep))=(matrix (instructions x eps hn Pprep))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal x eps hn Pprep hP)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPreparedReadout
