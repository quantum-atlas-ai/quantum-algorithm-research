import QuantumAlgorithmResearch.DenseHistory.PaidClockPurifierPreparation
import QuantumAlgorithmResearch.DenseHistory.PauliClockWeightedSignal
import Qatlib.Concepts.OperatorAccess.EncodedAccess
import Qatlib.Concepts.InstrumentCore.PovmBridge.MeasurementNetwork
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Exact expectations of the actual logical prepared state and the actual
weighted original-cut comparison target. The density below is the data
marginal of the actual finite Pprep output, read in env/data coordinates.
It is never supplied as a second, unrelated input density.

All sums and sector matrices in this module are proof specifications. No
constructor enumerates clock labels or manufactures a purification word.
Environment branches retain their actual unnormalized amplitudes. The only
clock factor is the Born weight 1/card(Reg(2q)); no data or purifier dimension
is divided out. This module neither changes the actual preparation/evolution
words nor proves threshold clipping, quadrature, filter tails or locality.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockSignalExpectation

open Matrix Qatlib TaylorFiniteInstructions
open PaidClockPurifierPreparation DyadicClockPulses
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-- Frozen purifiedDensity uses env first and data second. This is solely a
reader for the actual prepared amplitudes, not an executed SWAP or free P. -/
def envDataEquiv (n e : ℕ) : Reg (n+e) ≃ Reg e × Reg n :=
  (regAppendEquiv n e).trans (Equiv.prodComm (Reg n) (Reg e))

noncomputable def envDataState {n e : ℕ} (Pprep : List (Instruction (n+e))) :
    Qatlib.Foundations.PureStateMath.QState (Reg e × Reg n) := relabelState (envDataEquiv n e) (localState Pprep)

theorem envDataState_apply {n e : ℕ} (Pprep : List (Instruction (n+e)))
    (r : Reg e) (d : Reg n) :
    envDataState Pprep (r,d)=localState Pprep ((regAppendEquiv n e).symm (d,r)) := rfl

noncomputable def dataSlice {n e : ℕ} (Pprep : List (Instruction (n+e))) (r : Reg e) :
    Qatlib.Foundations.PureStateMath.QState (Reg n) := fun d => envDataState Pprep (r,d)

noncomputable def rhoPrep {n e : ℕ} (Pprep : List (Instruction (n+e))) :
    Matrix (Reg n) (Reg n) ℂ := Qatlib.Concepts.OperatorAccess.EncodedAccess.purifiedDensity (envDataState Pprep)

theorem rhoPrep_entry {n e : ℕ} (Pprep : List (Instruction (n+e))) (i j : Reg n) :
    rhoPrep Pprep i j=∑ r : Reg e, dataSlice Pprep r i * star (dataSlice Pprep r j) := rfl

theorem rhoPrep_positive {n e : ℕ} (Pprep : List (Instruction (n+e))) :
    (rhoPrep Pprep).PosSemidef := Qatlib.Concepts.OperatorAccess.EncodedAccess.purifiedDensity_posSemidef _

theorem rhoPrep_trace {n e : ℕ} (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) : Matrix.trace (rhoPrep Pprep)=1 := by
  have hn : Qatlib.Foundations.PureStateMath.Normalized (envDataState Pprep) :=
    normalized_relabelState _ (PaidKnownHadamard.preparedState_normalized Pprep (ZeroStr (n+e)) hP)
  change (∑ x : Reg e × Reg n, ‖envDataState Pprep x‖^2)=1 at hn
  rw [rhoPrep,Qatlib.Concepts.OperatorAccess.EncodedAccess.purifiedDensity_trace,hn]
  norm_num

/-- Unnormalized environment branches are summed exactly, with no average
over the environment and no extra data normalization factor. -/
theorem rhoPrep_expectation {n e : ℕ} (Pprep : List (Instruction (n+e)))
    (K : Matrix (Reg n) (Reg n) ℂ) :
    Matrix.trace (rhoPrep Pprep*K)=
      ∑ r : Reg e, Qatlib.Foundations.PureStateMath.Inner (dataSlice Pprep r) (K*ᵥdataSlice Pprep r) := by
  rw [Matrix.trace_mul_comm,rhoPrep,Qatlib.Concepts.OperatorAccess.EncodedAccess.purifiedDensity_sum,Matrix.mul_sum,Matrix.trace_sum]
  simp only [Qatlib.Concepts.InstrumentCore.PovmBridge.trace_mul_outerProduct]
  rfl

private theorem logicalState_slice {n e : ℕ} (q : ℕ) (Pprep : List (Instruction (n+e)))
    (d : Reg n) (z : Reg (2*q)) (r : Reg e) :
    logicalState q Pprep ((d,z),r)=dataSlice Pprep r d * Uniform (Reg (2*q)) z := rfl

private theorem uniform_mass (q : ℕ) (z : Reg (2*q)) :
    star (Uniform (Reg (2*q)) z) * Uniform (Reg (2*q)) z=
      (((Fintype.card (Reg (2*q)) : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hb : ‖Uniform (Reg (2*q)) z‖^2=(Fintype.card (Reg (2*q)) : ℝ)⁻¹ :=
    bornProb_uniform z
  calc
    _ = (Complex.normSq (Uniform (Reg (2*q)) z) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self,Complex.star_def]
    _ = ((‖Uniform (Reg (2*q)) z‖^2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
    _ = _ := congrArg Complex.ofReal hb

/-- Complete action on the logical state, including arbitrary data/env
entanglement. Clock and environment Kronecker deltas are each used once. -/
private theorem sector_tensor_action {n e : ℕ} (q : ℕ)
    (Pprep : List (Instruction (n+e))) (K : Reg (2*q) → Matrix (Reg n) (Reg n) ℂ)
    (d : Reg n) (z : Reg (2*q)) (r : Reg e) :
    (TensorGate (DyadicClockPulseFlow.sector K) (1 : Matrix (Reg e) (Reg e) ℂ)*ᵥ
        logicalState q Pprep) ((d,z),r)=
      (K z*ᵥdataSlice Pprep r) d * Uniform (Reg (2*q)) z := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,TensorGate,
    Matrix.kronecker_apply,Matrix.one_apply,DyadicClockPulseFlow.sector_entry,logicalState_slice]
  simp [mul_ite,ite_mul,Finset.sum_mul,mul_assoc]

/-- Generic complex expectation identity. It does not require a normalized
branch or a supplied density law; rhoPrep is defined from this same Pprep. -/
theorem uniform_sector_expectation {n e : ℕ} (q : ℕ)
    (Pprep : List (Instruction (n+e))) (K : Reg (2*q) → Matrix (Reg n) (Reg n) ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (logicalState q Pprep)
      (TensorGate (DyadicClockPulseFlow.sector K) (1 : Matrix (Reg e) (Reg e) ℂ)*ᵥ
        logicalState q Pprep)=
      ((((Fintype.card (Reg (2*q)) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ z : Reg (2*q), Matrix.trace (rhoPrep Pprep*K z)) := by
  let c : ℂ := (((Fintype.card (Reg (2*q)) : ℝ)⁻¹ : ℝ) : ℂ)
  have ht (d : Reg n) (z : Reg (2*q)) (r : Reg e) :
      star (logicalState q Pprep ((d,z),r)) *
        (TensorGate (DyadicClockPulseFlow.sector K) (1 : Matrix (Reg e) (Reg e) ℂ)*ᵥ
          logicalState q Pprep) ((d,z),r)=
        c*(star (dataSlice Pprep r d)*(K z*ᵥdataSlice Pprep r) d) := by
    rw [logicalState_slice,sector_tensor_action]
    simp only [star_mul]
    calc
      _ = (star (Uniform (Reg (2*q)) z)*Uniform (Reg (2*q)) z)*
          (star (dataSlice Pprep r d)*(K z*ᵥdataSlice Pprep r) d) := by ring
      _ = _ := by rw [uniform_mass]
  unfold Qatlib.Foundations.PureStateMath.Inner
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type]
  simp_rw [ht]
  calc
    _ = c * ∑ d : Reg n, ∑ z : Reg (2*q), ∑ r : Reg e,
        star (dataSlice Pprep r d)*(K z*ᵥdataSlice Pprep r) d := by
      simp only [Finset.mul_sum]
    _ = c * ∑ z : Reg (2*q), ∑ r : Reg e, ∑ d : Reg n,
        star (dataSlice Pprep r d)*(K z*ᵥdataSlice Pprep r) d := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      change (∑ r : Reg e, Qatlib.Foundations.PureStateMath.Inner (dataSlice Pprep r) (K z*ᵥdataSlice Pprep r))=_
      exact (rhoPrep_expectation Pprep (K z)).symm

/-- The actual raw-bit active time of this finite table. -/
noncomputable def activeTime {q : ℕ} (ps : List (Pulse q)) (z : Reg (2*q)) : ℝ :=
  (DyadicClockPulses.activeTime ps (DyadicClockPulseFlow.clockRead q z).1
    (DyadicClockPulseFlow.clockRead q z).2 : ℝ)

noncomputable def evolvedY (n R : ℕ) (h J : ℕ → ℚ) (t : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) t)ᴴ * PaidLocalY.localTarget n *
    hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) t

/-- The adjoint is the positive-time exponential for this actual original
Hermitian cut. No caller Hermiticity or replacement Hamiltonian is supplied. -/
theorem evolvedY_exponentials (n R : ℕ) (h J : ℕ → ℚ) (t : ℝ) :
    evolvedY n R h J t=
      NormedSpace.exp ((Complex.I*(t : ℂ)) • PauliSourceBudget.originalCut n R h J) *
        PaidLocalY.localTarget n *
      NormedSpace.exp ((-Complex.I*(t : ℂ)) • PauliSourceBudget.originalCut n R h J) := by
  have hc : (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) t)ᴴ=
      NormedSpace.exp ((Complex.I*(t : ℂ)) • PauliSourceBudget.originalCut n R h J) := by
    unfold hamiltonianEvolution
    rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,
      (PauliFiniteInputEvolution.originalCut_hermitian n R h J).eq]
    congr 2
    simp [RCLike.star_def]
  calc
    evolvedY n R h J t=
        NormedSpace.exp ((Complex.I*(t : ℂ)) • PauliSourceBudget.originalCut n R h J) *
          PaidLocalY.localTarget n *
          hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) t := by
      unfold evolvedY
      rw [hc]
    _ = _ := rfl

noncomputable def actualWeight (q m d bw : ℕ) (primitive : Bool) (z : Reg (2*q)) : ℝ :=
  FilteredEvolution.Clock.thresholdActualWeight q m d bw primitive
    (ClockCoefficientSharedFrame.firstClock q z)

private theorem sector_adjoint {n q : ℕ} (K : Reg (2*q) → Matrix (Reg n) (Reg n) ℂ) :
    (DyadicClockPulseFlow.sector K)ᴴ=DyadicClockPulseFlow.sector (fun z => (K z)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.conjTranspose_apply,DyadicClockPulseFlow.sector_entry]
  by_cases hab : a=b
  · subst b; simp
  · simp [hab,Ne.symm hab]

private theorem sector_constant {n q : ℕ} (K : Matrix (Reg n) (Reg n) ℂ) :
    TensorGate K (1 : Matrix (Reg (2*q)) (Reg (2*q)) ℂ)=
      DyadicClockPulseFlow.sector (q:=q) (fun _ => K) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [TensorGate,Matrix.kronecker_apply,Matrix.one_apply,DyadicClockPulseFlow.sector_entry]
  by_cases hab : a=b <;> simp [hab]

private theorem weight_sector (n q m d bw : ℕ) (primitive : Bool) :
    PauliClockWeightedSignal.weight n q m d bw primitive=
      DyadicClockPulseFlow.sector (fun z =>
        (actualWeight q m d bw primitive z : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab : a=b
  · subst b
    simp [PauliClockWeightedSignal.weight,actualWeight,TensorGate,
      Matrix.one_apply,DyadicClockPulseFlow.sector_entry,Matrix.smul_apply,mul_comm]
  · simp [PauliClockWeightedSignal.weight,TensorGate,
      Matrix.one_apply,DyadicClockPulseFlow.sector_entry,hab]

private theorem evolution_sector (n R q : ℕ) (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    DyadicPauliClockEvolution.target n R q h J ps=
      DyadicClockPulseFlow.sector (fun z =>
        hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (activeTime ps z)) := by
  simpa only [DyadicClockPulseFlow.clockEvolution,activeTime] using
    DyadicPauliClockEvolution.target_activeTime n R q h J ps

/-- Exact sector decomposition of the same weighted comparison target as the
actual circuit. The primitive negative factor is already inside actualWeight. -/
theorem weighted_target_sector (n R q m d bw : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (primitive : Bool) :
    PauliClockWeightedSignal.target n R q m d bw h J ps primitive=
      DyadicClockPulseFlow.sector (fun z =>
        (actualWeight q m d bw primitive z : ℂ) • evolvedY n R h J (activeTime ps z)) := by
  simp only [PauliClockWeightedSignal.target,weight_sector,PauliClockObservableSandwich.target,
    evolution_sector,sector_adjoint,PaidLocalY.target,sector_constant,DyadicClockPulseFlow.sector_mul]
  congr 1
  funext z
  simp only [evolvedY,Matrix.smul_mul,Matrix.one_mul]

/-- Actual Pprep marginal, actual clipped weights, same originalCut, and the
true active times of any finite pulse table. No other rho is an input. -/
theorem weighted_expectation {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (ps : List (Pulse q)) (primitive : Bool) :
    Qatlib.Foundations.PureStateMath.Inner (logicalState q Pprep)
      (TensorGate (PauliClockWeightedSignal.target n R q m d bw h J ps primitive)
        (1 : Matrix (Reg e) (Reg e) ℂ)*ᵥlogicalState q Pprep)=
      ((((Fintype.card (Reg (2*q)) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ z : Reg (2*q), (actualWeight q m d bw primitive z : ℂ) *
          Matrix.trace (rhoPrep Pprep*evolvedY n R h J (activeTime ps z))) := by
  rw [weighted_target_sector,uniform_sector_expectation]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

noncomputable def scalarObservable {n e : ℕ} (R : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (t : ℝ) : ℝ :=
  (Matrix.trace (rhoPrep Pprep*evolvedY n R h J t)).re

/-- Scalar Clock.signal form, still on the actual 2q raw-bit register.
Collapsing an unused second clock or relabeling to Fin(2^q) is separate. -/
theorem weighted_signal {n e : ℕ} (R q m d bw : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (ps : List (Pulse q)) (primitive : Bool) :
    (Qatlib.Foundations.PureStateMath.Inner (logicalState q Pprep)
      (TensorGate (PauliClockWeightedSignal.target n R q m d bw h J ps primitive)
        (1 : Matrix (Reg e) (Reg e) ℂ)*ᵥlogicalState q Pprep)).re=
      FilteredEvolution.Clock.signal (actualWeight q m d bw primitive)
        (fun z => scalarObservable R h J Pprep (activeTime ps z)) := by
  have hh := congrArg Complex.re (weighted_expectation R q m d bw h J Pprep ps primitive)
  simpa only [FilteredEvolution.Clock.signal,scalarObservable,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_sum,zero_mul,mul_zero,sub_zero,smul_eq_mul] using hh

end QuantumAlgorithmResearch.DenseHistory.PauliClockSignalExpectation
