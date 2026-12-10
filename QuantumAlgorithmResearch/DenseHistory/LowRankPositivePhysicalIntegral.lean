import QuantumAlgorithmResearch.DenseHistory.LowRankPositiveSignal
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosIntegral
import QuantumAlgorithmResearch.DenseHistory.DensityCanonicalReadout
import QuantumAlgorithmResearch.DenseHistory.BohrGapFilter
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The same actual one-qubit preparation, static positive rank-one observable
and shifted Hamiltonian realize LowRankPositiveSignal. The scalar signal is
derived from the matrix exponential and evolved density trace. The known
forcing remains a separate additive scalar cost, never a time-dependent O.

The preparation matrix depends only on the common horizon T, not on the
unknown h. Its unitary and exact-state statements are mathematical known
access witnesses, not a finite-word compiler or a free preparation theorem
for an arbitrary unknown state. No query lower bound, estimator success
law or theorem-wide rejection is asserted here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.LowRankPositivePhysicalIntegral

open Matrix Qatlib MeasureTheory
open scoped Classical BigOperators Interval ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def state (T : ℝ) : Qatlib.Foundations.PureStateMath.QState Bool := fun b =>
  if b then -Complex.I*(LowRankPositiveSignal.beta T : ℂ)
  else (LowRankPositiveSignal.alpha T : ℂ)

def rho (T : ℝ) : Matrix Bool Bool ℂ := ketDensity (state T)

def observable : Matrix Bool Bool ℂ := ketDensity (Qatlib.Foundations.PureStateMath.Ket true)

def hamiltonian (h : ℝ) : Matrix Bool Bool ℂ := OneSiteHalmosOracle.hamiltonian 2 h

/-- A common known matrix with the specified state as its first column. -/
def preparation (T : ℝ) : Matrix Bool Bool ℂ := fun a b =>
  if a=b then (LowRankPositiveSignal.alpha T : ℂ)
  else -Complex.I*(LowRankPositiveSignal.beta T : ℂ)

theorem amplitude_circle (T : ℝ) (hT : 1≤T) :
    LowRankPositiveSignal.alpha T^2+LowRankPositiveSignal.beta T^2=1 := by
  have hTp : 0<T := by linarith
  have hr : 1/T≤(1:ℝ) := (div_le_one hTp).mpr hT
  have ha : 0≤1-1/T := sub_nonneg.mpr hr
  have hs := Real.sq_sqrt ha
  have ht := Real.sq_sqrt hTp.le
  unfold LowRankPositiveSignal.alpha LowRankPositiveSignal.beta
  rw [div_pow,one_pow,ht,hs]
  ring

theorem preparation_unitary (T : ℝ) (hT : 1≤T) :
    preparation T∈Matrix.unitaryGroup Bool ℂ := by
  have hc := amplitude_circle T hT
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> apply Complex.ext <;>
    simp [preparation,Matrix.mul_apply,Matrix.conjTranspose_apply] <;>
    nlinarith [hc]

theorem preparation_output (T : ℝ) :
    ApplyGate (preparation T) (Qatlib.Foundations.PureStateMath.Ket false)=state T := by
  funext b
  cases b <;> simp [ApplyGate,preparation,state,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem state_normalized (T : ℝ) (hT : 1≤T) : Qatlib.Foundations.PureStateMath.Normalized (state T) := by
  rw [← preparation_output T]
  exact normalized_applyGate (preparation_unitary T hT) (normalized_ket false)

theorem rho_posSemidef (T : ℝ) : (rho T).PosSemidef := by
  change (outerProduct (state T)).PosSemidef
  exact outerProduct_posSemidef _

theorem rho_trace (T : ℝ) (hT : 1≤T) : Matrix.trace (rho T)=1 := by
  exact (outerProduct_density (state_normalized T hT)).2

theorem observable_hermitian : observable.IsHermitian := by
  change (outerProduct (Qatlib.Foundations.PureStateMath.Ket true)).IsHermitian
  exact outerProduct_isHermitian _

theorem observable_posSemidef : observable.PosSemidef := by
  change (outerProduct (Qatlib.Foundations.PureStateMath.Ket true)).PosSemidef
  exact outerProduct_posSemidef _

/-- Exact HS evidence: O is a static positive rank-one projector. -/
theorem observable_square_trace : Matrix.trace (observable*observable)=1 := by
  simp [observable,ketDensity,Qatlib.Foundations.PureStateMath.Ket,Matrix.trace,Matrix.mul_apply]

theorem observable_square : observable*observable=observable := by
  ext a b
  cases a <;> cases b <;> simp [observable,ketDensity,Qatlib.Foundations.PureStateMath.Ket,Matrix.mul_apply]

theorem hamiltonian_hermitian (h : ℝ) : (hamiltonian h).IsHermitian := by
  change (hamiltonian h)ᴴ=hamiltonian h
  ext a b
  cases a <;> cases b <;>
    simp [hamiltonian,OneSiteHalmosOracle.hamiltonian,PauliX,permMatrix,
      Matrix.conjTranspose_apply]

/-- Physical evolved-density expectation, on the original Bool register. -/
def readout (T h t : ℝ) : ℝ :=
  (Matrix.trace (observable*
    (HamiltonianEvolution (hamiltonian h) t*rho T*
      (HamiltonianEvolution (hamiltonian h) t)ᴴ))).re

def cumulative (T h s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, readout T h t

def integral (T h : ℝ) : ℝ := cumulative T h T

/-- Common known scalar forcing; it is not incorporated into observable. -/
def knownControl (t : ℝ) : ℝ := Real.exp (-t/2)

def forcedCumulative (T h s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (readout T h t+Real.exp (-t))

def forcedIntegral (T h : ℝ) : ℝ := forcedCumulative T h T

theorem known_forcing (t : ℝ) : (2:ℝ)/2*(knownControl t)^2=Real.exp (-t) := by
  simp only [knownControl,show (2:ℝ)/2=1 by norm_num,one_mul,pow_two,← Real.exp_add]
  congr 1
  ring

private theorem evolved_density (V : Matrix Bool Bool ℂ) (psi : Qatlib.Foundations.PureStateMath.QState Bool) :
    V*ketDensity psi*Vᴴ=ketDensity (V *ᵥ psi) := by
  change V*Matrix.vecMulVec psi (star psi)*Vᴴ=
    Matrix.vecMulVec (V *ᵥ psi) (star (V *ᵥ psi))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

private theorem observable_readout (psi : Qatlib.Foundations.PureStateMath.QState Bool) :
    (Matrix.trace (observable*ketDensity psi)).re=‖psi true‖^2 := by
  have he : Matrix.trace (observable*ketDensity psi)=star (psi true)*psi true := by
    simp [observable,ketDensity,Qatlib.Foundations.PureStateMath.Ket,Matrix.trace,Matrix.mul_apply,mul_comm]
  rw [he,RCLike.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rfl

private theorem center_evolution (h t : ℝ) (hh : 0≤h) :
    HamiltonianEvolution (tiltedCenter h 0) t=
      (Real.cos (h*t) : ℂ) • (1 : Matrix Bool Bool ℂ)+
        (-Complex.I*(Real.sin (h*t) : ℂ)) • PauliX := by
  by_cases hz : h=0
  · subst h
    simp [tiltedCenter,HamiltonianEvolution]
  · have hR : tiltedRadius h 0=h := by
      simp [tiltedRadius,Real.sqrt_sq_eq_abs,abs_of_nonneg hh]
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hcoef : (-Complex.I*((Real.sin (h*t) : ℂ)/(h : ℂ)))*(h : ℂ)=
        -Complex.I*(Real.sin (h*t) : ℂ) := by
      rw [mul_assoc,div_mul_cancel₀ _ hhc]
    rw [tilted_center_evolution_closed,hR]
    simp only [tiltedCenter,Complex.ofReal_zero,zero_smul,add_zero,smul_smul,hcoef]

private theorem center_true (T h t : ℝ) (hh : 0≤h) :
    (HamiltonianEvolution (tiltedCenter h 0) t *ᵥ state T) true=
      -Complex.I*((LowRankPositiveSignal.alpha T*Real.sin (h*t)+
        LowRankPositiveSignal.beta T*Real.cos (h*t) : ℝ) : ℂ) := by
  rw [center_evolution h t hh]
  simp [Matrix.mulVec,dotProduct,PauliX,permMatrix,state]
  ring

private def scalarPhase (h t : ℝ) : ℂ :=
  Complex.exp (-Complex.I*((2-h : ℝ) : ℂ)*(t : ℂ))

private theorem scalarPhase_norm (h t : ℝ) : ‖scalarPhase h t‖=1 := by
  rw [scalarPhase,Complex.norm_exp]
  simp

private theorem evolved_true (T h t : ℝ) (hh : 0≤h) :
    (HamiltonianEvolution (hamiltonian h) t *ᵥ state T) true=
      scalarPhase h t*(-Complex.I*((LowRankPositiveSignal.alpha T*Real.sin (h*t)+
        LowRankPositiveSignal.beta T*Real.cos (h*t) : ℝ) : ℂ)) := by
  rw [hamiltonian,OneSiteHalmosIntegral.evolution_shift,Matrix.smul_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul,center_true T h t hh,scalarPhase]

/-- Derived from the actual matrix exponential and same evolved density.
No restriction on T or measurement time is needed for the algebraic identity. -/
theorem readout_eq_probability (T h t : ℝ) (hh : 0≤h) :
    readout T h t=LowRankPositiveSignal.probability T h t := by
  unfold readout rho
  rw [evolved_density,observable_readout,evolved_true T h t hh]
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,scalarPhase_norm,one_mul,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem cumulative_eq_signal (T h s : ℝ) (hh : 0≤h) :
    cumulative T h s=LowRankPositiveSignal.cumulative T h s := by
  unfold cumulative LowRankPositiveSignal.cumulative
  simp_rw [readout_eq_probability T h _ hh]

theorem integral_eq_signal (T h : ℝ) (hh : 0≤h) :
    integral T h=LowRankPositiveSignal.integral T h :=
  cumulative_eq_signal T h T hh

theorem known_forcing_integral (s : ℝ) :
    (∫ t in (0 : ℝ)..s, Real.exp (-t))=LowRankPositiveSignal.knownOffset s := by
  rw [intervalIntegral.integral_comp_neg,integral_exp]
  simp only [neg_zero,Real.exp_zero,LowRankPositiveSignal.knownOffset]

theorem forcedCumulative_eq_signal (T h s : ℝ) (hh : 0≤h) :
    forcedCumulative T h s=LowRankPositiveSignal.forcedCumulative T h s := by
  have hr : IntervalIntegrable (readout T h) volume 0 s := by
    have he : readout T h=LowRankPositiveSignal.probability T h :=
      funext (fun t => readout_eq_probability T h t hh)
    rw [he]
    exact (show Continuous (LowRankPositiveSignal.probability T h) from by
      unfold LowRankPositiveSignal.probability
      fun_prop).intervalIntegrable 0 s
  have hf : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 0 s :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 s
  rw [forcedCumulative,intervalIntegral.integral_add hr hf,known_forcing_integral]
  exact congrArg (fun z => z+LowRankPositiveSignal.knownOffset s) (cumulative_eq_signal T h s hh)

theorem forcedIntegral_eq_signal (T h : ℝ) (hh : 0≤h) :
    forcedIntegral T h=LowRankPositiveSignal.forcedIntegral T h :=
  forcedCumulative_eq_signal T h T hh

/-- The full scalar phase cancels only in the physical conjugation. -/
theorem readout_heisenberg (T h t : ℝ) :
    readout T h t=
      (Matrix.trace (((HamiltonianEvolution (hamiltonian h) t)ᴴ*observable*
        HamiltonianEvolution (hamiltonian h) t)*rho T)).re := by
  let V := HamiltonianEvolution (hamiltonian h) t
  have he := Matrix.trace_mul_cycle' observable (V*rho T) Vᴴ
  exact congrArg Complex.re (by simpa only [Matrix.mul_assoc] using he)

private theorem evolution_adjoint (h t : ℝ) :
    (HamiltonianEvolution (hamiltonian h) t)ᴴ=HamiltonianEvolution (hamiltonian h) (-t) := by
  simp [HamiltonianEvolution,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,
    (hamiltonian_hermitian h).eq,RCLike.star_def]

theorem readout_eq_flow (T h t : ℝ) :
    readout T h t=
      (Matrix.trace ((FilteredEvolution.hamiltonianDynamics (hamiltonian h)
        (hamiltonian_hermitian h)).flow t observable*rho T)).re := by
  rw [readout_heisenberg,FilteredEvolution.hamiltonianDynamics_eq_evolution,evolution_adjoint]

/-- The same physical integral also consumes the generic canonical repair;
there is no alternate rho, spectral basis or free inverse in this instance. -/
theorem canonical_readout (T h : ℝ) (hT : 1≤T) :
    ((densityCanonicalIntegratedRow (hamiltonian h) (hamiltonian_hermitian h)
      observable T *ᵥ densityRowVec (rho T)) ()).re=integral T h := by
  rw [density_canonical_readout_timeIntegral]
  rw [← FilteredEvolution.hamiltonian_integral_readout (hamiltonian h)
    (hamiltonian_hermitian h) observable (rho T) (rho_posSemidef T) (rho_trace T hT) T]
  unfold integral cumulative
  simp_rw [readout_eq_flow]

end

end QuantumAlgorithmResearch.DenseHistory.LowRankPositivePhysicalIntegral
