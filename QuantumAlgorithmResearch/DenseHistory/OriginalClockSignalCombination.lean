import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeReadout
import QuantumAlgorithmResearch.DenseHistory.GeneratedClockConsumer
import QuantumAlgorithmResearch.DenseHistory.RoundedPauliClock
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
Exact scalar-to-operator clock identification for the same finite Pauli
coefficients, the same unrounded originalCut, and the same actual Pprep
marginal.  The raw clock reader retains Fin.rev before bitVecEquiv; the
two-clock primitive is reindexed on both real clocks.  All uniform factors
are genuine cardinalities, without a data or purifier dimension divisor.

The final deterministic consumer uses generated_clock_budget together with
the already proved automatic_locality, including the n=0/n=1 full-cut
fallback.  It retains the observable Bohr-gap promise on the actual full
Hamiltonian.  No spectral or locality promise is transferred to a cut,
rounded, or implemented effective Hamiltonian.  The actual finite simulator
already targets originalCut, so no separate inputPrecision rounding layer
or HamiltonianTolerance is inserted here.

This is a deterministic original-integral consumer.  It does not assemble
three actual samplers, generate Pprep for an arbitrary density, certify a
Bohr-gap efficiently, or prove the original general G4/G5 endpoints.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OriginalClockSignalCombination

open MeasureTheory
open Matrix hiding single
open TaylorFiniteInstructions
open FilteredEvolution FilteredEvolution.PauliChain PauliClockThreeSignal
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

/-- The physical observable has the same positive-time Heisenberg sign as
the original operator-clock dynamics, on every old n-qubit matrix entry. -/
theorem evolvedY_eq_flow (n R : ℕ) (h J : ℕ → ℚ) (t : ℝ) :
    PauliClockSignalExpectation.evolvedY n R h J t=
      (hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
        (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow t (single n .Y 0) := by
  let K:=PauliSourceBudget.originalCut n R h J
  have hp : t • (Complex.I • K)=(Complex.I*(t:ℂ)) • K := by
    rw [← Complex.coe_smul,smul_smul]
    congr 1
    ring
  have hn : (-t) • (Complex.I • K)=(-Complex.I*(t:ℂ)) • K := by
    rw [← Complex.coe_smul,smul_smul]
    congr 1
    push_cast
    ring
  rw [PauliClockSignalExpectation.evolvedY_exponentials,hamiltonianDynamics_apply,hp,hn]
  rfl

/-- The density is precisely the marginal of the supplied paid finite word. -/
theorem scalarObservable_eq_readout {n e : ℕ} (R : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (t : ℝ) :
    PauliClockSignalExpectation.scalarObservable R h J Pprep t=
      densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
        ((hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
          (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow t (single n .Y 0)) := by
  unfold PauliClockSignalExpectation.scalarObservable
  rw [evolvedY_eq_flow,Matrix.trace_mul_comm]
  rfl

/-- This is only a coordinate reader; no permutation word or grid table is
constructed.  Its inverse also reverses the actual q raw bits. -/
def clockEquiv (q : ℕ) : Reg q ≃ Fin (2^q) where
  toFun := Clock.clockLabel q
  invFun j i := (bitVecEquiv q).symm j (Fin.rev i)
  left_inv x := by
    funext i
    simp only [Clock.clockLabel,Equiv.symm_apply_apply,Fin.rev_rev]
  right_inv j := by
    change bitVecEquiv q (fun i => (bitVecEquiv q).symm j (Fin.rev (Fin.rev i)))=j
    simp only [Fin.rev_rev,Equiv.apply_symm_apply]

theorem signal_clockLabel (q : ℕ) (w F : Fin (2^q) → ℝ) :
    Clock.signal (fun x : Reg q => w (Clock.clockLabel q x))
        (fun x => F (Clock.clockLabel q x))=Clock.signal w F := by
  simp only [Clock.signal]
  rw [Fintype.card_congr (clockEquiv q)]
  congr 1
  exact (clockEquiv q).sum_comp (fun j => w j • F j)

theorem signal_clockPairLabel (q : ℕ) (w F : Fin (2^q) × Fin (2^q) → ℝ) :
    Clock.signal
        (fun xy : Reg q × Reg q => w (Clock.clockLabel q xy.1,Clock.clockLabel q xy.2))
        (fun xy => F (Clock.clockLabel q xy.1,Clock.clockLabel q xy.2))=Clock.signal w F := by
  let E:=Equiv.prodCongr (clockEquiv q) (clockEquiv q)
  simp only [Clock.signal]
  rw [Fintype.card_congr E]
  congr 1
  exact E.sum_comp (fun j => w j • F j)

/-- Exact linear transport through a finite uniform signal. No density
normalization or operator-error hypothesis is needed for this equality. -/
theorem signal_readout {C : Type*} [Fintype C] {n : ℕ} (ρ : Spin n)
    (w : C → ℝ) (F : C → Spin n) :
    Clock.signal w (fun j => densityReadoutLinear ρ (F j))=
      densityReadoutLinear ρ (Clock.signal w F) := by
  simp only [Clock.signal,map_smul,map_sum]

theorem static_ideal_signal {n e : ℕ} (R q m d : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) :
    Clock.signal (fun x => (Clock.rationalClockWeight q m d false x:ℝ))
        (staticFamily R q h J Pprep S)=
      densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
        (Clock.signal (Clock.polynomialWeight (2^q) m d)
          (fun j => (hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
            (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow
              (Clock.staticTime (2^q) (S:ℝ) j) (single n .Y 0))) := by
  have hw (x : Reg q) : (Clock.rationalClockWeight q m d false x:ℝ)=
      Clock.polynomialWeight (2^q) m d (Clock.clockLabel q x) :=
    Clock.rationalPolynomialWeight_cast (2^q) m d (Clock.clockLabel q x)
  conv_rhs => rw [← signal_readout]
  unfold staticFamily
  simp_rw [hw,scalarObservable_eq_readout]
  exact signal_clockLabel q (Clock.polynomialWeight (2^q) m d)
    (fun j => densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
      ((hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
        (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow
          (Clock.staticTime (2^q) (S:ℝ) j) (single n .Y 0)))

theorem primitive_ideal_signal {n e : ℕ} (R q m d : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S : ℚ) :
    Clock.signal (fun xy : Reg q × Reg q => (Clock.rationalClockWeight q m d true xy.1:ℝ))
        (primitiveFamily R q h J Pprep S)=
      densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
        (Clock.signal (Clock.primitiveWeight (2^q) (Clock.polynomialWeight (2^q) m d))
          (fun j => (hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
            (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow
              (Clock.primitiveTime (2^q) (S:ℝ) j) (single n .Y 0))) := by
  have hw : (fun xy : Reg q × Reg q => (Clock.rationalClockWeight q m d true xy.1:ℝ))=
      (fun xy => Clock.primitiveWeight (2^q) (Clock.polynomialWeight (2^q) m d)
        (Clock.clockLabel q xy.1,Clock.clockLabel q xy.2)) := by
    funext xy
    exact Clock.rationalPrimitiveWeight_cast (2^q) m d
      (Clock.clockLabel q xy.1) (Clock.clockLabel q xy.2)
  conv_rhs => rw [← signal_readout]
  unfold primitiveFamily
  rw [hw]
  simp_rw [scalarObservable_eq_readout]
  exact signal_clockPairLabel q (Clock.primitiveWeight (2^q) (Clock.polynomialWeight (2^q) m d))
    (fun j => densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
      ((hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
        (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow
          (Clock.primitiveTime (2^q) (S:ℝ) j) (single n .Y 0)))

theorem shifted_ideal_signal {n e : ℕ} (R q m d : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (S T : ℚ) :
    Clock.signal (fun xy : Reg q × Reg q => (Clock.rationalClockWeight q m d true xy.1:ℝ))
        (shiftedFamily R q h J Pprep S T)=
      densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
        (Clock.signal (Clock.primitiveWeight (2^q) (Clock.polynomialWeight (2^q) m d))
          (fun j => (hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
            (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow
              ((T:ℝ)+Clock.primitiveTime (2^q) (S:ℝ) j) (single n .Y 0))) := by
  have hw : (fun xy : Reg q × Reg q => (Clock.rationalClockWeight q m d true xy.1:ℝ))=
      (fun xy => Clock.primitiveWeight (2^q) (Clock.polynomialWeight (2^q) m d)
        (Clock.clockLabel q xy.1,Clock.clockLabel q xy.2)) := by
    funext xy
    exact Clock.rationalPrimitiveWeight_cast (2^q) m d
      (Clock.clockLabel q xy.1) (Clock.clockLabel q xy.2)
  conv_rhs => rw [← signal_readout]
  unfold shiftedFamily
  rw [hw]
  simp_rw [scalarObservable_eq_readout]
  exact signal_clockPairLabel q (Clock.primitiveWeight (2^q) (Clock.polynomialWeight (2^q) m d))
    (fun j => densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
      ((hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
        (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow
          ((T:ℝ)+Clock.primitiveTime (2^q) (S:ℝ) j) (single n .Y 0)))

/-- The same unclipped three scalar signals are exactly the original
operator polynomial clock, evaluated in the actual preparation marginal.
Odd d and legality are unnecessary for this pure algebraic identity. -/
theorem idealCombination_eq_polynomialClock {n e : ℕ} (R q m d : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (g : ℝ) (S T : ℚ) :
    PauliClockThreeReadout.idealCombination R q m d h J Pprep g S T=
      (Matrix.trace (Clock.polynomialClock
        (hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
          (PauliFiniteInputEvolution.originalCut_hermitian n R h J))
        (2^q) m d g (T:ℝ) (S:ℝ) (single n .Y 0)*
          PauliClockSignalExpectation.rhoPrep Pprep)).re := by
  change Clock.thresholdIdealCombination q m d g (T:ℝ) (S:ℝ)
      (staticFamily R q h J Pprep S) (primitiveFamily R q h J Pprep S)
      (shiftedFamily R q h J Pprep S T)=
    densityReadoutLinear (PauliClockSignalExpectation.rhoPrep Pprep)
      (Clock.polynomialClock
        (hamiltonianDynamics (PauliSourceBudget.originalCut n R h J)
          (PauliFiniteInputEvolution.originalCut_hermitian n R h J))
        (2^q) m d g (T:ℝ) (S:ℝ) (single n .Y 0))
  simp only [Clock.thresholdIdealCombination,Clock.thresholdCombination,
    Clock.polynomialClock,Clock.weightedFilteredClock,map_smul,map_add,map_sub]
  rw [static_ideal_signal,shifted_ideal_signal,primitive_ideal_signal]

/-- Keep the generated scalar plan symbolic while changing only its window
coordinate.  This avoids unfolding an actual preparation or coefficient
producer while transporting the generic deterministic budget. -/
private theorem generated_coreWindow_budget {I : Type} [Fintype I] [DecidableEq I]
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ=1)
    (T ε Δ α : ℚ) (hT : 0≤T) (hε : 0<ε) (hΔ : 0<Δ)
    (hα : ‖K‖≤(α:ℝ)) (hO : ‖O‖≤1) (ζ : ℝ) (hζ : 0≤ζ)
    (hζbudget : ((T:ℝ)+2*(Clock.coreWindow T ε Δ:ℝ))*ζ≤(ε:ℝ)/16)
    (hgap : ObservableBohrGap H hH O (Δ:ℝ))
    (hloc : ∀ t, |t|≤(T:ℝ)+(Clock.coreWindow T ε Δ:ℝ) →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖≤ζ) :
    let p:=Clock.clockParameters T ε Δ α
    |(∫ t in (0:ℝ)..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK)
        (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d) (T:ℝ)
          (Clock.coreWindow T ε Δ:ℝ) O*ρ)).re|≤(ε:ℝ)/4 := by
  let p:=Clock.clockParameters T ε Δ α
  have hwindow : (Clock.coreWindow T ε Δ:ℝ)=(4*p.m:ℝ)/(Δ:ℝ) :=
    Clock.coreWindow_cast T ε Δ α
  have hloc' : ∀ t, |t|≤(T:ℝ)+(4*p.m:ℝ)/(Δ:ℝ) →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖≤ζ := by
    intro t ht
    apply hloc t
    rw [hwindow]
    exact ht
  have hb:=hamiltonian_generated_clock_budget H K hH hK O ρ hρ htρ
    T ε Δ α hT hε hΔ hα ζ hζ hgap hloc'
  change |(∫ t in (0:ℝ)..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK)
        (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d) (T:ℝ)
          ((4*p.m:ℝ)/(Δ:ℝ)) O*ρ)).re|≤
      (3*(ε:ℝ)/16)*‖O‖+((T:ℝ)+2*((4*p.m:ℝ)/(Δ:ℝ)))*ζ at hb
  rw [← hwindow] at hb
  have hεR : (0:ℝ)<ε := by exact_mod_cast hε
  have hnorm : (3*(ε:ℝ)/16)*‖O‖≤3*(ε:ℝ)/16 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hO (by positivity : (0:ℝ)≤3*(ε:ℝ)/16)
  calc
    _ ≤ (3*(ε:ℝ)/16)*‖O‖+((T:ℝ)+2*(Clock.coreWindow T ε Δ:ℝ))*ζ := hb
    _ ≤ 3*(ε:ℝ)/16+(ε:ℝ)/16 := add_le_add hnorm hζbudget
    _ = (ε:ℝ)/4 := by ring

/-- Full original rational-input chain, automatic capped locality radius,
and the actual Pprep marginal.  Only the original full-system observable
Bohr gap is assumed.  This theorem does not certify that promise cheaply. -/
theorem automatic_full_integral_budget {n e : ℕ} (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret))
    (T ε Δ Jmax : ℚ) (hT : 0≤T) (hε : 0<ε) (hΔ : 0<Δ) (hJmax : 0≤Jmax)
    (hh : ∀ j, j<n → |h j|≤Jmax) (hJ : ∀ j, j+1<n → |J j|≤Jmax)
    (hgap : ObservableBohrGap
      (full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))) (full_hermitian n _ _)
      (single n .Y 0) (Δ:ℝ)) :
    let R:=Clock.localityRadius n T ε Δ Jmax
    let α:=rationalNormalization R h J
    let p:=Clock.clockParameters T ε Δ α
    let S:=Clock.coreWindow T ε Δ
    let g:=Clock.rationalNormalizer p.m p.d
    |(∫ t in (0:ℝ)..T,
        (Matrix.trace ((hamiltonianDynamics
          (full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))) (full_hermitian n _ _)).flow t
            (single n .Y 0)*PauliClockSignalExpectation.rhoPrep Pprep)).re)-
      PauliClockThreeReadout.idealCombination R p.bits p.m p.d h J Pprep (g:ℝ) S T|≤(ε:ℝ)/4 := by
  let R:=Clock.localityRadius n T ε Δ Jmax
  let α:=rationalNormalization R h J
  let p:=Clock.clockParameters T ε Δ α
  let S:=Clock.coreWindow T ε Δ
  let g:=Clock.rationalNormalizer p.m p.d
  let ρ:=PauliClockSignalExpectation.rhoPrep Pprep
  let H:=full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))
  let K:=PauliSourceBudget.originalCut n R h J
  let ζ : ℝ:=if R=n then 0 else 2*(Jmax:ℝ)*((T:ℝ)+(S:ℝ))*
    Real.exp (8*(Jmax:ℝ)*((T:ℝ)+(S:ℝ)))/(2:ℝ)^(R-1)
  have hh' (j : ℕ) (hj : j<n) : |(h j:ℝ)|≤(Jmax:ℝ) := by exact_mod_cast hh j hj
  have hJ' (j : ℕ) (hj : j+1<n) : |(J j:ℝ)|≤(Jmax:ℝ) := by exact_mod_cast hJ j hj
  have hl:=automatic_locality n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))
    T ε Δ Jmax hT hε hΔ hJmax hh' hJ'
  change 0≤ζ ∧ ((T:ℝ)+2*(S:ℝ))*ζ≤(ε:ℝ)/16 ∧
    ∀ t, |t|≤(T:ℝ)+(S:ℝ) →
      ‖(hamiltonianDynamics H (full_hermitian n _ _)).flow t (single n .Y 0)-
        (hamiltonianDynamics K (PauliFiniteInputEvolution.originalCut_hermitian n R h J)).flow t
          (single n .Y 0)‖≤ζ at hl
  have hα : ‖K‖≤(α:ℝ) := cut_rational_norm_le n R h J
  have hρ : ρ.PosSemidef:=PauliClockSignalExpectation.rhoPrep_positive Pprep
  have htρ : Matrix.trace ρ=1:=PauliClockSignalExpectation.rhoPrep_trace Pprep hP
  change |(∫ t in (0:ℝ)..T,
      (Matrix.trace ((hamiltonianDynamics H (full_hermitian n _ _)).flow t (single n .Y 0)*ρ)).re)-
    PauliClockThreeReadout.idealCombination R p.bits p.m p.d h J Pprep (g:ℝ) S T|≤(ε:ℝ)/4
  rw [idealCombination_eq_polynomialClock]
  exact generated_coreWindow_budget H K (full_hermitian n _ _)
    (PauliFiniteInputEvolution.originalCut_hermitian n R h J) (single n .Y 0) ρ hρ htρ
    T ε Δ α hT hε hΔ hα (single_norm n .Y 0).le ζ hl.1 hl.2.1 hgap hl.2.2

end QuantumAlgorithmResearch.DenseHistory.OriginalClockSignalCombination
