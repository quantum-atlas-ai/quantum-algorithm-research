import QuantumAlgorithmResearch.DenseHistory.TiltedLocalODE
import QuantumAlgorithmResearch.DenseHistory.TiltedChainReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open QuantumAlgorithmResearch.DenseHistory
open scoped Matrix

example : tiltedRadius 3 4=5 := by
  unfold tiltedRadius
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num
example : tiltedRadius 3 0=3 := by
  unfold tiltedRadius
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num
example : tiltedCenter 3 4 * PauliZ ≠ PauliZ * tiltedCenter 3 4 := by
  intro h
  have he := congrArg (fun M : Matrix Bool Bool ℂ => M false true) h
  norm_num [tiltedCenter,PauliX,PauliZ,permMatrix,Matrix.mul_apply] at he
example (hx b : ℝ) : tiltedRadius hx b=0 ↔ hx=0 ∧ b=0 := tilted_radius_eq_zero hx b
example (hx b t : ℝ) :
    HamiltonianEvolution (tiltedCenter hx b) t =
      (Real.cos (tiltedRadius hx b*t):ℂ) • 1 +
      (-Complex.I*(Real.sin (tiltedRadius hx b*t)/tiltedRadius hx b:ℂ)) • tiltedCenter hx b :=
  tilted_center_evolution_closed hx b t
example (hx b t : ℝ) :
    (HamiltonianEvolution (tiltedCenter hx b) t)ᴴ * pauliY *
      HamiltonianEvolution (tiltedCenter hx b) t=tiltedYOrbit hx b t := tilted_center_y_orbit hx b t
example (hx b T : ℝ) :
    tiltedXCoeff hx b T^2+tiltedYCoeff hx b T^2+tiltedZCoeff hx b T^2 =
      ‖phaseIntegral (2*tiltedRadius hx b) T‖^2 := tilted_coeff_radius_sq hx b T
example (hx b T : ℝ) (hhx : hx≠0) :
    tiltedXCoeff hx b T^2+tiltedYCoeff hx b T^2+tiltedZCoeff hx b T^2 ≤
      (min |T| (1/|hx|))^2 :=
  tilted_coeff_radius_bound hx b T |hx| (abs_pos.mpr hhx) (tilted_radius_ge_transverse hx b)

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S×E→ℝ) (field : S→ℝ) (hx t : ℝ) :
    (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ * TensorGate pauliY 1 *
      HamiltonianEvolution (tiltedHamiltonian base field hx) t =
        Matrix.blockDiagonal (fun j : S×E => tiltedYOrbit hx (field j.1) t) :=
  tilted_y_orbit base field hx t

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S×E→ℝ) (field : S→ℝ) (hx : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool×(S×E))) (T : ℝ) :
    (∫t in (0:ℝ)..T,
      (Matrix.trace (TensorGate pauliY (1 : Matrix (S×E) (S×E) ℂ) *
        (HamiltonianEvolution (tiltedHamiltonian base field hx) t * ketDensity ψ *
          (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ))).re) =
        (Matrix.trace (integratedTiltedY hx field T * ketDensity ψ)).re :=
  tilted_readout_integral base field hx ψ T

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S×E→ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool×(S×E))) (T : ℝ) :
    tiltedIntegral base (fun _=>0) 0 ψ T =
      T*(Matrix.trace (TensorGate pauliY (1 : Matrix (S×E) (S×E) ℂ) * ketDensity ψ)).re :=
  tilted_integral_zero_center base ψ T

example {m : ℕ} (q : Fin (m+1)) :
    relabelGate (chainRegroup q) (chainY q) =
      TensorGate pauliY (1 : Matrix (ChainSector q) (ChainSector q) ℂ) :=
  chain_y_regroup q
example {m : ℕ} (q : Fin (m+1)) : (chainY q).IsHermitian := chain_y_hermitian q
example {m : ℕ} (q : Fin (m+1)) (v w : Reg (m+3)) :
    chainY q v w =
      if ∀ i : Fin (m+3), i ≠ centerSite q → v i = w i
      then pauliY (v (centerSite q)) (w (centerSite q)) else 0 :=
  chain_y_local q v w
example {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℝ) (J : Fin (m+2)→ℝ) (a : ℝ) :
    relabelGate (chainRegroup q) (tiltedChainHamiltonian q h J a) =
      tiltedHamiltonian (chainBase q h J)
        (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) a :=
  tilted_chain_hamiltonian_regroup q h J a
example {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℝ) (J : Fin (m+2)→ℝ)
    (a : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) :
    tiltedChainIntegral q h J a ψ T =
      (Matrix.trace (integratedTiltedY a
        (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) T *
          ketDensity (relabelState (chainRegroup q) ψ))).re :=
  tilted_chain_readout_integral q h J a ψ T
example {m : ℕ} (q : Fin (m+1)) (a b : ℝ) (ha : a≠0) (hb : b≠0) :
    ((a : ℂ) • chainX q) * ((b : ℂ) • chainSiteZ (centerSite q)) ≠
      ((b : ℂ) • chainSiteZ (centerSite q)) * ((a : ℂ) • chainX q) :=
  chain_center_noncommuting q a b ha hb
