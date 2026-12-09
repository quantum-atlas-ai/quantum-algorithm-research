import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.NativeNumerics.LayeredMean
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! Full-oracle distance between two nonzero parameters in the same family.
Comparison through the zero parameter would lose the small increment. The
proof instead factors the exact complete four-dimensional difference and
uses the two-channel central Lipschitz law. The final Born bound concerns
the same actual controlled/spectator query, circuit, state and finite event.
No classical coefficient access, fixed-gap query lower bound, adaptive model,
or native gate/CPU lower bound is asserted by this module. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosPair

open Matrix OneSiteHalmosOracle OneSiteHalmosReadout
open scoped Classical Matrix.Norms.L2Operator

private noncomputable def trueProjector : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun d => if d then 1 else 0)

private theorem trueProjector_norm_le : ‖trueProjector‖ ≤ 1 := by
  rw [trueProjector,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro d
  cases d <;> norm_num

theorem diagonal_pair_difference (a h k : ℝ) :
    diagonalOracle a h-diagonalOracle a k=
      TensorGate
        (scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2-k/a))
        trueProjector := by
  ext ⟨s,i⟩ ⟨t,j⟩
  cases i <;> cases j <;>
    simp [diagonalOracle,signal,TensorGate,trueProjector]

private theorem norm_basis_conjugate_le (D : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    ‖basisChange*D*basisChangeᴴ‖ ≤ ‖D‖ := by
  have hu : ‖basisChange‖ ≤ 1 := l2_norm_unitary_le_one basisChange_unitary
  have hv : ‖basisChangeᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hu
  calc
    ‖basisChange*D*basisChangeᴴ‖ ≤ ‖basisChange*D‖*‖basisChangeᴴ‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖basisChange‖*‖D‖)*‖basisChangeᴴ‖ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1*‖D‖)*1 := by gcongr
    _ = ‖D‖ := by ring

theorem oracle_pair_channel (a h k : ℝ) :
    ‖oracle a h-oracle a k‖ ≤
      ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2-k/a)‖ := by
  have he : oracle a h-oracle a k=
      basisChange*(diagonalOracle a h-diagonalOracle a k)*basisChangeᴴ := by
    simp only [oracle,Matrix.mul_sub,Matrix.sub_mul]
  rw [he]
  calc
    _ ≤ ‖diagonalOracle a h-diagonalOracle a k‖ := norm_basis_conjugate_le _
    _ = ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2-k/a)‖*
        ‖trueProjector‖ := by rw [diagonal_pair_difference,l2_norm_tensorGate]
    _ ≤ ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2-k/a)‖*1 :=
      mul_le_mul_of_nonneg_left trueProjector_norm_le (norm_nonneg _)
    _ = _ := mul_one _

/-- Both actual full supplied oracles, with the small parameter difference. -/
theorem oracle_pair_distance (a h k : ℝ) (ha : 0<a)
    (hh : 0 ≤ h) (hha : h ≤ a/2) (hk : 0 ≤ k) (hka : k ≤ a/2) :
    ‖oracle a h-oracle a k‖ ≤ 2*|h-k|/a := by
  have hx := signal_interval a h ha hh hha true
  have hy := signal_interval a k ha hk hka true
  change 0 ≤ 1/2-h/a ∧ 1/2-h/a ≤ 1/2 at hx
  change 0 ≤ 1/2-k/a ∧ 1/2-k/a ≤ 1/2 at hy
  have hxabs : |1/2-h/a| ≤ (1:ℝ)/2 :=
    abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have hyabs : |1/2-k/a| ≤ (1:ℝ)/2 :=
    abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hd := scalar_signal_exact_distance_and_central_lipschitz
    (1/2-h/a) (1/2-k/a)
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩
  calc
    ‖oracle a h-oracle a k‖ ≤
        ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2-k/a)‖ :=
      oracle_pair_channel a h k
    _ = scalarSignalDistance (1/2-h/a) (1/2-k/a) := hd.1
    _ ≤ 2*|(1/2-h/a)-(1/2-k/a)| := hd.2.2.2.2 hxabs hyabs
    _ = 2*|h-k|/a := by
      rw [show (1/2-h/a)-(1/2-k/a)= -(h-k)/a by ring,
        abs_div,abs_neg,abs_of_pos ha]
      ring

variable (R : Type*) [Fintype R] [DecidableEq R]

theorem supplied_pair_distance (a h k : ℝ) (ha : 0<a)
    (hh : 0 ≤ h) (hha : h ≤ a/2) (hk : 0 ≤ k) (hka : k ≤ a/2) :
    ‖suppliedQuery R a h-suppliedQuery R a k‖ ≤ 2*|h-k|/a := by
  have he : TensorGate (oracle a h) (1 : Matrix R R ℂ)-
      TensorGate (oracle a k) (1 : Matrix R R ℂ)=
        TensorGate (oracle a h-oracle a k) (1 : Matrix R R ℂ) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    simp only [Matrix.sub_apply,tensorGate_apply]
    ring
  calc
    ‖suppliedQuery R a h-suppliedQuery R a k‖ ≤
        ‖TensorGate (oracle a h) (1 : Matrix R R ℂ)-
          TensorGate (oracle a k) (1 : Matrix R R ℂ)‖ :=
      norm_controlOracle_sub _ _
    _ = ‖oracle a h-oracle a k‖*‖(1 : Matrix R R ℂ)‖ := by rw [he,l2_norm_tensorGate]
    _ ≤ ‖oracle a h-oracle a k‖*1 :=
      mul_le_mul_of_nonneg_left
        (l2_norm_unitary_le_one (Matrix.unitaryGroup R ℂ).one_mem) (norm_nonneg _)
    _ ≤ 2*|h-k|/a := by
      rw [mul_one]
      exact oracle_pair_distance a h k ha hh hha hk hka

theorem actual_pair_event_distance (a h k : ℝ) (C : Circuit (Workspace R))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (ha : 0<a) (hh : 0 ≤ h) (hha : h ≤ a/2) (hk : 0 ≤ k) (hka : k ≤ a/2)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a h) C ψ) E-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a k) C ψ) E| ≤
        2*(QueryCount C:ℝ)*(2*|h-k|/a) :=
  measureProb_run_sub_le_queryCount_of_le _ _ C ψ E _
    (suppliedQuery_unitary R a h ha hh hha) (suppliedQuery_unitary R a k ha hk hka)
    hC hψ (supplied_pair_distance R a h k ha hh hha hk hka)

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosPair
