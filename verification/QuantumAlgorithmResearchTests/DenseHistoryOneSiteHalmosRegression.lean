import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP

/-! A genuine one-site fixed-norm family and its complete supplied dilation.
The distance comparison concerns the full oracle, retaining both sectors. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryOneSiteHalmosRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

example (a h : ℝ) (ha : 0<a) (hh : 0 ≤ h) (hha : h ≤ a/2) :
    (hamiltonian a h).PosSemidef ∧ ‖hamiltonian a h‖=a ∧
      oracle a h ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
        oracle a h*oracle a h=1 :=
  ⟨hamiltonian_posSemidef a h ha hh hha,hamiltonian_norm a h ha hh hha,
    oracle_unitary a h ha hh hha,oracle_involution a h ha hh hha⟩

example (a h : ℝ) (ha : 0<a) (hh : 0 ≤ h) (hha : h ≤ a/2) :
    compress (encodingFiber (I:=Bool) false) (oracle a h)
      (encodingFiber (I:=Bool) false)=
        ((((2*a)⁻¹:ℝ):ℂ) • (((a-h:ℝ):ℂ) • 1+(h:ℂ) • PauliX)) ∧
      (complement a h).PosSemidef ∧
        complement a h*complement a h=1-normalizedH a h*normalizedH a h ∧
          ‖oracle a h-oracle a 0‖ ≤ 2*h/a :=
  ⟨oracle_compressed_corner a h ha,complement_posSemidef a h,
    complement_square a h ha hh hha,oracle_distance a h ha hh hha⟩

-- The zero and maximal permitted h both keep exactly the same actual norm.
example (a : ℝ) (ha : 0<a) :
    ‖hamiltonian a 0‖=a ∧ ‖hamiltonian a (a/2)‖=a :=
  ⟨hamiltonian_norm a 0 ha le_rfl (by linarith),
    hamiltonian_norm a (a/2) ha (by positivity) le_rfl⟩

end QuantumAlgorithmResearchTests.DenseHistoryOneSiteHalmosRegression
