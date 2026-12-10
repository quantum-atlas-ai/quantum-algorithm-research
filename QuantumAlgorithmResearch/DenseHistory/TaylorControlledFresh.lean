import QuantumAlgorithmResearch.DenseHistory.TaylorFreshRouting
import Qatlib.Concepts.LocalMachine.LocalTransport.ControlledQueryCircuit
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Semantic fixed-port controlled access and its whole-bank routing.
This defines which matrix a paid query input must supply; it does not derive
controlled access from an unknown uncontrolled oracle, or count a matrix as a gate.
Actual physical swap words and the complete computed-flag stage are separate consumers. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorControlledFresh

open Matrix Qatlib TaylorFreshRouting
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open scoped Classical

variable {B I P : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] {K : ℕ}

/-- One fixed bank port, controlled by an unchanged prefix bit. -/
noncomputable def prefixOracle (flag : P → Bool) (p : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) :
    Matrix (P × ((Fin K → B) × I)) (P × ((Fin K → B) × I)) ℂ :=
  select (fun r => if flag r then freshLift p V else 1)

/-- The prefix, including its control flag, is a spectator of bank routing. -/
noncomputable def prefixSwap (p j : Fin K) :
    Matrix (P × ((Fin K → B) × I)) (P × ((Fin K → B) × I)) ℂ :=
  parallelOracle (bankSwapMatrix p j)

theorem prefixOracle_unitary (flag : P → Bool) (p : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) (hV : V ∈ Matrix.unitaryGroup (B × I) ℂ) :
    prefixOracle flag p V ∈ Matrix.unitaryGroup (P × ((Fin K → B) × I)) ℂ := by
  unfold prefixOracle
  refine Qatlib.Concepts.BlockEncoding.LCU.select_unitary _ ?_
  intro r
  cases flag r <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact Submonoid.one_mem _
  · exact freshLift_unitary p hV

/-- Arbitrary prefix sectors and arbitrary bank states share the same fixed-port call. -/
theorem prefixSwap_oracle (flag : P → Bool) (p j : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) :
    prefixSwap (P := P) p j * prefixOracle flag p V * prefixSwap p j =
      prefixOracle flag j V := by
  simp only [prefixSwap, prefixOracle, parallelOracle, parallel_select_mul]
  congr 1
  funext r
  cases h : flag r
  · simp only [Bool.false_eq_true, ite_false, Matrix.mul_one, bankSwapMatrix_mul_self]
  · simp only [ite_true]
    exact bankSwapMatrix_freshLift p j V

omit [Fintype P] in
theorem prefixOracle_adjoint (flag : P → Bool) (p : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) :
    (prefixOracle flag p V)ᴴ = prefixOracle flag p Vᴴ := by
  simp only [prefixOracle, parallel_select_adjoint]
  congr 1
  funext r
  cases h : flag r
  · simp only [Bool.false_eq_true, ite_false, Matrix.conjTranspose_one]
  · simp only [ite_true]
    rw [freshLift_reindex, freshLift_reindex]
    simp only [relabelGate, Matrix.conjTranspose_reindex, TensorGate,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

end QuantumAlgorithmResearch.DenseHistory.TaylorControlledFresh
