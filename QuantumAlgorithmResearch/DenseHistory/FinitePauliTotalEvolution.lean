import QuantumAlgorithmResearch.DenseHistory.FinitePauliEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Total finite evolution of the actual induced Pauli Hamiltonian. The branch
condition reads only the actual finite rational packet scale. A positive
scale uses the actual expanded Evolution word. Otherwise the emitted word
is empty on exactly the same Evolution.Extended layout; no port or nonempty
source word is constructed in that branch.

The scale is nonnegative, so the other branch has scale zero and the actual
induced Htilde is exactly zero. Its evolution is identity and the same full
Evolution.embedState is preserved exactly. This does not imply that an
original Hamiltonian, observable, integral or input bias vanishes.

No original-H bias,
amplitude-estimation or fixed-alphabet compiler result is added here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliTotalEvolution

open Matrix
open PauliDyadicWeights
open scoped Matrix.Norms.L2Operator

abbrev wireCount {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) :=
  TaylorFrameReflection.extendedWidth (FinitePauliEvolution.outerWidth p T s)
    (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p) n

abbrev Extended {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) :=
  FinitePauliEvolution.Extended p T s

/-- The only branch test is a decidable comparison of finite rational data.
The nonpositive branch does not call Evolution.instructions or firstPort. -/
def instructions {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    List (TaylorQueryInstructions.Instruction (wireCount p T s)) :=
  if 0<scale p then FinitePauliEvolution.instructions p kH T s else []

theorem instructions_of_pos {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : 0<scale p) : instructions p kH T s=FinitePauliEvolution.instructions p kH T s :=
  if_pos ha

theorem instructions_of_nonpos {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : ¬0<scale p) : instructions p kH T s=[] := if_neg ha

theorem instructions_legal {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    TaylorQueryInstructions.Legal (instructions p kH T s) := by
  by_cases ha : 0<scale p
  · rw [instructions_of_pos p kH T s ha]
    exact FinitePauliEvolution.instructions_legal p kH T s
  · rw [instructions_of_nonpos p kH T s ha]
    intro g hg
    cases hg

/-- Query count is always zero. The positive branch retains the exact same
paid known cost; the empty branch has exactly zero known gates. -/
theorem instructions_resources {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions p kH T s))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions p kH T s))=
        if 0<scale p then
          adjointGateCount (TaylorQueryInstructions.compile
            (TaylorRationalEvolution.instructions (scale p) T s (FinitePauliEvolution.sourceAux p) n
              (FinitePauliEvolution.seed p)))+
            (3*FinitePauliEvolution.repetitions p T*FinitePauliEvolution.truncation p T s)*
              (FinitePauliSourceWord.controlled p kH).length
        else 0 := by
  by_cases ha : 0<scale p
  · simpa only [instructions,if_pos ha] using
      FinitePauliEvolution.instructions_resources p kH T s
  · simp [instructions,ha,TaylorQueryInstructions.compile,adjointQueryCount,adjointGateCount]

theorem scale_nonneg {n : ℕ} (p : Packet n) : 0 ≤ scale p := by
  unfold scale
  positivity

theorem scale_eq_zero_of_nonpos {n : ℕ} (p : Packet n) (ha : ¬0<scale p) : scale p=0 :=
  le_antisymm (le_of_not_gt ha) (scale_nonneg p)

/-- This is the actual induced target's zero branch, without asserting
anything about the unrounded/original Hamiltonian. -/
theorem tildeHamiltonian_zero {n : ℕ} (p : Packet n) (kH : ℕ) (ha : ¬0<scale p) :
    FinitePauliCornerHermitian.tildeHamiltonian p kH=0 := by
  simp only [FinitePauliCornerHermitian.tildeHamiltonian,scale_eq_zero_of_nonpos p ha,
    Rat.cast_zero,zero_smul]

noncomputable def evolutionMatrix {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    Matrix (Extended p T s) (Extended p T s) ℂ :=
  evaluate (1 : Matrix (Extended p T s) (Extended p T s) ℂ)
    (TaylorQueryInstructions.compile (instructions p kH T s))

theorem evolutionMatrix_of_pos {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : 0<scale p) : evolutionMatrix p kH T s=FinitePauliEvolution.evolutionMatrix p kH T s := by
  simp only [evolutionMatrix,FinitePauliEvolution.evolutionMatrix,instructions,if_pos ha]

/-- The actual empty word is identity on the whole same physical space,
including the source bank and appended scratch. -/
theorem evolutionMatrix_of_nonpos {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : ¬0<scale p) : evolutionMatrix p kH T s=1 := by
  simp [evolutionMatrix,instructions,ha,TaylorQueryInstructions.compile,evaluate]

/-- Exact preservation of the same actual embedding, without reinitializing
or shrinking any register and without calling a source port. -/
theorem zero_branch_exact {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : ¬0<scale p) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    evolutionMatrix p kH T s *ᵥ FinitePauliEvolution.embedState p T s ψ=
      FinitePauliEvolution.embedState p T s
        (hamiltonianEvolution (FinitePauliCornerHermitian.tildeHamiltonian p kH) (T:ℝ) *ᵥ ψ) := by
  simp only [evolutionMatrix_of_nonpos p kH T s ha,tildeHamiltonian_zero p kH ha,
    hamiltonianEvolution_zero_matrix,Matrix.one_mulVec]

theorem zero_branch_error {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : ¬0<scale p) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evolutionMatrix p kH T s *ᵥ FinitePauliEvolution.embedState p T s ψ-
        FinitePauliEvolution.embedState p T s
          (hamiltonianEvolution (FinitePauliCornerHermitian.tildeHamiltonian p kH) (T:ℝ) *ᵥ ψ))‖=0 := by
  rw [zero_branch_exact p kH T s ha ψ,sub_self,
    show toEuclidean_fromVec (0 : Qatlib.Foundations.PureStateMath.QState (Extended p T s))=0 from rfl,norm_zero]

set_option maxHeartbeats 800000 in
/-- Total finite-packet consumer. No positivity, source, corner, Hermiticity
or Hamiltonian norm success premise is requested from the caller. -/
theorem actual_hamiltonian_consumer {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evolutionMatrix p kH T s *ᵥ FinitePauliEvolution.embedState p T s ψ-
        FinitePauliEvolution.embedState p T s
          (hamiltonianEvolution (FinitePauliCornerHermitian.tildeHamiltonian p kH) (T:ℝ) *ᵥ ψ))‖≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ := by
  by_cases ha : 0<scale p
  · rw [evolutionMatrix_of_pos p kH T s ha]
    exact FinitePauliEvolution.actual_hamiltonian_consumer p kH T s ha ψ
  · rw [zero_branch_error p kH T s ha ψ]
    positivity

end QuantumAlgorithmResearch.DenseHistory.FinitePauliTotalEvolution
