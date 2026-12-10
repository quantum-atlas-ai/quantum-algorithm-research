import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Supporting matrix algebra for the actual finite words of the hard-core
update. A word is head-first: its first instruction is the rightmost matrix.
The inverse is a paid reversed list of real elementary adjoints. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Concatenation executes the first word before the second. -/
theorem hcWordMatrix_append (W : ℕ) (a b : List FiniteGateCode) :
    finiteCodeWordMatrix W (a++b) = finiteCodeWordMatrix W b * finiteCodeWordMatrix W a := by
  unfold finiteCodeWordMatrix
  rw [List.foldl_append, finite_phase_fold_acc]
  rfl

/-- Paid inverse syntax realizes the actual matrix adjoint, without a
synthesis certificate or a phase-equivalence relaxation. -/
theorem hcWordMatrix_adjoint (W : ℕ) (a : List FiniteGateCode)
    (ha : finiteWordLegal W a = true) :
    finiteCodeWordMatrix W (finiteWordAdjoint a) = (finiteCodeWordMatrix W a)ᴴ := by
  induction a with
  | nil => simp [finiteWordAdjoint, finiteCodeWordMatrix]
  | cons g a ih =>
    have hg : finiteCodeLegal W g = true ∧ finiteWordLegal W a = true := by
      simpa only [finiteWordLegal, List.all_cons, Bool.and_eq_true] using ha
    simp only [finiteWordAdjoint, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, hcWordMatrix_append, finite_phase_word_cons]
    rw [show a.reverse.map finiteCodeAdjoint = finiteWordAdjoint a from rfl,
      ih hg.2]
    simp only [finiteCodeWordMatrix, List.foldl_nil, Matrix.one_mul]
    rw [(finiteCodeAdjoint_spec W g hg.1).2, Matrix.conjTranspose_mul]

/-- Legality is checked for each actual instruction in a concatenated word. -/
theorem hcFiniteWordLegal_append (W : ℕ) (a b : List FiniteGateCode) :
    finiteWordLegal W (a++b) = (finiteWordLegal W a && finiteWordLegal W b) := by
  simp [finiteWordLegal, List.all_append]

end QuantumAlgorithmResearch.CouplingWarmStart
