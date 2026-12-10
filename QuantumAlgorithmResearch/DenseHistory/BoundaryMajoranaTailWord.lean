import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailData
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPhysicalPlane
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
The literal descending adjacent-Majorana elimination word for an actual finite
rational array of length 2*n. An even original pivot emits the five-tag RX;
an odd pivot emits the nine-tag adjacent ZZ word. Site and bond addresses are
proved to exist from the actual array length and pivot bounds. In particular,
the empty chain has no descriptor and no fabricated Fin 0 address.

The exact length ledger sums the actual five/nine-tag choices, including the
identity payloads at zero tails. The proved uniform bound is the conservative
9*(2*n-1), not the sharper parity-count formula 5*n+9*(n-1). No zero-time or
zero-payload gate deletion is assumed. No final C0, Y/computational readout,
coefficient-production, elimination-error or ODE theorem is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailWord

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaGivensWord
open scoped BigOperators Matrix.Norms.L2Operator

structure Input (n : ℕ) where
  v : Array ℚ
  size_eq : v.size = 2*n

/-- The even-pivot physical site; the bound also excludes n=0 instances. -/
def site {n : ℕ} (x : Input n) (p : BoundaryMajoranaTailData.Step x.v.size) : Fin n :=
  ⟨p.pivot.val / 2, by
    have hp := p.pivot.isLt
    have hsize := x.size_eq
    omega⟩

/-- Odd pivots have a genuine right neighbor in the original n-wire register. -/
def bondSite {n : ℕ} (x : Input n) (p : BoundaryMajoranaTailData.Step x.v.size)
    (hodd : p.pivot.val % 2 ≠ 0) : Fin (n-1) :=
  ⟨p.pivot.val / 2, by
    have hp := p.pivot.isLt
    have hsize := x.size_eq
    omega⟩

theorem even_pivot {n : ℕ} (x : Input n) (p : BoundaryMajoranaTailData.Step x.v.size)
    (heven : p.pivot.val % 2 = 0) : 2*(site x p).val = p.pivot.val := by
  change 2*(p.pivot.val / 2) = p.pivot.val
  omega

theorem odd_pivot {n : ℕ} (x : Input n) (p : BoundaryMajoranaTailData.Step x.v.size)
    (hodd : p.pivot.val % 2 ≠ 0) : 2*(bondSite x p hodd).val + 1 = p.pivot.val := by
  change 2*(p.pivot.val / 2) + 1 = p.pivot.val
  omega

/-- Only finite pivot parity, addresses and the produced GaussianRat are read. -/
def stepWord {n : ℕ} (x : Input n) (p : BoundaryMajoranaTailData.Step x.v.size) :
    List (Instruction n) :=
  if h : p.pivot.val % 2 = 0 then rxWord (site x p) p.data
  else rzzWord (bondSite x p h) p.data

theorem stepWord_length {n : ℕ} (x : Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) :
    (stepWord x p).length = if p.pivot.val % 2 = 0 then 5 else 9 := by
  unfold stepWord
  split_ifs <;> simp only [rxWord_length, rzzWord_length]

theorem stepWord_length_le {n : ℕ} (x : Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) : (stepWord x p).length ≤ 9 := by
  rw [stepWord_length]
  split_ifs <;> omega

theorem stepWord_legal {n : ℕ} (x : Input n) (b : ℕ)
    (p : BoundaryMajoranaTailData.Step x.v.size)
    (hp : p ∈ BoundaryMajoranaTailData.produce x.v b) :
    reflectionLegal ((stepWord x p).map interpret) := by
  have hc := BoundaryMajoranaTailData.produce_circle x.v b p hp
  unfold stepWord
  split_ifs with h
  · exact rxWord_legal _ _ hc
  · exact rzzWord_legal _ _ hc

/-- The actual TailData order is preserved by chronological flatMap. -/
def instructions {n : ℕ} (x : Input n) (b : ℕ) : List (Instruction n) :=
  (BoundaryMajoranaTailData.produce x.v b).flatMap (stepWord x)

theorem instructions_legal {n : ℕ} (x : Input n) (b : ℕ) :
    reflectionLegal ((instructions x b).map interpret) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
  exact stepWord_legal x b p hp (interpret a) (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Exact descriptor-by-descriptor gate ledger; zero tails remain charged. -/
def paidLength {n : ℕ} (x : Input n) (b : ℕ) : ℕ :=
  ((BoundaryMajoranaTailData.produce x.v b).map
    (fun p => if p.pivot.val % 2 = 0 then 5 else 9)).sum

theorem instructions_length {n : ℕ} (x : Input n) (b : ℕ) :
    (instructions x b).length = paidLength x b := by
  simp only [instructions, List.length_flatMap, stepWord_length, paidLength]

private theorem flatMap_length_le {α β : Type*} (ps : List α) (f : α → List β)
    (hf : ∀ p, (f p).length ≤ 9) : (ps.flatMap f).length ≤ 9*ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hf p
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem instructions_length_le {n : ℕ} (x : Input n) (b : ℕ) :
    (instructions x b).length ≤ 9*(2*n-1) := by
  have hh := flatMap_length_le (BoundaryMajoranaTailData.produce x.v b)
    (stepWord x) (fun p => stepWord_length_le x p)
  simpa only [instructions, BoundaryMajoranaTailData.produce_length, x.size_eq] using hh

theorem instructions_unitary {n : ℕ} (x : Input n) (b : ℕ) :
    matrix (instructions x b) ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal x b)

theorem instructions_resources {n : ℕ} (x : Input n) (b : ℕ) :
    reflectionLegal ((instructions x b).map interpret) ∧
      (instructions x b).length = paidLength x b ∧
      QueryCount (reflectionCompile ((instructions x b).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions x b).map interpret)) = paidLength x b ∧
      paidLength x b ≤ 9*(2*n-1) := by
  refine ⟨instructions_legal x b, instructions_length x b,
    queryCount_reflectionCompile _, ?_, ?_⟩
  · rw [gateCount_reflectionCompile, List.length_map, instructions_length]
  · rw [← instructions_length]
    exact instructions_length_le x b

theorem instructions_zero (x : Input 0) (b : ℕ) : instructions x b = [] := by
  have hv : x.v.size ≤ 1 := by rw [x.size_eq]; omega
  simp only [instructions, BoundaryMajoranaTailData.produce_small x.v b hv,
    List.flatMap_nil]

/-- Proof-side neighboring rotation, with the sign fixed by PhysicalPlane. -/
noncomputable def stepRotation {n : ℕ} (x : Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) : Matrix (Reg n) (Reg n) ℂ :=
  if h : p.pivot.val % 2 = 0 then
    BoundaryMajoranaPlaneAction.rotation (site x p, false) (site x p, true)
      (p.data.1 : ℝ) (p.data.2 : ℝ)
  else
    BoundaryMajoranaPlaneAction.rotation
      (BoundaryMajoranaAlgebra.bondLeft (bondSite x p h), true)
      (BoundaryMajoranaAlgebra.bondRight (bondSite x p h), false)
      (p.data.1 : ℝ) (p.data.2 : ℝ)

theorem stepWord_matrix {n : ℕ} (x : Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) :
    matrix (stepWord x p) = stepRotation x p := by
  unfold stepWord stepRotation
  split_ifs with h
  · exact BoundaryMajoranaPhysicalPlane.rxWord_eq_rotation _ _
  · exact BoundaryMajoranaPhysicalPlane.rzzWord_eq_rotation _ _

/-- Chronology puts the last executed rotation on the left. -/
noncomputable def rotationProduct {n : ℕ} (x : Input n) :
    List (BoundaryMajoranaTailData.Step x.v.size) → Matrix (Reg n) (Reg n) ℂ
  | [] => 1
  | p :: ps => rotationProduct x ps * stepRotation x p

theorem flatMap_matrix {n : ℕ} (x : Input n)
    (ps : List (BoundaryMajoranaTailData.Step x.v.size)) :
    matrix (ps.flatMap (stepWord x)) = rotationProduct x ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, matrix_append, ih, stepWord_matrix, rotationProduct]

/-- Full physical-register matrix identity, not a coefficient-success premise. -/
theorem instructions_matrix {n : ℕ} (x : Input n) (b : ℕ) :
    matrix (instructions x b) = rotationProduct x (BoundaryMajoranaTailData.produce x.v b) :=
  flatMap_matrix x _

theorem instructions_run {n : ℕ} (x : Input n) (b : ℕ) (ψ : QState (Reg n)) :
    Run 1 (reflectionCompile ((instructions x b).map interpret)) ψ =
      rotationProduct x (BoundaryMajoranaTailData.produce x.v b) *ᵥ ψ := by
  simpa only [matrix, run_reflectionCompile, ApplyGate] using
    congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M *ᵥ ψ) (instructions_matrix x b)

def inverseInstructions {n : ℕ} (x : Input n) (b : ℕ) : List (Instruction n) :=
  wordAdjoint (instructions x b)

theorem inverse_matrix {n : ℕ} (x : Input n) (b : ℕ) :
    matrix (inverseInstructions x b) = (matrix (instructions x b))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal x b)

theorem inverse_cancel {n : ℕ} (x : Input n) (b : ℕ) :
    matrix (inverseInstructions x b) * matrix (instructions x b) = 1 ∧
      matrix (instructions x b) * matrix (inverseInstructions x b) = 1 := by
  rw [inverse_matrix]
  have hu := instructions_unitary x b
  constructor
  · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu

theorem inverse_resources {n : ℕ} (x : Input n) (b : ℕ) :
    reflectionLegal ((inverseInstructions x b).map interpret) ∧
      (inverseInstructions x b).length = paidLength x b ∧
      QueryCount (reflectionCompile ((inverseInstructions x b).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((inverseInstructions x b).map interpret)) = paidLength x b ∧
      paidLength x b ≤ 9*(2*n-1) := by
  refine ⟨?_, ?_, queryCount_reflectionCompile _, ?_, (instructions_resources x b).2.2.2.2⟩
  · change reflectionLegal ((wordAdjoint (instructions x b)).map interpret)
    rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal x b)
  · exact (wordAdjoint_length _).trans (instructions_length x b)
  · rw [gateCount_reflectionCompile, List.length_map]
    exact (wordAdjoint_length _).trans (instructions_length x b)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailWord
