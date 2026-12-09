import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIdealFold
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayNorm
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
The actual half-packet coefficient fold and the same literal physical word.
Every step uses the original-array halfData; its active coefficient update
has C=c^2-s^2 and S=2cs. No special zero branch is added: the actual zero-tail
payload (1,0) automatically acts as identity. The two-coordinate matrix is
the ADJOINT of the actual half-rotation square.

The full physical conjugation is derived from the actual produced descriptor
payloads and the existing physical RX/ZZ identities. Reindexing retains the
whole original array and all physical matrix entries. No caller action law,
approximation telescope, C0, original-integral or measurement claim is used.
In particular the empty array observable is zero, not the zero-spin original Y=I.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaActualFold

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open BoundaryMajoranaIdealFold BoundaryMajoranaReferenceElimination TaylorTreeRotation
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- Frozen API: the cast to real is BEFORE the full-square arithmetic. -/
def actualStep (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) : Fin v.size → ℝ :=
  let z := BoundaryMajoranaTailData.halfData v j.val b
  let c : ℝ := (z.1:ℝ)
  let s : ℝ := (z.2:ℝ)
  Function.update
    (Function.update u (pivotWire v j)
      ((c^2-s^2)*u (pivotWire v j)+(2*c*s)*u (tailWire v j)))
    (tailWire v j)
    (-(2*c*s)*u (pivotWire v j)+(c^2-s^2)*u (tailWire v j))

theorem actualStep_outside (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) (i : Fin v.size)
    (hip : i≠pivotWire v j) (hit : i≠tailWire v j) : actualStep v b j u i=u i := by
  simp only [actualStep, Function.update_of_ne hip, Function.update_of_ne hit]

private theorem plane_adjoint_pair (c s a b : ℝ) :
    (planeRotation c s)ᴴ *ᵥ pairVector a b =
      pairVector (c*a+s*b) (-s*a+c*b) := by
  funext q
  cases q <;>
    simp [planeRotation, pairVector, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, add_comm]

theorem actualStep_pair (v : Array ℚ) (b : ℕ) (j : Fin (v.size-1))
    (u : Fin v.size → ℝ) :
    pairVector (actualStep v b j u (pivotWire v j)) (actualStep v b j u (tailWire v j)) =
      (realRotation (BoundaryMajoranaTailData.halfData v j.val b)*
        realRotation (BoundaryMajoranaTailData.halfData v j.val b))ᴴ *ᵥ
          pairVector (u (pivotWire v j)) (u (tailWire v j)) := by
  simp only [realRotation_eq_plane, TaylorControlledNode.plane_square]
  rw [plane_adjoint_pair]
  simp only [actualStep, Function.update_of_ne (pivot_ne_tail v j), Function.update_self]

/-- Actual producer order, with an arbitrary initial real coefficient vector. -/
def actualFoldFrom (v : Array ℚ) (b : ℕ) (u : Fin v.size → ℝ) : Fin v.size → ℝ :=
  (BoundaryMajoranaTailData.produce v b).foldl
    (fun w p => actualStep v b p.pivot w) u

def actualFold (v : Array ℚ) (b : ℕ) : Fin v.size → ℝ :=
  (BoundaryMajoranaTailData.produce v b).foldl
    (fun u p => actualStep v b p.pivot u) (BoundaryMajoranaIdealFold.original v)

/-- Proof-side full interleaved coordinates; no physical permutation is emitted. -/
def reindex {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (u : Fin x.v.size → ℝ) : MajoranaIndex n → ℝ :=
  fun a => u (BoundaryMajoranaArrayNorm.arrayIndexEquiv x a)

theorem reindex_original {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) :
    reindex x (BoundaryMajoranaIdealFold.original x.v)=
      BoundaryMajoranaArrayNorm.arrayCoefficients x := rfl

private theorem reindex_update {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (u : Fin x.v.size → ℝ) (a : MajoranaIndex n) (r : ℝ) :
    reindex x (Function.update u (BoundaryMajoranaArrayNorm.arrayIndexEquiv x a) r)=
      Function.update (reindex x u) a r :=
  Function.update_comp_eq_of_injective u
    (BoundaryMajoranaArrayNorm.arrayIndexEquiv x).injective a r

private theorem reindex_actualStep {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (j : Fin (x.v.size-1)) (u : Fin x.v.size → ℝ) (a d : MajoranaIndex n)
    (ha : BoundaryMajoranaArrayNorm.arrayIndexEquiv x a=pivotWire x.v j)
    (hd : BoundaryMajoranaArrayNorm.arrayIndexEquiv x d=tailWire x.v j) :
    reindex x (actualStep x.v b j u)=
      BoundaryMajoranaPlaneAction.updateCoefficients a d
        ((BoundaryMajoranaTailData.halfData x.v j.val b).1:ℝ)
        ((BoundaryMajoranaTailData.halfData x.v j.val b).2:ℝ) (reindex x u) := by
  dsimp only [actualStep]
  rw [← ha, ← hd, reindex_update, reindex_update]
  rfl

private theorem even_left {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) (he : p.pivot.val%2=0) :
    BoundaryMajoranaArrayNorm.arrayIndexEquiv x (BoundaryMajoranaTailWord.site x p,false)=
      pivotWire x.v p.pivot := by
  apply Fin.ext
  change 2*(BoundaryMajoranaTailWord.site x p).val=p.pivot.val
  exact BoundaryMajoranaTailWord.even_pivot x p he

private theorem even_right {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) (he : p.pivot.val%2=0) :
    BoundaryMajoranaArrayNorm.arrayIndexEquiv x (BoundaryMajoranaTailWord.site x p,true)=
      tailWire x.v p.pivot := by
  apply Fin.ext
  change 2*(BoundaryMajoranaTailWord.site x p).val+1=p.pivot.val+1
  have hh := BoundaryMajoranaTailWord.even_pivot x p he
  omega

private theorem odd_left {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) (ho : p.pivot.val%2≠0) :
    BoundaryMajoranaArrayNorm.arrayIndexEquiv x
      (bondLeft (BoundaryMajoranaTailWord.bondSite x p ho),true)=pivotWire x.v p.pivot := by
  apply Fin.ext
  change 2*(BoundaryMajoranaTailWord.bondSite x p ho).val+1=p.pivot.val
  exact BoundaryMajoranaTailWord.odd_pivot x p ho

private theorem odd_right {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (p : BoundaryMajoranaTailData.Step x.v.size) (ho : p.pivot.val%2≠0) :
    BoundaryMajoranaArrayNorm.arrayIndexEquiv x
      (bondRight (BoundaryMajoranaTailWord.bondSite x p ho),false)=tailWire x.v p.pivot := by
  apply Fin.ext
  change 2*((BoundaryMajoranaTailWord.bondSite x p ho).val+1)=p.pivot.val+1
  have hh := BoundaryMajoranaTailWord.odd_pivot x p ho
  omega

/-- Payload equality is derived from membership in the actual finite producer. -/
theorem produced_data (v : Array ℚ) (b : ℕ) (p : BoundaryMajoranaTailData.Step v.size)
    (hp : p∈BoundaryMajoranaTailData.produce v b) :
    p.data=BoundaryMajoranaTailData.halfData v p.pivot.val b := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  rfl

/-- One real produced descriptor implements its full reindexed active update. -/
theorem stepWord_action {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ)
    (p : BoundaryMajoranaTailData.Step x.v.size)
    (hp : p∈BoundaryMajoranaTailData.produce x.v b) (u : Fin x.v.size → ℝ) :
    matrix (BoundaryMajoranaTailWord.stepWord x p)*observable (reindex x u)*
      (matrix (BoundaryMajoranaTailWord.stepWord x p))ᴴ =
      observable (reindex x (actualStep x.v b p.pivot u)) := by
  have hc := BoundaryMajoranaTailData.produce_circle x.v b p hp
  have hz := produced_data x.v b p hp
  unfold BoundaryMajoranaTailWord.stepWord
  split_ifs with he
  · rw [BoundaryMajoranaPhysicalPlane.rx_conjugate_observable _ _ hc]
    rw [hz]
    exact congrArg observable (reindex_actualStep x b p.pivot u
      (BoundaryMajoranaTailWord.site x p,false) (BoundaryMajoranaTailWord.site x p,true)
      (even_left x p he) (even_right x p he)).symm
  · rw [BoundaryMajoranaPhysicalPlane.rzz_conjugate_observable _ _ hc]
    rw [hz]
    exact congrArg observable (reindex_actualStep x b p.pivot u
      (bondLeft (BoundaryMajoranaTailWord.bondSite x p he),true)
      (bondRight (BoundaryMajoranaTailWord.bondSite x p he),false)
      (odd_left x p he) (odd_right x p he)).symm

private theorem flatMap_action {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ)
    (ps : List (BoundaryMajoranaTailData.Step x.v.size)) :
    (∀ p∈ps, p∈BoundaryMajoranaTailData.produce x.v b) →
      ∀ u : Fin x.v.size → ℝ,
      matrix (ps.flatMap (BoundaryMajoranaTailWord.stepWord x))*observable (reindex x u)*
        (matrix (ps.flatMap (BoundaryMajoranaTailWord.stepWord x)))ᴴ =
        observable (reindex x (ps.foldl (fun w p => actualStep x.v b p.pivot w) u)) := by
  induction ps with
  | nil =>
    intro _ u
    simp [matrix, reflectionProgramMatrix]
  | cons p ps ih =>
    intro hps u
    have hp := hps p (List.mem_cons_self)
    have ht : ∀ q∈ps, q∈BoundaryMajoranaTailData.produce x.v b :=
      fun q hq => hps q (List.mem_cons_of_mem p hq)
    simp only [List.flatMap_cons, matrix_append, Matrix.conjTranspose_mul, List.foldl_cons]
    calc
      _ = matrix (ps.flatMap (BoundaryMajoranaTailWord.stepWord x))*
          (matrix (BoundaryMajoranaTailWord.stepWord x p)*observable (reindex x u)*
            (matrix (BoundaryMajoranaTailWord.stepWord x p))ᴴ)*
          (matrix (ps.flatMap (BoundaryMajoranaTailWord.stepWord x)))ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = matrix (ps.flatMap (BoundaryMajoranaTailWord.stepWord x))*
          observable (reindex x (actualStep x.v b p.pivot u))*
          (matrix (ps.flatMap (BoundaryMajoranaTailWord.stepWord x)))ᴴ := by
        rw [stepWord_action x b p hp u]
      _ = _ := ih ht (actualStep x.v b p.pivot u)

/-- Exact whole-register conjugation by the same actual descending word,
for every real original-array-shaped coefficient vector. -/
theorem instructions_action {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ)
    (u : Fin x.v.size → ℝ) :
    matrix (BoundaryMajoranaTailWord.instructions x b)*observable (reindex x u)*
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ =
      observable (reindex x (actualFoldFrom x.v b u)) := by
  exact flatMap_action x b (BoundaryMajoranaTailData.produce x.v b) (fun _ hp => hp) u

/-- The physical input is the same actual signed array used by the producer. -/
theorem actual_array_action {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) :
    matrix (BoundaryMajoranaTailWord.instructions x b)*
      observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)*
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ =
      observable (reindex x (actualFold x.v b)) := by
  simpa only [reindex_original, actualFoldFrom, actualFold] using
    instructions_action x b (BoundaryMajoranaIdealFold.original x.v)

end

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaActualFold
