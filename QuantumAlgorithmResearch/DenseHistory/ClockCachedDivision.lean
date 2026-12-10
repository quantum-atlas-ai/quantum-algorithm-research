import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import Lean.Elab.Tactic.Omega
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Producer-sharing wrappers for the clock's final ratio. Source equivalence
is to Frozen fbc4011d5f113beeea661dc5cb848ad618642f56.

Only the unsigned/signed division assembly and the outermost ratio kernel are
wrapped. The intended equality is the whole original BooleanDAGWord, including
its graph, every output selector and zero wire, not just its arithmetic value.
The wrappers do not replace recursive splice, the multiplier, Horner generation,
or clockIndexSource; neither stack safety nor complete generator cost is claimed.
Runtime sharing is checked separately in generated code; complete graph
identity alone is not a performance theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.CachedThresholdDivision


/-- Assemble the original masked unsigned graph and its outputs from one supplied
actual DivState. No output callback invokes booleanWordDivProgram or DivPrefix. -/
def unsignedFromState (w : ℕ) (p : BooleanDAGDivState w w) :
    BooleanDAGWord (2*w) (3*w) :=
  let r : Fin (w+1) → Fin (2*w+p.nodes) := fun j =>
    if hj : j.val < w then p.quotient ⟨j.val,hj⟩ else p.nonzero
  let g := booleanDAGSplice p.graph r (booleanWordAndDAG w)
  let out : Fin (3*w) → Fin (2*w+(p.nodes+w)) := fun j =>
    if hj : j.val < w then ⟨2*w+p.nodes+j.val,by omega⟩
    else Fin.castLE (by omega) (p.remainder ⟨j.val-w,by have := j.isLt; omega⟩)
  ⟨p.nodes+w,g,out,Fin.castLE (by omega) p.zero⟩

def cachedUnsigned (w : ℕ) : BooleanDAGWord (2*w) (3*w) :=
  let p := booleanWordDivProgram w
  unsignedFromState w p

theorem cachedUnsigned_nodes (w : ℕ) :
    (cachedUnsigned w).nodes = (booleanWordDivProgram w).nodes+w := by
  rfl

theorem cachedUnsigned_graph (w : ℕ) :
    (cachedUnsigned w).graph = booleanWordDivDAG w := by
  rfl

theorem cachedUnsigned_output (w : ℕ) :
    (cachedUnsigned w).output = booleanWordDivSelect w := by
  rfl

theorem cachedUnsigned_zero (w : ℕ) :
    (cachedUnsigned w).zero = Fin.castLE
      (show 2*w+(booleanWordDivProgram w).nodes ≤ 2*w+((booleanWordDivProgram w).nodes+w) by omega)
      (booleanWordDivProgram w).zero := by
  rfl

/-- Source-faithful signed assembly. One p supplies both u.graph and u.output,
as well as zero/nonzero. The q/r closures read the already-built u/p fields. -/
def cachedSignedDiv (w : ℕ) : BooleanDAGWord (2*w+1) (w+3) :=
  let p := booleanWordDivProgram w
  let u := unsignedFromState w p
  have hu : u.nodes = (booleanWordDivProgram w).nodes+w := rfl
  let n₀ := 0+(p.nodes+w)
  let raw : Fin (2*w) → Fin (2*w+1+0) := fun j => j.castSucc
  let g₀ := booleanDAGSplice (.nil : BooleanDAG (2*w+1) 0) raw u.graph
  let q : Fin w → Fin (2*w+1+n₀) := fun j =>
    booleanSpliceSource raw (u.output ⟨j.val,by have := j.isLt; omega⟩)
  let r : Fin (2*w) → Fin (2*w+1+n₀) := fun j =>
    booleanSpliceSource raw (u.output ⟨w+j.val,by have := j.isLt; omega⟩)
  let zero : Fin (2*w+1+n₀) :=
    booleanSpliceSource raw (Fin.castLE (by dsimp only [p]; omega) p.zero)
  let dnz : Fin (2*w+1+n₀) :=
    booleanSpliceSource raw (Fin.castLE (by dsimp only [p]; omega) p.nonzero)
  let remMap : Fin (2*(2*w)) → Fin (2*w+1+n₀) := fun j =>
    if hj : j.val < 2*w then zero else r ⟨j.val-2*w,by have := j.isLt; omega⟩
  let g₁ := booleanDAGSplice g₀ remMap (booleanWordNonzeroPrefix (2*w) (2*w) (Nat.le_refl _))
  let rnz : Fin (2*w+1+(n₀+(3*(2*w)+1))) :=
    booleanSpliceSource remMap (⟨2*(2*w)+3*(2*w),by omega⟩ : Fin (2*(2*w)+(3*(2*w)+1)))
  let g₂ := g₁.snoc (.conj rnz (Fin.castLE (by dsimp only [n₀,p]; omega) dnz))
  let g₃ := g₂.snoc (.conj ⟨2*w+1+(n₀+(3*(2*w)+1)),by dsimp only [n₀,p]; omega⟩ ⟨2*w,by omega⟩)
  let n₃ := n₀+(3*(2*w)+1)+1+1
  let z : Fin (2*w+1+n₃) := Fin.castLE (by dsimp [n₃]; omega) zero
  let c : Fin (2*w+1+n₃) := ⟨2*w+1+(n₀+(3*(2*w)+1))+1,by dsimp [n₃]; omega⟩
  let left : Fin (w+1) → Fin (2*w+1+n₃) := fun j =>
    if hj : j.val < w then Fin.castLE (by dsimp [n₃]; omega) (q ⟨j.val,hj⟩) else z
  let right : Fin (w+1) → Fin (2*w+1+n₃) := fun j => if j.val = 0 then c else z
  let g := booleanDAGAppendAdder g₃ (w+1) left right
  let out := booleanDAGAppendAdderSelect (w+1) left right
  ⟨n₃+(5*(w+1)+1),g,
    (fun j => if hj : j.val < w+2 then out ⟨j.val,hj⟩ else ⟨2*w,by omega⟩),
    Fin.castLE (by omega) z⟩

/-- Complete returned-word equality is stronger than an arithmetic correctness bridge. -/
theorem cachedSignedDiv_eq (w : ℕ) :
    cachedSignedDiv w = booleanWordSignedDivProgram w := by
  rfl

def cachedRatioProgram (w : ℕ) : BooleanDAGWord (2*w+2) (w+3) :=
  let g : BooleanDAG (2*w+2) 1 := .snoc .nil (.xor ⟨2*w,by omega⟩ ⟨2*w+1,by omega⟩)
  booleanDAGAppendWord g
    (fun j => if hj : j.val < 2*w then ⟨j.val,by omega⟩ else ⟨2*w+2,by omega⟩)
    (cachedSignedDiv w)

theorem cachedRatioProgram_eq (w : ℕ) :
    cachedRatioProgram w = booleanWordSignedRatioProgram w := by
  rfl

/-- Change only a top-level ratio. Every child uses the original frozen compiler. -/
def cachedTopRatio {r : ℕ} (w : ℕ) : (e : BooleanSignedExpr r) →
    BooleanDAGWord (r*(w+1)) (booleanSignedExprWidth w e+1)
  | .ratio a b => booleanSignedProgramBinary (booleanSignedExprProgram w a) (booleanSignedExprProgram w b)
      (cachedRatioProgram (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)))
  | e => booleanSignedExprProgram w e

theorem cachedTopRatio_eq {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) :
    cachedTopRatio w e = booleanSignedExprProgram w e := by
  cases e <;> rfl


end QuantumAlgorithmResearch.DenseHistory.CachedThresholdDivision
