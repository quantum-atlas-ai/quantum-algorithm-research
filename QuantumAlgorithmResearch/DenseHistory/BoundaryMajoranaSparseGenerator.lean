import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayNorm
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegral
import Init.Data.Vector.OfFn
import Init.Data.Vector.Lemmas
set_option backward.isDefEq.respectTransparency false
/-!
Actual finite-array column generator for the open-chain Majoranas.
The rational table is Array-backed and tridiagonal in interleaved coordinates:
upper entries are -2h,-2J and lower entries have the opposite signs. Its real
reindexing is proved equal to the actual physical coefficientGenerator=K^T.
No semantic matrix or coefficient-access function is an input to this emitter.

The source is the stored rational singleton at numeric coordinate 1, proved
to be the actual b_0 seed only for n>0. At n=0 the table/source storage is
empty; it is not an invented Majorana seed or the original scalar T*I branch.
The row-bound request B uses two actual max-absolute-value scans exactly as
the Python producer. This file proves their coefficient bounds, not an L2
operator bound, complete ODE accuracy, sparse arithmetic count or CPU theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseGenerator

open Matrix BoundaryMajoranaAlgebra
open scoped BigOperators

structure Input where
  fields : Array ℚ
  bonds : Array ℚ
  bonds_size : bonds.size = fields.size-1

def n (x : Input) : ℕ := x.fields.size

/-- Existing total finite array lookup, never an externally supplied callback. -/
def field (x : Input) (j : ℕ) : ℚ := BoundaryMajoranaTailData.coefficient x.fields j
def bond (x : Input) (j : ℕ) : ℚ := BoundaryMajoranaTailData.coefficient x.bonds j
def fieldsReal (x : Input) (j : ℕ) : ℝ := (field x j : ℝ)
def bondsReal (x : Input) (j : ℕ) : ℝ := (bond x j : ℝ)

theorem field_outside (x : Input) (j : ℕ) (hj : n x ≤ j) : field x j = 0 :=
  BoundaryMajoranaTailData.coefficient_outside x.fields j hj

theorem bond_outside (x : Input) (j : ℕ) (hj : n x-1 ≤ j) : bond x j = 0 := by
  apply BoundaryMajoranaTailData.coefficient_outside
  simpa only [x.bonds_size, n] using hj

/-- Finite signed column entries, with no physical K or real matrix read. -/
def pairEntry (x : Input) : MajoranaIndex (n x) → MajoranaIndex (n x) → ℚ
  | (_, false), (_, false) => 0
  | (j, false), (k, true) =>
      -(if k=j then 2*field x k.val else 0)+
        (if k.val+1=j.val then 2*bond x k.val else 0)
  | (j, true), (k, false) =>
      (if k=j then 2*field x k.val else 0)-
        (if j.val+1=k.val then 2*bond x j.val else 0)
  | (_, true), (_, true) => 0

def table (x : Input) : Vector (Vector ℚ (2*n x)) (2*n x) :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => pairEntry x
    ((BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm i)
    ((BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm j)))

def tableEntry (x : Input) (i j : Fin (2*n x)) : ℚ := (table x)[i.val][j.val]

theorem tableEntry_interleaved (x : Input) (u v : MajoranaIndex (n x)) :
    tableEntry x (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) u)
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) v) = pairEntry x u v := by
  simp only [tableEntry, table, Vector.getElem_ofFn]
  exact congrArg₂ (pairEntry x)
    ((BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm_apply_apply u)
    ((BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm_apply_apply v)

theorem onsite_upper (x : Input) (j : Fin (n x)) :
    tableEntry x (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (j,false))
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (j,true)) = -2*field x j.val := by
  rw [tableEntry_interleaved]
  simp [pairEntry]

theorem onsite_lower (x : Input) (j : Fin (n x)) :
    tableEntry x (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (j,true))
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (j,false)) = 2*field x j.val := by
  rw [tableEntry_interleaved]
  simp [pairEntry]

private theorem bond_right_ne_left {m : ℕ} (j : Fin (m-1)) : bondRight j ≠ bondLeft j := by
  intro he
  have hh := congrArg Fin.val he
  change j.val+1 = j.val at hh
  omega

theorem bond_upper (x : Input) (j : Fin (n x-1)) :
    tableEntry x (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (bondLeft j,true))
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (bondRight j,false)) =
        -2*bond x j.val := by
  rw [tableEntry_interleaved]
  have hnext : (bondLeft j).val+1 = (bondRight j).val := rfl
  simp only [pairEntry, if_neg (bond_right_ne_left j), if_pos hnext, zero_sub, neg_mul]
  rfl

theorem bond_lower (x : Input) (j : Fin (n x-1)) :
    tableEntry x (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (bondRight j,false))
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) (bondLeft j,true)) =
        2*bond x j.val := by
  rw [tableEntry_interleaved]
  have hnext : (bondLeft j).val+1 = (bondRight j).val := rfl
  simp only [pairEntry, if_neg (Ne.symm (bond_right_ne_left j)), if_pos hnext, neg_zero, zero_add]
  rfl

def realMatrix (x : Input) : Matrix (Fin (2*n x)) (Fin (2*n x)) ℝ :=
  fun i j => (tableEntry x i j : ℝ)

/-- Full real decoder identity: COLUMN L is K-transpose, never the row K. -/
theorem realMatrix_reindex (x : Input) :
    Matrix.reindex (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x)).symm (realMatrix x) =
      BoundaryMajoranaFlow.coefficientGenerator (n x) (fieldsReal x) (bondsReal x) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    realMatrix, tableEntry_interleaved, BoundaryMajoranaFlow.coefficientGenerator,
    Matrix.transpose_apply]
  rcases u with ⟨j,b⟩
  rcases v with ⟨k,c⟩
  cases b <;> cases c <;>
    simp only [pairEntry, BoundaryMajoranaGenerator.K_aa, BoundaryMajoranaGenerator.K_bb,
      BoundaryMajoranaGenerator.K_ab, BoundaryMajoranaGenerator.K_ba, fieldsReal, bondsReal]
  all_goals try simp only [Rat.cast_zero]
  all_goals split_ifs <;> push_cast <;> ring

/-- Actual rational source. The empty case evaluates no coordinate. -/
def source (x : Input) : Vector ℚ (2*n x) :=
  Vector.ofFn (fun i => if i.val=1 then 1 else 0)

def realSource (x : Input) : Fin (2*n x) → ℝ := fun i => ((source x)[i.val] : ℝ)

theorem source_reindex (x : Input) (hn : 0 < n x) :
    (fun u : MajoranaIndex (n x) => realSource x
      (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) u)) =
      BoundaryMajoranaIntegral.boundarySeed (n x) hn := by
  let e := BoundaryMajoranaArrayNorm.interleavedEquiv (n x)
  let b0 : MajoranaIndex (n x) := ((⟨0,hn⟩ : Fin (n x)), true)
  have hb : (e b0).val = 1 := rfl
  funext u
  by_cases hu : u=b0
  · subst u
    simp only [realSource,source,Vector.getElem_ofFn]
    change ((if (e b0).val=1 then 1 else 0 : ℚ):ℝ)=_
    rw [if_pos hb]
    simp [BoundaryMajoranaIntegral.boundarySeed,b0]
  · have hi : (e u).val ≠ 1 := by
      intro he
      exact hu (e.injective (Fin.ext (he.trans hb.symm)))
    simp only [realSource,source,Vector.getElem_ofFn]
    change ((if (e u).val=1 then 1 else 0 : ℚ):ℝ)=_
    rw [if_neg hi]
    simp [BoundaryMajoranaIntegral.boundarySeed,
      show u ≠ (((⟨0,hn⟩ : Fin (n x)),true) : MajoranaIndex (n x)) from hu]

theorem table_shape (x : Input) :
    (table x).toArray.size = 2*n x ∧
      ∀ i : Fin (2*n x), ((table x)[i.val]).toArray.size = 2*n x :=
  ⟨(table x).size_toArray, fun i => ((table x)[i.val]).size_toArray⟩

theorem source_zero_chain (x : Input) (hn : n x = 0) : (source x).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [Vector.size_toArray, hn]

/-- Literal separate max scans; no combined-max substitution. -/
def maxAbs (a : Array ℚ) : ℚ := a.toList.foldl (fun m q => max m |q|) 0

def B (x : Input) : ℚ := 2*maxAbs x.fields+2*maxAbs x.bonds

private theorem foldMax_spec (xs : List ℚ) (z : ℚ) :
    z ≤ xs.foldl (fun m q => max m |q|) z ∧
      ∀ q ∈ xs, |q| ≤ xs.foldl (fun m q => max m |q|) z := by
  induction xs generalizing z with
  | nil => exact ⟨le_rfl, by intro q hq; cases hq⟩
  | cons q xs ih =>
    have hh := ih (max z |q|)
    refine ⟨(le_max_left z |q|).trans hh.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with he | hr
    · subst r
      exact (le_max_right z |q|).trans hh.1
    · exact hh.2 r hr

theorem maxAbs_nonneg (a : Array ℚ) : 0 ≤ maxAbs a := (foldMax_spec a.toList 0).1

theorem read_abs_le_maxAbs (a : Array ℚ) (j : ℕ) :
    |BoundaryMajoranaTailData.coefficient a j| ≤ maxAbs a := by
  cases he : a[j]? with
  | none =>
    simpa only [BoundaryMajoranaTailData.coefficient, he, Option.getD_none, abs_zero] using
      maxAbs_nonneg a
  | some q =>
    have hq : q ∈ a.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? he)
    simpa only [BoundaryMajoranaTailData.coefficient, he, Option.getD_some, maxAbs] using
      (foldMax_spec a.toList 0).2 q hq

theorem field_bound (x : Input) (j : ℕ) : |field x j| ≤ maxAbs x.fields := read_abs_le_maxAbs _ _
theorem bond_bound (x : Input) (j : ℕ) : |bond x j| ≤ maxAbs x.bonds := read_abs_le_maxAbs _ _

theorem B_nonneg (x : Input) : 0 ≤ B x := by
  unfold B
  exact add_nonneg (mul_nonneg (by norm_num) (maxAbs_nonneg x.fields))
    (mul_nonneg (by norm_num) (maxAbs_nonneg x.bonds))

theorem maxAbs_empty : maxAbs #[] = 0 := rfl

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseGenerator
