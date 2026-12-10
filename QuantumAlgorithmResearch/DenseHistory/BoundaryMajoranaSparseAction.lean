import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseGenerator
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorTable
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HhlAlgorithms.GridExactHHL

/-!
Actual materialized sparse COLUMN-generator action. The constructor reads only
the original finite coefficient arrays and neighboring stored vector entries.
It never constructs or reads SG.table, a semantic matrix, or a recursive
function-valued matrix state. The dense matrix occurs only in the proved
decoding identity. A predecessor is explicitly guarded and out-of-range
successors read zero. All coefficient/time signs remain exact rational data.
No gap, inverse-generator, caller action law, CPU or bit-runtime premise is
used. Empty dimension is total and creates no Fin 0 coordinate.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAction

open Matrix
open BoundaryMajoranaAlgebra (MajoranaIndex)
open scoped BigOperators

abbrev Input := BoundaryMajoranaSparseGenerator.Input

/-- Total lookup of an actual Array-backed vector; no caller accessor. -/
def read {d : ℕ} (u : Vector ℚ d) (j : ℕ) : ℚ :=
  (u.toArray[j]?).getD 0

theorem read_fin {d : ℕ} (u : Vector ℚ d) (i : Fin d) :
    read u i.val = BoundaryMajoranaTaylorTable.vectorView u i := by
  change BoundaryMajoranaTailData.coefficient u.toArray i.val = _
  rw [BoundaryMajoranaTailData.coefficient_eq_getElem _ _
    (by rw [Vector.size_toArray]; exact i.isLt)]
  rfl

theorem read_outside {d : ℕ} (u : Vector ℚ d) (j : ℕ) (hj : d ≤ j) :
    read u j = 0 := by
  apply BoundaryMajoranaTailData.coefficient_outside
  simpa only [Vector.size_toArray] using hj

/-- Exactly one stored output per old coordinate. Even and odd numeric slots
are the actual a_j,b_j ordering. No dense table occurs in this definition. -/
def matvec (x : Input) (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x)) :
    Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x) :=
  Vector.ofFn (fun i =>
    let j := i.val/2
    if i.val%2=0 then
      -2*BoundaryMajoranaSparseGenerator.field x j*read u (2*j+1)+
        (if 0 < j then
          2*BoundaryMajoranaSparseGenerator.bond x (j-1)*read u (2*j-1)
         else 0)
    else
      2*BoundaryMajoranaSparseGenerator.field x j*read u (2*j)-
        2*BoundaryMajoranaSparseGenerator.bond x j*read u (2*j+2))

theorem matvec_size (x : Input) (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x)) :
    (matvec x u).toArray.size = 2*BoundaryMajoranaSparseGenerator.n x :=
  (matvec x u).size_toArray

theorem matvec_even (x : Input) (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x))
    (j : Fin (BoundaryMajoranaSparseGenerator.n x)) :
    BoundaryMajoranaTaylorTable.vectorView (matvec x u)
        (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x)
          (j,false)) =
      -2*BoundaryMajoranaSparseGenerator.field x j.val*read u (2*j.val+1)+
        (if 0 < j.val then
          2*BoundaryMajoranaSparseGenerator.bond x (j.val-1)*read u (2*j.val-1)
         else 0) := by
  simp only [BoundaryMajoranaTaylorTable.vectorView, matvec, Vector.getElem_ofFn]
  have hdiv : 2*j.val/2=j.val := by omega
  have hmod : (2*j.val)%2=0 := by omega
  simp only [BoundaryMajoranaArrayNorm.interleavedEquiv, Equiv.coe_fn_mk,
    Bool.false_eq_true, if_false, if_true, Nat.add_zero, hmod, hdiv]

theorem matvec_odd (x : Input) (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x))
    (j : Fin (BoundaryMajoranaSparseGenerator.n x)) :
    BoundaryMajoranaTaylorTable.vectorView (matvec x u)
        (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x)
          (j,true)) =
      2*BoundaryMajoranaSparseGenerator.field x j.val*read u (2*j.val)-
        2*BoundaryMajoranaSparseGenerator.bond x j.val*read u (2*j.val+2) := by
  simp only [BoundaryMajoranaTaylorTable.vectorView, matvec, Vector.getElem_ofFn]
  have hdiv : (2*j.val+1)/2=j.val := by omega
  have hmod : (2*j.val+1)%2=1 := by omega
  simp only [BoundaryMajoranaArrayNorm.interleavedEquiv, Equiv.coe_fn_mk,
    if_true, hmod, hdiv, show ¬(1:ℕ)=0 by decide, if_false]

private theorem view_pair (x : Input)
    (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x))
    (j : Fin (BoundaryMajoranaSparseGenerator.n x)) (b : Bool) :
    BoundaryMajoranaTaylorTable.vectorView u
        (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x) (j,b)) =
      read u (2*j.val+(if b then 1 else 0)) :=
  (read_fin u _).symm

/-- Proof-side unique predecessor. No Nat subtraction is used without the
positive-index branch in the actual constructor. -/
private theorem sum_predecessor {m : ℕ} (j : Fin m) (f : Fin m → ℚ) :
    (∑ k : Fin m, if k.val+1=j.val then f k else 0) =
      if 0 < j.val then f ⟨j.val-1, by have := j.isLt; omega⟩ else 0 := by
  by_cases hj : 0 < j.val
  · rw [if_pos hj]
    let a : Fin m := ⟨j.val-1, by have := j.isLt; omega⟩
    have he (k : Fin m) : (k.val+1=j.val) ↔ k=a := by
      constructor
      · intro hk
        apply Fin.ext
        change k.val=j.val-1
        omega
      · intro hk
        subst k
        dsimp [a]
        omega
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (by omega)

private theorem sum_successor {m : ℕ} (j : Fin m) (f : Fin m → ℚ) :
    (∑ k : Fin m, if j.val+1=k.val then f k else 0) =
      if hj : j.val+1 < m then f ⟨j.val+1,hj⟩ else 0 := by
  by_cases hj : j.val+1 < m
  · rw [dif_pos hj]
    let a : Fin m := ⟨j.val+1,hj⟩
    have he (k : Fin m) : (j.val+1=k.val) ↔ k=a := by
      constructor
      · intro hk
        exact Fin.ext hk.symm
      · intro hk
        subst k
        rfl
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (by have := k.isLt; omega)

private theorem dense_pair (x : Input)
    (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x))
    (a : MajoranaIndex (BoundaryMajoranaSparseGenerator.n x)) :
    (BoundaryMajoranaTaylorTable.matrixView (BoundaryMajoranaSparseGenerator.table x)*ᵥ
        BoundaryMajoranaTaylorTable.vectorView u)
        (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x) a) =
      ∑ b : MajoranaIndex (BoundaryMajoranaSparseGenerator.n x),
        BoundaryMajoranaSparseGenerator.pairEntry x a b*
          BoundaryMajoranaTaylorTable.vectorView u
            (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x) b) := by
  let e := BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x)
  change (∑ i : Fin (2*BoundaryMajoranaSparseGenerator.n x),
    BoundaryMajoranaSparseGenerator.tableEntry x (e a) i*
      BoundaryMajoranaTaylorTable.vectorView u i) = _
  rw [← e.sum_comp (fun i => BoundaryMajoranaSparseGenerator.tableEntry x (e a) i*
    BoundaryMajoranaTaylorTable.vectorView u i)]
  simp only [e, BoundaryMajoranaSparseGenerator.tableEntry_interleaved]

/-- Complete rational action identity. The actual dense table is proof-side;
the emitted matvec constructs only d output cells and neighbor reads. -/
theorem matvec_eq_mulVec (x : Input)
    (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x)) :
    BoundaryMajoranaTaylorTable.vectorView (matvec x u) =
      BoundaryMajoranaTaylorTable.matrixView (BoundaryMajoranaSparseGenerator.table x)*ᵥ
        BoundaryMajoranaTaylorTable.vectorView u := by
  funext i
  obtain ⟨⟨j,b⟩,rfl⟩ :=
    (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x)).surjective i
  cases b
  · rw [matvec_even, dense_pair, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, BoundaryMajoranaSparseGenerator.pairEntry,
      zero_mul, add_zero]
    simp_rw [add_mul, neg_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sum_predecessor]
    simp only [view_pair, if_true]
    by_cases hj : 0 < j.val
    · rw [if_pos hj, if_pos hj]
      have hidx : 2*(j.val-1)+1=2*j.val-1 := by omega
      rw [hidx]
    · rw [if_neg hj, if_neg hj]
  · rw [matvec_odd, dense_pair, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, BoundaryMajoranaSparseGenerator.pairEntry,
      zero_mul, zero_add]
    simp_rw [sub_mul, ite_mul, zero_mul]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sum_successor]
    simp only [view_pair, Bool.false_eq_true, if_false, Nat.add_zero]
    by_cases hj : j.val+1 < BoundaryMajoranaSparseGenerator.n x
    · rw [dif_pos hj]
      rw [show 2*(j.val+1)=2*j.val+2 by omega]
    · rw [dif_neg hj]
      have hout : 2*BoundaryMajoranaSparseGenerator.n x ≤ 2*j.val+2 := by omega
      rw [read_outside u _ hout, mul_zero, sub_zero]

/-- Semantic real cast of a stored rational vector, only used in proofs. -/
noncomputable def realView {d : ℕ} (u : Vector ℚ d) : Fin d → ℝ :=
  fun i => (BoundaryMajoranaTaylorTable.vectorView u i : ℝ)

theorem real_matvec (x : Input) (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x)) :
    realView (matvec x u) = BoundaryMajoranaSparseGenerator.realMatrix x*ᵥrealView u := by
  funext i
  have hh := congrArg (fun q : ℚ => (q : ℝ)) (congrFun (matvec_eq_mulVec x u) i)
  simpa only [realView, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul,
    BoundaryMajoranaSparseGenerator.realMatrix, BoundaryMajoranaSparseGenerator.tableEntry,
    BoundaryMajoranaTaylorTable.matrixView] using hh

theorem matvec_zero_chain (x : Input)
    (u : Vector ℚ (2*BoundaryMajoranaSparseGenerator.n x))
    (hn : BoundaryMajoranaSparseGenerator.n x = 0) : (matvec x u).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [Vector.size_toArray, hn, mul_zero]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAction
