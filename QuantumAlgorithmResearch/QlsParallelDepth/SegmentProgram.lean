module

public import QuantumAlgorithmResearch.QlsParallelDepth.BellContraction
public import QuantumAlgorithmResearch.QlsParallelDepth.FourierMass
public import QuantumAlgorithmResearch.QlsParallelDepth.Postselection
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

The SELECT query schedule, its controlled evaluation and the common success block
after the designated Bell checks. A controlled forward or inverse walk call is
charged once for each physical slot, including inactive slots.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SegmentProgram

/-- A query layer invokes one controlled call on each disjoint lane.
Its argument on a lane indexes the step in the unsplit signed power. -/
def selectLayers (width depth : ℕ) : List (Fin width → ℕ) :=
  List.ofFn (fun t : Fin depth => fun i : Fin width => i.val * depth + t.val)

/-- The total calls in a layered program, including every controlled call slot. -/
def querySlots {width : ℕ} : List (Fin width → ℕ) → ℕ
  | [] => 0
  | _ :: rest => width + querySlots rest

private theorem querySlots_exact {width : ℕ} (word : List (Fin width → ℕ)) :
    querySlots word = word.length * width := by
  induction word with
  | nil => simp [querySlots]
  | cons layer rest ih =>
    rw [querySlots, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The generated SELECT word has the stated depth and bounded total query work,
read directly from its list of layers and lane positions. -/
theorem selectLayers_counts (width depth : ℕ) :
    (selectLayers width depth).length = depth ∧ querySlots (selectLayers width depth) = depth * width := by
  simp [selectLayers, querySlots_exact]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Execute a lane's guarded matrix operations, in order, with the inverse walk
used on a negative Fourier label. -/
noncomputable def runLane {width : ℕ} (V : Matrix I I ℂ)
    (word : List (Fin width → ℕ)) (k : ℤ) (lane : Fin width) : Matrix I I ℂ :=
  word.foldl
    (fun acc layer => if layer lane < k.natAbs then (if k < 0 then Vᴴ else V) * acc else acc) 1

/-- The execution multiplies one copy of the corresponding walk per enabled call. -/
theorem runLane_eq_pow {width : ℕ} (V : Matrix I I ℂ) (word : List (Fin width → ℕ))
    (k : ℤ) (i : Fin width) :
    runLane V word k i = (if k < 0 then Vᴴ else V) ^
      (word.filter fun step => step i < k.natAbs).length := by
  let W := if k < 0 then Vᴴ else V
  have h (xs : List (Fin width → ℕ)) (X : Matrix I I ℂ) :
      xs.foldl (fun acc step => if step i < k.natAbs then W * acc else acc) X =
        W ^ (xs.filter fun step => step i < k.natAbs).length * X := by
    induction xs generalizing X with
    | nil => simp
    | cons g gs ih =>
      by_cases hg : g i < k.natAbs
      · simp [hg, ih, pow_succ, Matrix.mul_assoc]
      · simp [hg, ih]
  simpa [runLane, W] using h word (1 : Matrix I I ℂ)

/-- The common number of available lanes covers the largest retained frequency. -/
def laneCount (depth cutoff : ℕ) : ℕ := max 1 ((cutoff + depth - 1) / depth)


/-- The generated slot rectangle covers every retained power and introduces
at most one layer-length of excess query slots. -/
theorem selectLayers_budget (depth cutoff : ℕ) (hd : 0 < depth) :
    let width := laneCount depth cutoff
    cutoff ≤ width * depth ∧
    querySlots (selectLayers width depth) ≤ cutoff + depth := by
  have hcover : cutoff ≤ ((cutoff + depth - 1) / depth) * depth := by
    have hdiv := Nat.mod_add_div (cutoff + depth - 1) depth
    have hmod := Nat.mod_lt (cutoff + depth - 1) hd
    rw [Nat.mul_comm depth] at hdiv
    omega
  have hwork : ((cutoff + depth - 1) / depth) * depth ≤ cutoff + depth :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  dsimp only
  constructor
  · exact hcover.trans (Nat.mul_le_mul_right depth (le_max_right _ _))
  · rw [(selectLayers_counts _ _).2, Nat.mul_comm]
    unfold laneCount
    by_cases hc : 1 ≤ (cutoff + depth - 1) / depth
    · rwa [max_eq_right hc]
    · rw [max_eq_left (Nat.le_of_not_gt (fun hg => hc hg.le)), Nat.one_mul]
      exact Nat.le_add_left _ _

/-- Contract the designated active lanes in their execution order. -/
noncomputable def closeActive : List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | first :: rest =>
    rest.foldl (fun acc M => bellClose (normalizedBellAmp I) M acc) first

/-- Bell contraction in execution order gives the ordered segment product, with
one inverse dimension per actual bridge. -/
theorem closeActive_cons (first : Matrix I I ℂ) (rest : List (Matrix I I ℂ)) :
    closeActive (first :: rest) =
      ((Fintype.card I : ℂ)⁻¹) ^ rest.length • (rest.reverse.prod * first) := by
  induction rest generalizing first with
  | nil => simp [closeActive]
  | cons next rest ih =>
    change closeActive (bellClose (normalizedBellAmp I) next first :: rest) = _
    rw [ih, normalized_bellClose, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ]
    simp [List.reverse_cons, List.prod_append, Matrix.mul_assoc]

/-- The actual success block of one signed-frequency branch, with unused lanes excluded
from the active Bell contractions. -/
noncomputable def branchBlock (V : Matrix I I ℂ) (width depth : ℕ) (k : ℤ) :
    Matrix I I ℂ :=
  closeActive ((List.ofFn (fun i : Fin width => runLane V (selectLayers width depth) k i)).take
    (laneCount depth k.natAbs))

/-- The active PREP mass of one signed-frequency branch before its Bell check. -/
noncomputable def branchWeight (h : ℝ) (u m J : ℕ) (k : ℤ) : ℝ :=
  FilterLcu.windowedCoeff u J (fun j => FourierMass.boxWeight h j) k.natAbs *
    (2 : ℝ) ^ FilterLcu.bellExponent u m k.natAbs

/-- The weighted common success block; the virtual PREP branch has zero block. -/
noncomputable def selectSuccess (V : Matrix I I ℂ) (h : ℝ) (u m J : ℕ) :
    Matrix I I ℂ :=
  ∑ k ∈ Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ),
    (branchWeight h u m J k : ℂ) • branchBlock V (laneCount (u * m) (u * J)) (u * m) k

/-- The signed branch weights and the zero branch have unit total mass, using the
actual normalized squared-sinc base coefficients. -/
theorem branchWeights_normalized (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (u m J : ℕ) (hu : 0 < u) :
    let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
    let total := ∑ k ∈ s, branchWeight h u m J k
    (∀ k, 0 ≤ branchWeight h u m J k) ∧ 0 ≤ 1 - total ∧ total + (1 - total) = 1 := by
  have hbase (k : ℤ) : 0 ≤ FourierMass.boxWeight h k := by
    unfold FourierMass.boxWeight
    exact div_nonneg (sq_nonneg _) hh.le
  dsimp only
  refine ⟨fun k => mul_nonneg
    (FilterLcu.windowedCoeff_bounds u J k.natAbs hu _ (hbase _)).1 (by positivity), ?_, by ring⟩
  apply sub_nonneg.mpr
  refine le_trans ?_ (FourierMass.boxWeight_sum_le_one h hh hh1
    (Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)))
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k.natAbs ≤ u * J := by
    have hm := Finset.mem_Icc.mp hk
    omega
  have heq : FourierMass.boxWeight h (k.natAbs : ℤ) = FourierMass.boxWeight h k := by
    cases k with
    | ofNat n => rfl
    | negSucc n =>
      exact (FourierMass.boxWeight_neg h hh hh1 ((n + 1 : ℕ) : ℤ)).symm
  rw [← heq]
  exact FilterLcu.damped_weight_le_base u m J k.natAbs hu hk' (hbase _)
    (FilterLcu.windowedCoeff_bounds u J k.natAbs hu _ (hbase _)).2

/-- The query resource bound and the normalized output guarantee refer to the
same scheduled success block. The matrix approximation premise is the remaining
connection from the ideal spectral filter to this implementation. -/
theorem select_postselection (V T ρ σ : Matrix I I ℂ)
    (h : ℝ) (u m J : ℕ) {ε mass overlap : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hC : ‖selectSuccess V h u m J‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (hρ : ρ.traceNorm = 1) (hσ : σ.traceNorm = 1)
    (herror : ‖selectSuccess V h u m J - T‖ ≤ ε / 128)
    (hmass : 1 / 2 ≤ mass) (hoverlap : 1 / 2 ≤ overlap)
    (hidealMass : Postselection.successMass T ρ = mass ^ 2 * overlap)
    (hideal : Postselection.successOutput T ρ = (Postselection.successMass T ρ : ℂ) • σ) :
    let word := selectLayers (laneCount (u * m) (u * J)) (u * m)
    let C := selectSuccess V h u m J
    word.length = u * m ∧ querySlots word = u * m * laneCount (u * m) (u * J) ∧
      1 / 10 ≤ Postselection.successMass C ρ ∧
      2 / 3 ≤ 1 - (1 - Postselection.successMass C ρ) ^ 12 ∧
      (Postselection.successState C ρ - σ).traceNorm / 2 ≤ ε := by
  obtain ⟨hdepth, hwork⟩ := selectLayers_counts (laneCount (u * m) (u * J)) (u * m)
  exact ⟨hdepth, hwork,
    Postselection.filter_postselection _ T ρ σ hε0 hε hC hT hρ hσ herror hmass hoverlap
      hidealMass hideal⟩

end QuantumAlgorithmResearch.QlsParallelDepth.SegmentProgram
