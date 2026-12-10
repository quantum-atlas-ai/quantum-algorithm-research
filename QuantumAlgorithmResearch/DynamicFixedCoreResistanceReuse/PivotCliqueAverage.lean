module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WordStarSpectrum
import Mathlib.Data.List.OfFn

/-!

# The clique sum for a uniformly selected active pivot
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

variable {V : Type} [DecidableEq V] {m w k : ℕ}

/-- An incident occurrence is retained by this filter exactly once.
Diagonal loops have zero graph energy and are omitted. -/
def pivotOccurrences (edges : Fin m → ConductanceEdge V w) (pivot : V) : List (Fin m) :=
  (List.finRange m).filter fun i =>
    let e := edges i
    decide (e.source ≠ e.target ∧ (e.source = pivot ∨ e.target = pivot))

/-- The actual incident conductance words in pivot order. -/
def pivotWeights (edges : Fin m → ConductanceEdge V w) (pivot : V) : List (BitVec w) :=
  (pivotOccurrences edges pivot).map (fun i => (edges i).word)

/-- The endpoint on the far side of the chosen pivot. -/
def farEndpoint (e : ConductanceEdge V w) (pivot : V) : V :=
  if e.source = pivot then e.target else e.source

/-- The neighboring vertex corresponding to a stored word occurrence. -/
def pivotNeighbor (edges : Fin m → ConductanceEdge V w) (pivot : V)
    (i : Fin (pivotWeights edges pivot).length) : V :=
  farEndpoint (edges ((pivotOccurrences edges pivot).get (i.cast (List.length_map _)))) pivot

/-- Each original oriented edge contributes its square energy. -/
noncomputable def oneEdgeEnergy (e : ConductanceEdge V w) (x : V → ℝ) : ℝ :=
  e.weight * (x e.source - x e.target) ^ 2

/-- The incident energy is the sum over the word records actually retained
by the incident occurrence filter. -/
theorem pivot_star_at_center (edges : Fin m → ConductanceEdge V w) (pivot : V) (x : V → ℝ) :
    wordStarEnergy (pivotWeights edges pivot) (x ∘ pivotNeighbor edges pivot) (x pivot) =
      ∑ i, if (edges i).source ≠ (edges i).target ∧
        ((edges i).source = pivot ∨ (edges i).target = pivot)
        then oneEdgeEnergy (edges i) x else 0 := by
  let occ := pivotOccurrences edges pivot
  let weights := pivotWeights edges pivot
  let castIndex : Fin weights.length ≃ Fin occ.length := finCongr (List.length_map _)
  let term (j : Fin occ.length) := oneEdgeEnergy (edges (occ.get j)) x
  have hCast (i : Fin weights.length) : starWordWeight weights i =
      (edges (occ.get (castIndex i))).weight := by
    unfold starWordWeight ConductanceEdge.weight
    rw [List.get_eq_getElem, List.get_eq_getElem]
    unfold weights pivotWeights
    rw [List.getElem_map]
    rfl
  have hEval (i : Fin weights.length) :
      starWordWeight weights i * (x pivot - x (pivotNeighbor edges pivot i)) ^ 2 =
        term (castIndex i) := by
    rw [hCast]
    let j := occ.get (castIndex i)
    have hj : j ∈ occ := List.get_mem _ _
    have hEdges : (edges j).source = pivot ∨ (edges j).target = pivot := by
      dsimp only [occ, pivotOccurrences] at hj
      exact (of_decide_eq_true (List.mem_filter.mp hj).2).2
    change (edges j).weight * (x pivot - x (farEndpoint (edges j) pivot)) ^ 2 = _
    change _ = oneEdgeEnergy (edges j) x
    rcases hEdges with hSource | hTarget
    · rw [oneEdgeEnergy, farEndpoint, ite_eq_left hSource, hSource]
    · by_cases hs : (edges j).source = pivot
      · rw [oneEdgeEnergy, farEndpoint, ite_eq_left hs, hs]
      · rw [oneEdgeEnergy, farEndpoint, ite_eq_right hs, hTarget]
        ring
  unfold wordStarEnergy
  change (∑ i : Fin weights.length, starWordWeight weights i * (x pivot - x (pivotNeighbor edges pivot i)) ^ 2) = _
  rw [Fintype.sum_equiv castIndex _ term hEval]
  have hSum : (∑ j, term j) = (occ.map (fun i => oneEdgeEnergy (edges i) x)).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map occ (fun i => oneEdgeEnergy (edges i) x)
  rw [hSum]
  let p (i : Fin m) : Prop := (edges i).source ≠ (edges i).target ∧
    ((edges i).source = pivot ∨ (edges i).target = pivot)
  have hFilter (xs : List (Fin m)) :
      ((xs.filter fun i => decide (p i)).map fun i => oneEdgeEnergy (edges i) x).sum =
        (xs.map fun i => if p i then oneEdgeEnergy (edges i) x else 0).sum := by
    induction xs with
    | nil => rfl
    | cons i rest ih => by_cases hi : p i <;> simp [hi, ih]
  change (((List.finRange m).filter fun i => decide (p i)).map fun i => oneEdgeEnergy (edges i) x).sum = _
  rw [hFilter, ← List.ofFn_eq_map, List.sum_ofFn]

/-- The Schur form of the star is bounded by its energy with the original
pivot value. This also handles isolated pivots and zero words. -/
theorem pivotClique_le_incident (edges : Fin m → ConductanceEdge V w) (pivot : V) (x : V → ℝ) :
    wordStarMinimum (pivotWeights edges pivot) (x ∘ pivotNeighbor edges pivot) ≤
      wordStarEnergy (pivotWeights edges pivot) (x ∘ pivotNeighbor edges pivot) (x pivot) := by
  let a := starWordWeight (pivotWeights edges pivot)
  let f := x ∘ pivotNeighbor edges pivot
  let W := ∑ i, a i
  have hA (i : Fin (pivotWeights edges pivot).length) : 0 ≤ a i := Nat.cast_nonneg _
  by_cases hW : 0 < W
  · unfold wordStarMinimum wordStarEnergy
    change (∑ i, a i * ((∑ j, a j * f j) / W - f i) ^ 2) ≤ ∑ i, a i * (x pivot - f i) ^ 2
    have hMin := star_complete_square a f hW ((∑ i, a i * f i) / ∑ i, a i)
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hMin
    rw [hMin, star_complete_square a f hW (x pivot)]
    exact le_add_of_nonneg_right (mul_nonneg hW.le (sq_nonneg _))
  · have hZero (i : Fin (pivotWeights edges pivot).length) : a i = 0 := by
      have hTerm : a i ≤ W := single_le_sum (fun j _ => hA j) (mem_univ _)
      exact le_antisymm (hTerm.trans (le_of_not_gt hW)) (hA i)
    have hEnergy (v : ℝ) : wordStarEnergy (pivotWeights edges pivot) f v = 0 := by
      simp only [wordStarEnergy, ← show a = starWordWeight (pivotWeights edges pivot) from rfl,
        hZero, zero_mul, sum_const_zero]
    rw [wordStarMinimum, hEnergy, hEnergy]

/-- Summing exact clique energies over any eligible pivot set charges each
original edge at most at its two endpoints. This is the graph-specific
bound before averaging over a uniformly selected pivot. -/
theorem pivotClique_sum_le (edges : Fin m → ConductanceEdge V w) (eligible : Finset V) (x : V → ℝ) :
    (∑ v ∈ eligible, wordStarMinimum (pivotWeights edges v) (x ∘ pivotNeighbor edges v)) ≤
      2 * edgeEnergy edges x := by
  refine (sum_le_sum fun v _ => pivotClique_le_incident edges v x).trans ?_
  simp only [pivot_star_at_center]
  rw [sum_comm]
  unfold edgeEnergy
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  let e := edges i
  let q := oneEdgeEnergy e x
  have hQ : 0 ≤ q := mul_nonneg e.weight_nonneg (sq_nonneg _)
  change (∑ v ∈ eligible, if e.source ≠ e.target ∧ (e.source = v ∨ e.target = v) then q else 0) ≤ 2 * q
  have hOne (v : V) : (∑ u ∈ eligible, if u = v then q else 0) ≤ q := by
    rw [Finset.sum_ite_eq']
    split <;> [exact le_rfl; exact hQ]
  calc
    _ ≤ ∑ v ∈ eligible, ((if v = e.source then q else 0) + (if v = e.target then q else 0)) := by
      refine sum_le_sum fun v _ => ?_
      by_cases he : e.source = e.target
      · rw [he]
        by_cases hv : v = e.target <;> simp [hv, hQ]
      · by_cases hs : v = e.source <;> by_cases ht : v = e.target <;>
          simp [hs, ht, he, Ne.symm he, eq_comm (a := e.source) (b := v), eq_comm (a := e.target) (b := v)]
    _ ≤ _ := by rw [sum_add_distrib, two_mul]; exact add_le_add (hOne _) (hOne _)

/-- A factored Laplacian in fixed coordinates, including a supplied
normalizing linear map (x(v)=sum_j q(v,j)y_j). -/
noncomputable def normalizedGraphMatrix (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ e, (edges e).weight • vecMulVec (q (edges e).source - q (edges e).target)
    (q (edges e).source - q (edges e).target)

/-- The clique's matrix uses each weighted incidence vector relative to
the star barycentre. It has the same eliminated energy in these coordinates. -/
noncomputable def normalizedCliqueMatrix (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) : Matrix (Fin k) (Fin k) ℝ :=
  let a := starWordWeight (pivotWeights edges v)
  let center j := (∑ i, a i * q (pivotNeighbor edges v i) j) / ∑ i, a i
  ∑ i, a i • vecMulVec (q (pivotNeighbor edges v i) - center) (q (pivotNeighbor edges v i) - center)

omit [DecidableEq V] in
/-- The normalized graph form agrees with its coordinate energy. -/
theorem normalizedGraph_energy (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (z : Fin k → ℝ) :
    realForm (normalizedGraphMatrix edges q) z = edgeEnergy edges (fun v => ∑ j, q v j * z j) := by
  simp only [normalizedGraphMatrix, realForm_sum, realForm_smul, realForm_outer, Pi.sub_apply,
    sub_mul, sum_sub_distrib, edgeEnergy]

/-- The clique matrix has the eliminated quadratic energy in the same
fixed normalized coordinates as the input graph. -/
theorem normalizedClique_energy (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (z : Fin k → ℝ) :
    realForm (normalizedCliqueMatrix edges q v) z =
      wordStarMinimum (pivotWeights edges v) ((fun v => ∑ j, q v j * z j) ∘ pivotNeighbor edges v) := by
  let a := starWordWeight (pivotWeights edges v)
  let neighbor := pivotNeighbor edges v
  let center (j : Fin k) := (∑ i, a i * q (neighbor i) j) / ∑ i, a i
  have hCenter : (∑ j, center j * z j) = (∑ i, a i * ∑ j, q (neighbor i) j * z j) / ∑ i, a i := by
    unfold center
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div]
    congr 1
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [normalizedCliqueMatrix, realForm_sum, realForm_smul, realForm_outer, Pi.sub_apply,
    sub_mul, sum_sub_distrib, wordStarMinimum, wordStarEnergy, Function.comp_apply]
  refine sum_congr rfl fun i _ => ?_
  change a i * ((∑ j, q (neighbor i) j * z j) - ∑ j, center j * z j) ^ 2 = _
  rw [hCenter]
  ring

/-- The averaged clique contribution in fixed coordinates is bounded in
Loewner order by twice the current normalized graph matrix. -/
theorem normalizedClique_sum_le (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (eligible : Finset V) :
    (∑ v ∈ eligible, complexify (normalizedCliqueMatrix edges q v)) ≤
      (2 : ℝ) • complexify (normalizedGraphMatrix edges q) := by
  rw [← complexify_smul, ← complexify_sum, Matrix.le_iff, ← complexify_sub]
  apply complexify_posSemidef
  · intro i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, normalizedGraphMatrix, normalizedCliqueMatrix,
      vecMulVec_apply, mul_comm]
  · intro z
    rw [realForm_sub, realForm_smul, normalizedGraph_energy, realForm_sum, sub_nonneg]
    simpa only [normalizedClique_energy] using pivotClique_sum_le edges eligible (fun v => ∑ j, q v j * z j)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
