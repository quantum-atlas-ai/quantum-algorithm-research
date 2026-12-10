module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PivotConditionalVariance

/-!

# Prefix error and the stopped random-pivot variance
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

variable {k : ℕ}

/-- Exact factor removed by a pivot. It is computed from the weighted
row of the graph itself, in the original normalized coordinates. -/
noncomputable def pivotFactorMatrix {V : Type} [DecidableEq V] {m w : ℕ}
    (edges : Fin m → ConductanceEdge V w) (q : V → Fin k → ℝ) (v : V) : Matrix (Fin k) (Fin k) ℝ :=
  let words := pivotWeights edges v
  let total := ∑ i, starWordWeight words i
  let u (j : Fin k) := q v j -
    (∑ i, starWordWeight words i * q (pivotNeighbor edges v i) j) / total
  total • vecMulVec u u

theorem pivotFactorMatrix_psd {V : Type} [DecidableEq V] {m w : ℕ}
    (edges : Fin m → ConductanceEdge V w) (q : V → Fin k → ℝ) (v : V) :
    (complexify (pivotFactorMatrix edges q v)).PosSemidef := by
  apply complexify_posSemidef
  · intro i j
    simp only [pivotFactorMatrix, Matrix.smul_apply, vecMulVec_apply, mul_comm]
  · intro z
    simp only [pivotFactorMatrix, realForm_smul, realForm_outer]
    exact mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sq_nonneg _)

/-- The pivot factor is the difference between the star and the exact
Schur clique on every tested potential. -/
theorem pivotFactorMatrix_energy {V : Type} [DecidableEq V] {m w : ℕ}
    (edges : Fin m → ConductanceEdge V w) (q : V → Fin k → ℝ) (v : V)
    (z : Fin k → ℝ) (hPos : 0 < ∑ i, starWordWeight (pivotWeights edges v) i) :
    let x (u : V) := ∑ j, q u j * z j
    realForm (pivotFactorMatrix edges q v) z =
      wordStarEnergy (pivotWeights edges v) (x ∘ pivotNeighbor edges v) (x v) -
        realForm (normalizedCliqueMatrix edges q v) z := by
  let W := pivotWeights edges v
  let a := starWordWeight W
  let aTotal := ∑ i, a i
  let x (u : V) := ∑ j, q u j * z j
  let f := x ∘ pivotNeighbor edges v
  let avg := (∑ i, a i * f i) / aTotal
  have hSquare : wordStarEnergy W f (x v) - wordStarMinimum W f = aTotal * (x v - avg) ^ 2 := by
    unfold wordStarMinimum wordStarEnergy
    rw [star_complete_square a f hPos (x v), star_complete_square a f hPos avg]
    change _ - (_ + aTotal * (avg - avg) ^ 2) = _
    ring
  rw [normalizedClique_energy]
  change realForm (pivotFactorMatrix edges q v) z = wordStarEnergy W f (x v) - wordStarMinimum W f
  rw [hSquare]
  simp only [pivotFactorMatrix, realForm_smul, realForm_outer]
  congr 2
  simp only [sub_mul, sum_sub_distrib, x, avg, aTotal, f, Function.comp_apply]
  congr 1
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc, a]
  rfl

/-- Retained normalized matrices after each pivot, in the original
coordinate system. A factor is the exact rank-one energy removed at a
pivot, before adding the sampled clique. The sampled graph itself
serves as the remainder for the next step. -/
structure SpectralPivotHistory (k : ℕ) where
  graph : ℕ → FinMatrix k
  factor : ℕ → FinMatrix k

namespace SpectralPivotHistory

/-- The sum of pivot replacement errors, including the previously
eliminated coordinates' exact contributions. -/
noncomputable def error (H : SpectralPivotHistory k) (d : ℕ) : FinMatrix k :=
  ∑ i ∈ range d, (H.graph (i + 1) + H.factor i - H.graph i)

theorem error_telescope (H : SpectralPivotHistory k) (d : ℕ) :
    H.error d + H.graph 0 = H.graph d + ∑ i ∈ range d, H.factor i := by
  induction d with
  | zero => simp [error]
  | succ d ih =>
    rw [error, sum_range_succ, sum_range_succ]
    change H.error d + (H.graph (d + 1) + H.factor d - H.graph d) + H.graph 0 =
      H.graph (d + 1) + ((∑ i ∈ range d, H.factor i) + H.factor d)
    calc
      _ = (H.error d + H.graph 0) + (H.graph (d + 1) + H.factor d - H.graph d) := by abel
      _ = _ := by rw [ih]; abel

/-- The matrix bound needed for the next random pivot follows from the
prefix error event and positivity of the eliminated factors. -/
theorem graph_le_of_prefix (H : SpectralPivotHistory k) (d : ℕ)
    (hBase : H.graph 0 ≤ (1 : FinMatrix k)) (ε : ℝ)
    (hError : H.error d ≤ ε • (1 : FinMatrix k))
    (hFactor : ∀ i < d, (H.factor i).PosSemidef) :
    H.graph d ≤ (1 + ε) • (1 : FinMatrix k) := by
  have hPSD : 0 ≤ ∑ i ∈ range d, H.factor i :=
    sum_nonneg (fun i hi => Matrix.nonneg_iff_posSemidef.mpr (hFactor i (mem_range.mp hi)))
  calc
    _ ≤ H.graph d + ∑ i ∈ range d, H.factor i := le_add_of_nonneg_right hPSD
    _ = H.error d + H.graph 0 := (H.error_telescope d).symm
    _ ≤ ε • (1 : FinMatrix k) + 1 := add_le_add hError hBase
    _ = _ := by rw [add_smul, one_smul]; abel

end SpectralPivotHistory

/-- The operator envelope for the next pivot is a scalar on a
successful prefix; its size decreases with the eligible pivot count.
This is the stopped conditional input to the bags-of-dice tail theorem. -/
theorem conditionalVariance_after_history {n m₀ w₀ m w : ℕ} (hk : 0 < k)
    (original : Fin m₀ → ConductanceEdge (Fin n) w₀)
    (edges : Fin m → ConductanceEdge (Fin n) w) (q : Fin n → Fin k → ℝ) (g : Fin n)
    (L : ℕ) (routes : ∀ s t, ∃ l ≤ L, GroundRoute original s t l)
    (eligible : Finset (Fin n)) (τ : ℝ) (hτ : 0 ≤ τ)
    (hUnit : ∀ z : Fin k → ℝ, edgeEnergy original (fun u => ∑ j, q u j * z j) ≤ ∑ j, z j ^ 2)
    (hTotal : ∀ v ∈ eligible, 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hCap : ∀ v ∈ eligible, ∀ i, starWordWeight (pivotWeights edges v) i *
      referenceResistance original g (pivotNeighbor edges v i) v ≤ τ)
    (H : SpectralPivotHistory k) (d : ℕ)
    (hBase : H.graph 0 ≤ (1 : FinMatrix k))
    (hGraph : H.graph d = complexify (normalizedGraphMatrix edges q)) (ε : ℝ)
    (hError : H.error d ≤ ε • (1 : FinMatrix k))
    (hFactor : ∀ i < d, (H.factor i).PosSemidef) :
    ((eligible.card : ℝ)⁻¹) • (∑ v ∈ eligible, (((pivotWeights edges v).length : ℝ) /
      (Fintype.card (StarSeed (pivotWeights edges v)) : ℝ)) •
      (∑ ω, (complexify (normalizedPivotDraw edges q v ω) - normalizedPivotMean edges q v) ^ 2)) ≤
      ((2 * τ / (eligible.card : ℝ)) * (1 + ε)) • (1 : FinMatrix k) := by
  have hGraphBound := H.graph_le_of_prefix d hBase ε hError hFactor
  rw [hGraph] at hGraphBound
  calc
    _ ≤ (2 * τ / (eligible.card : ℝ)) • complexify (normalizedGraphMatrix edges q) :=
      pivot_variance_uniform_original hk original edges q g L routes eligible τ hτ hUnit hTotal hCap
    _ ≤ (2 * τ / (eligible.card : ℝ)) • ((1 + ε) • (1 : FinMatrix k)) :=
      smul_le_smul_of_nonneg_left hGraphBound (by positivity)
    _ = _ := smul_smul _ _ _

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
