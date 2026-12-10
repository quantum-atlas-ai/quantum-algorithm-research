module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PivotCliqueAverage
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.AdaptiveSpectral
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ReferenceResistanceMetric
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!

# Conditional variance of a normalized clique draw
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

variable {V : Type} [DecidableEq V] {m w k : ℕ}

/-- View the literal sample's numerator and denominator as a normalized
graph edge on a common ambient coordinate space. -/
noncomputable def normalizedPivotDraw (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (ω : StarSeed (pivotWeights edges v)) :
    Matrix (Fin k) (Fin k) ℝ :=
  (sampleStar (pivotWeights edges v) ω.1 ω.2.val).elim 0 fun e =>
    let u := q (pivotNeighbor edges v e.1) - q (pivotNeighbor edges v e.2.1)
    ((e.2.2.1.toNat : ℝ) / (e.2.2.2.toNat : ℝ)) • vecMulVec u u

private theorem normalizedPivotDraw_symm (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (ω : StarSeed (pivotWeights edges v)) (i j : Fin k) :
    normalizedPivotDraw edges q v ω i j = normalizedPivotDraw edges q v ω j i := by
  unfold normalizedPivotDraw
  cases sampleStar (pivotWeights edges v) ω.1 ω.2.val <;> simp [vecMulVec_apply, mul_comm]

private theorem normalizedClique_symm (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (i j : Fin k) :
    normalizedCliqueMatrix edges q v i j = normalizedCliqueMatrix edges q v j i := by
  simp only [normalizedCliqueMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mul_comm]

/-- In every fixed direction the normalized matrix evaluates the actual
sampled word energy. -/
theorem normalizedPivotDraw_energy (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (ω : StarSeed (pivotWeights edges v)) (z : Fin k → ℝ) :
    realForm (normalizedPivotDraw edges q v ω) z =
      sampledStarEnergy (pivotWeights edges v)
        ((fun u => ∑ j, q u j * z j) ∘ pivotNeighbor edges v) ω.1 ω.2.val := by
  simp only [normalizedPivotDraw, sampledStarEnergy]
  cases sampleStar (pivotWeights edges v) ω.1 ω.2.val
  · simp [realForm, realPair]
  · simp only [Option.elim_some, realForm_smul, realForm_outer, Pi.sub_apply, sub_mul, sum_sub_distrib,
      Function.comp_apply]

/-- The degree times the conditional mean is the exact eliminated clique
matrix. Geometry and the alias-table multiplicities both come from the
literal incidence words. -/
theorem normalizedPivotDraw_sum (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (hTotal : 0 < ((pivotWeights edges v).map BitVec.toNat).sum) :
    let Ω := StarSeed (pivotWeights edges v)
    let degree := (pivotWeights edges v).length
    (∑ ω : Ω, complexify (normalizedPivotDraw edges q v ω)) =
      ((Fintype.card Ω : ℝ) / (degree : ℝ)) • complexify (normalizedCliqueMatrix edges q v) := by
  let Ω := StarSeed (pivotWeights edges v)
  have hm : 0 < (pivotWeights edges v).length := by
    cases h : pivotWeights edges v <;> simp_all
  let : Nonempty Ω := ⟨⟨⟨0, hm⟩, ⟨0, hTotal⟩⟩⟩
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [← complexify_sum, ← complexify_smul]
  apply congrArg complexify
  apply realForm_ext
  · intro i j
    simp only [Matrix.sum_apply, normalizedPivotDraw_symm edges q v _ i j]
  · intro i j
    simp only [Matrix.smul_apply, normalizedClique_symm edges q v i j]
  · intro z
    rw [realForm_sum, realForm_smul, normalizedClique_energy]
    simp only [normalizedPivotDraw_energy]
    have h := sampledStarEnergy_mean (pivotWeights edges v)
      ((fun u => ∑ j, q u j * z j) ∘ pivotNeighbor edges v) hTotal
    unfold seedMean at h
    exact ((div_eq_iff hN).mp h).trans (by ring)

/-- Sampled edge matrices are positive semidefinite. -/
theorem normalizedPivotDraw_psd (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (ω : StarSeed (pivotWeights edges v)) :
    (complexify (normalizedPivotDraw edges q v ω)).PosSemidef := by
  apply complexify_posSemidef _ (normalizedPivotDraw_symm edges q v ω)
  intro z
  rw [normalizedPivotDraw_energy]
  exact (sampledStarEnergy_range _ _ _ _ 0).1

/-- A sampled edge is bounded by the entire current graph. This gives a
conditional second-moment envelope even before a sharper leverage bound. -/
theorem normalizedPivotDraw_le_graph (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (ω : StarSeed (pivotWeights edges v)) :
    complexify (normalizedPivotDraw edges q v ω) ≤ complexify (normalizedGraphMatrix edges q) := by
  rw [Matrix.le_iff, ← complexify_sub]
  apply complexify_posSemidef
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply, normalizedPivotDraw_symm edges q v ω i j]
    simp only [normalizedGraphMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mul_comm]
  · intro z
    let x (u : V) := ∑ j, q u j * z j
    have h := (sampledStarEnergy_range (pivotWeights edges v) (x ∘ pivotNeighbor edges v) ω.1 ω.2.val (x v)).2
    rw [pivot_star_at_center] at h
    rw [realForm_sub, normalizedGraph_energy, normalizedPivotDraw_energy, sub_nonneg]
    refine h.trans ?_
    unfold edgeEnergy
    refine sum_le_sum fun i _ => ?_
    split
    · rfl
    · exact mul_nonneg (edges i).weight_nonneg (sq_nonneg _)

private theorem matrix_square_le_smul (hk : 0 < k) (X : FinMatrix k) (hX : X.PosSemidef)
    (τ : ℝ) (hBound : X ≤ τ • (1 : FinMatrix k)) : X ^ 2 ≤ τ • X := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let H : HermitianMat (Fin k) ℂ := ⟨X, hX.isHermitian⟩
  have hEig (i : Fin k) : H.H.eigenvalues i ≤ τ :=
    (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hX.isHermitian τ).mpr hBound i
  have hC : H.cfc (fun u => u ^ 2) ≤ H.cfc (fun u => τ * u) := by
    rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
    intro i
    rw [sub_nonneg, pow_two]
    exact mul_le_mul_of_nonneg_right (hEig i) (hX.eigenvalues_nonneg i)
  rw [HermitianMat.cfc_pow, HermitianMat.cfc_const_mul_id] at hC
  rw [Matrix.le_iff]
  simpa only [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_pow] using! hC

/-- The raw conditional second moment of the actual clique samples is
bounded by their conditional clique mean times the sample leverage cap. -/
theorem pivot_draw_second_moment (hk : 0 < k) (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (τ : ℝ) (hTotal : 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hBound : ∀ ω, complexify (normalizedPivotDraw edges q v ω) ≤ τ • (1 : FinMatrix k)) :
    let Ω := StarSeed (pivotWeights edges v)
    let degree := (pivotWeights edges v).length
    (∑ ω : Ω, complexify (normalizedPivotDraw edges q v ω) ^ 2) ≤
      (τ * ((Fintype.card Ω : ℝ) / (degree : ℝ))) • complexify (normalizedCliqueMatrix edges q v) := by
  calc
    _ ≤ ∑ ω : StarSeed (pivotWeights edges v), τ • complexify (normalizedPivotDraw edges q v ω) :=
      sum_le_sum fun ω _ => matrix_square_le_smul hk _ (normalizedPivotDraw_psd edges q v ω) τ (hBound ω)
    _ = _ := by rw [← smul_sum, normalizedPivotDraw_sum edges q v hTotal, smul_smul]

/-- Conditional mean of a normalized star, with the true incident count. -/
noncomputable def normalizedPivotMean (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) : FinMatrix k :=
  (1 / ((pivotWeights edges v).length : ℝ)) • complexify (normalizedCliqueMatrix edges q v)

/-- The mean-corrected second moment is bounded by the clique form times
the leverage cap. The factor for the degree many conditional draws is
the actual index-ticket normalization. -/
theorem pivot_centered_variance (hk : 0 < k) (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (v : V) (τ : ℝ) (hTotal : 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hBound : ∀ ω, complexify (normalizedPivotDraw edges q v ω) ≤ τ • (1 : FinMatrix k)) :
    let Ω := StarSeed (pivotWeights edges v)
    let M := normalizedPivotMean edges q v
    (((pivotWeights edges v).length : ℝ) / (Fintype.card Ω : ℝ)) •
      (∑ ω : Ω, (complexify (normalizedPivotDraw edges q v ω) - M) ^ 2) ≤
        τ • complexify (normalizedCliqueMatrix edges q v) := by
  let Ω := StarSeed (pivotWeights edges v)
  let n := (pivotWeights edges v).length
  let N : ℝ := Fintype.card Ω
  let X (ω : Ω) := complexify (normalizedPivotDraw edges q v ω)
  let C := complexify (normalizedCliqueMatrix edges q v)
  let M := normalizedPivotMean edges q v
  have hn : 0 < n := by
    change 0 < (pivotWeights edges v).length
    cases h : pivotWeights edges v <;> simp_all
  let : Nonempty Ω := ⟨⟨⟨0, hn⟩, ⟨0, hTotal⟩⟩⟩
  have hN : 0 < N := by dsimp [N]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ ω, X ω) = N • M := by
    rw [normalizedPivotDraw_sum edges q v hTotal]
    change (N / (n : ℝ)) • C = N • ((1 / (n : ℝ)) • C)
    rw [smul_smul, ← mul_div_assoc, mul_one]
  have hMeanHerm : M.IsHermitian := by
    have hSumHerm : (∑ ω, X ω).IsHermitian :=
      isSelfAdjoint_sum _ fun ω _ => (normalizedPivotDraw_psd edges q v ω).isHermitian
    rw [hsum] at hSumHerm
    have hh := hSumHerm.smul_real N⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hN.ne', one_smul] using hh
  have hSquare : (M ^ 2).PosSemidef := by
    simpa only [hMeanHerm.eq, pow_two] using Matrix.posSemidef_conjTranspose_mul_self M
  have hExpand : (∑ ω, (X ω - M) ^ 2) = (∑ ω, X ω ^ 2) - N • M ^ 2 := by
    have hEach (ω : Ω) : (X ω - M) ^ 2 = X ω ^ 2 - X ω * M - M * X ω + M ^ 2 := by noncomm_ring
    simp only [hEach, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, Matrix.smul_mul,
      Matrix.mul_smul, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← pow_two, N]
    abel
  have hLe : (∑ ω, (X ω - M) ^ 2) ≤ ∑ ω, X ω ^ 2 := by
    rw [hExpand, Matrix.le_iff]
    simpa only [sub_sub_cancel] using hSquare.rsmul hN.le
  calc
    _ ≤ ((n : ℝ) / N) • ((τ * (N / (n : ℝ))) • C) :=
      smul_le_smul_of_nonneg_left
        (hLe.trans (pivot_draw_second_moment hk edges q v τ hTotal hBound)) (div_nonneg hn'.le hN.le)
    _ = _ := by rw [smul_smul]; congr 1; field_simp

/-- Averaging the graph's pivot variances gives the unnormalized
two-incidences bound. After dividing by the eligible count this is the
operator-valued conditional envelope for a uniform next pivot. -/
theorem pivot_variance_sum_le (hk : 0 < k) (edges : Fin m → ConductanceEdge V w)
    (q : V → Fin k → ℝ) (eligible : Finset V) (τ : ℝ) (hτ : 0 ≤ τ)
    (hTotal : ∀ v ∈ eligible, 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hBound : ∀ v ∈ eligible, ∀ ω, complexify (normalizedPivotDraw edges q v ω) ≤ τ • (1 : FinMatrix k)) :
    (∑ v ∈ eligible, (((pivotWeights edges v).length : ℝ) /
      (Fintype.card (StarSeed (pivotWeights edges v)) : ℝ)) •
      (∑ ω, (complexify (normalizedPivotDraw edges q v ω) - normalizedPivotMean edges q v) ^ 2)) ≤
      (2 * τ) • complexify (normalizedGraphMatrix edges q) := by
  calc
    _ ≤ ∑ v ∈ eligible, τ • complexify (normalizedCliqueMatrix edges q v) :=
      sum_le_sum fun v hv => pivot_centered_variance hk edges q v τ (hTotal v hv) (hBound v hv)
    _ ≤ _ := by
      rw [← smul_sum, mul_comm 2, ← smul_smul]
      exact smul_le_smul_of_nonneg_left (normalizedClique_sum_le edges q eligible) hτ

/-- A literal clique sample retains the individual original-graph
leverage cap of its two input occurrences. The proof uses the true
resistance metric and therefore incurs no multiplying factor at a pivot. -/
theorem normalizedPivotDraw_leverage {n m₀ w₀ : ℕ}
    (original : Fin m₀ → ConductanceEdge (Fin n) w₀)
    (edges : Fin m → ConductanceEdge (Fin n) w) (q : Fin n → Fin k → ℝ) (g v : Fin n)
    (L : ℕ) (paths : ∀ s t, ∃ l ≤ L, GroundRoute original s t l) (τ : ℝ) (hτ : 0 ≤ τ)
    (hUnit : ∀ z : Fin k → ℝ, edgeEnergy original (fun u => ∑ j, q u j * z j) ≤ ∑ j, z j ^ 2)
    (hCap : ∀ i, starWordWeight (pivotWeights edges v) i *
      referenceResistance original g (pivotNeighbor edges v i) v ≤ τ)
    (ω : StarSeed (pivotWeights edges v)) :
    complexify (normalizedPivotDraw edges q v ω) ≤ τ • (1 : FinMatrix k) := by
  rw [← complexify_one, ← complexify_smul, Matrix.le_iff, ← complexify_sub]
  apply complexify_posSemidef
  · intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, normalizedPivotDraw_symm edges q v ω i j,
      Matrix.one_apply, eq_comm (a := i) (b := j)]
  · intro z
    rw [realForm_sub, realForm_smul, realForm_one, normalizedPivotDraw_energy, sub_nonneg]
    let weights := pivotWeights edges v
    let neighbor := pivotNeighbor edges v
    let x (u : Fin n) := ∑ j, q u j * z j
    let i := ω.1
    let ticket := ω.2.val
    change sampledStarEnergy weights (x ∘ neighbor) i ticket ≤ τ * ∑ j, z j ^ 2
    unfold sampledStarEnergy sampleStar
    cases h : locateTicket (weights.map BitVec.toNat) ticket with
    | none => exact mul_nonneg hτ (sum_nonneg fun j _ => sq_nonneg _)
    | some raw =>
      let j := raw.cast (List.length_map BitVec.toNat)
      have hj : raw.cast (List.length_map _) = j := rfl
      by_cases hEq : i = j
      · simp only [Option.bind_some, hj, hEq, ↓reduceIte, Option.elim_none]
        exact mul_nonneg hτ (sum_nonneg fun j _ => sq_nonneg _)
      · simp only [Option.bind_some, hj, hEq, ↓reduceIte, Option.elim_some, Function.comp_apply]
        obtain ⟨hNum, hDen⟩ := harmonicWords_exact (weights.get i) (weights.get j)
        rw [hNum, hDen, Nat.cast_mul, Nat.cast_add]
        let a := starWordWeight weights i
        let b := starWordWeight weights j
        let A := harmonicConductance a b
        have hA : 0 ≤ A := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hLev : A * referenceResistance original g (neighbor i) (neighbor j) ≤ τ :=
          referenceHarmonic_leverage original g (neighbor i) v (neighbor j) L paths a b τ
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) hτ (hCap i)
            (by rw [referenceResistance_symm original g v]; exact hCap j)
        change A * (x (neighbor i) - x (neighbor j)) ^ 2 ≤ _
        calc
          _ ≤ A * (referenceResistance original g (neighbor i) (neighbor j) * edgeEnergy original x) :=
            mul_le_mul_of_nonneg_left (reference_voltageDrop_sq original g L (paths g) (neighbor i) (neighbor j) x) hA
          _ ≤ τ * edgeEnergy original x := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hLev (edgeEnergy_nonneg _ _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hUnit z) hτ

/-- The eligible pivots' conditional variance sum, with its sample
leverage bound proved from the original resistance metric. -/
theorem pivot_variance_le_original {n m₀ w₀ : ℕ} (hk : 0 < k)
    (original : Fin m₀ → ConductanceEdge (Fin n) w₀)
    (edges : Fin m → ConductanceEdge (Fin n) w) (q : Fin n → Fin k → ℝ) (g : Fin n)
    (L : ℕ) (paths : ∀ s t, ∃ l ≤ L, GroundRoute original s t l)
    (eligible : Finset (Fin n)) (τ : ℝ) (hτ : 0 ≤ τ)
    (hUnit : ∀ z : Fin k → ℝ, edgeEnergy original (fun u => ∑ j, q u j * z j) ≤ ∑ j, z j ^ 2)
    (hTotal : ∀ v ∈ eligible, 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hCap : ∀ v ∈ eligible, ∀ i, starWordWeight (pivotWeights edges v) i *
      referenceResistance original g (pivotNeighbor edges v i) v ≤ τ) :
    (∑ v ∈ eligible, (((pivotWeights edges v).length : ℝ) /
      (Fintype.card (StarSeed (pivotWeights edges v)) : ℝ)) •
      (∑ ω, (complexify (normalizedPivotDraw edges q v ω) - normalizedPivotMean edges q v) ^ 2)) ≤
      (2 * τ) • complexify (normalizedGraphMatrix edges q) :=
  pivot_variance_sum_le hk edges q eligible τ hτ hTotal
    (fun v hv => normalizedPivotDraw_leverage original edges q g v L paths τ hτ hUnit (hCap v hv))

/-- Averaging over the uniform random choice of pivot divides the graph
envelope by the eligible count. The conditional sum uses the actual
number of independent star draws at each pivot. -/
theorem pivot_variance_uniform_original {n m₀ w₀ : ℕ} (hk : 0 < k)
    (original : Fin m₀ → ConductanceEdge (Fin n) w₀)
    (edges : Fin m → ConductanceEdge (Fin n) w) (q : Fin n → Fin k → ℝ) (g : Fin n)
    (L : ℕ) (paths : ∀ s t, ∃ l ≤ L, GroundRoute original s t l)
    (eligible : Finset (Fin n)) (τ : ℝ) (hτ : 0 ≤ τ)
    (hUnit : ∀ z : Fin k → ℝ, edgeEnergy original (fun u => ∑ j, q u j * z j) ≤ ∑ j, z j ^ 2)
    (hTotal : ∀ v ∈ eligible, 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hCap : ∀ v ∈ eligible, ∀ i, starWordWeight (pivotWeights edges v) i *
      referenceResistance original g (pivotNeighbor edges v i) v ≤ τ) :
    ((eligible.card : ℝ)⁻¹) • (∑ v ∈ eligible, (((pivotWeights edges v).length : ℝ) /
      (Fintype.card (StarSeed (pivotWeights edges v)) : ℝ)) •
      (∑ ω, (complexify (normalizedPivotDraw edges q v ω) - normalizedPivotMean edges q v) ^ 2)) ≤
      (2 * τ / (eligible.card : ℝ)) • complexify (normalizedGraphMatrix edges q) := by
  rw [div_eq_inv_mul, ← smul_smul]
  exact smul_le_smul_of_nonneg_left
    (pivot_variance_le_original hk original edges q g L paths eligible τ hτ hUnit hTotal hCap)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
