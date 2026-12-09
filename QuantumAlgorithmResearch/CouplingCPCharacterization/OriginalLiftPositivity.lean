import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalLiftIteration
set_option backward.isDefEq.respectTransparency false
/-! # Derived Kraus positivity of the same original augmented lift

The Gram coordinates are (site, shared eight-dimensional environment). There
is no output-label tag: fresh quantum label coherences are retained.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder
open General

noncomputable def originalAugmentedGram {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n × Fin 8) (a x : AugmentedConfig G) : ℝ :=
  if a.2 = r.1 then originalGraphGram G r.1 a.1 x.1 r.2 / Real.sqrt n else 0

theorem originalAugmentedGram_identity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b x y : AugmentedConfig G) :
    (∑ r : Fin n × Fin 8, originalAugmentedGram G r a x * originalAugmentedGram G r b y) =
      augmentedGraphCoupling G a b x y := by
  have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  simp only [Fintype.sum_prod_type, originalAugmentedGram, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : a.2 = b.2
  · simp only [augmentedGraphCoupling, if_pos h]
    simp_rw [div_mul_div_comm, ← pow_two, hs, ← Finset.sum_div]
    rw [← originalGraphCoupling_gram, h]
  · simp [h, augmentedGraphCoupling]

/-- Weighted Kraus matrices derived from C and its normalized law. -/
noncomputable def originalAugmentedKraus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (r : Fin n × Fin 8) : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ :=
  fun x a => sourceAmplitude (augmentedGraphStationaryLaw G hn) x /
    sourceAmplitude (augmentedGraphStationaryLaw G hn) a * (originalAugmentedGram G r a x : ℂ)

theorem originalAugmentedKraus_coefficient {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b x y : AugmentedConfig G) :
    (∑ r : Fin n × Fin 8, originalAugmentedKraus G hn r x a * star (originalAugmentedKraus G hn r y b)) =
      sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
        sourceAmplitude (augmentedGraphStationaryLaw G hn) y /
        (sourceAmplitude (augmentedGraphStationaryLaw G hn) a *
          sourceAmplitude (augmentedGraphStationaryLaw G hn) b) *
            (augmentedGraphCoupling G a b x y : ℂ) := by
  rw [← originalAugmentedGram_identity G a b x y]
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [originalAugmentedKraus, star_mul, star_div₀, sourceAmplitude_star,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Literal original lift on every complex matrix, derived as a Kraus sum. -/
theorem original_augmented_lift_kraus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A =
      ∑ r : Fin n × Fin 8,
        originalAugmentedKraus G hn r * A * (originalAugmentedKraus G hn r).conjTranspose := by
  ext x y
  change (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
    sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
      sourceAmplitude (augmentedGraphStationaryLaw G hn) y /
      (sourceAmplitude (augmentedGraphStationaryLaw G hn) a *
        sourceAmplitude (augmentedGraphStationaryLaw G hn) b) *
      (augmentedGraphCoupling G a b x y : ℂ) * A a b) = _
  simp_rw [← originalAugmentedKraus_coefficient G hn]
  simp only [Finset.sum_mul, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem original_augmented_lift_posSemidef {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) :
    (weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A).PosSemidef := by
  rw [original_augmented_lift_kraus]
  apply Matrix.posSemidef_sum
  intro r _
  exact hA.mul_mul_conjTranspose_same _

theorem originalLiftIterate_posSemidef {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) :
    (originalLiftIterate G hn m A).PosSemidef := by
  induction m with
  | zero => exact hA
  | succ m ih => exact original_augmented_lift_posSemidef G hn _ ih

/-- The special initial diagonal is a genuine positive, trace-one matrix;
this statement supplies no efficient preparation algorithm for it. -/
theorem originalGibbsDiagonal_posSemidef {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : (originalGibbsDiagonal G).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro x
  change (0 : ℂ) ≤ (augmentedGraphGibbs G x : ℂ)
  exact_mod_cast (show (0 : ℝ) ≤ augmentedGraphGibbs G x from
    ((augmentedGraphStationaryLaw G hn).positive x).le)

theorem originalDiagonalIterate_density {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) :
    (originalLiftIterate G hn m (originalGibbsDiagonal G)).PosSemidef ∧
      Matrix.trace (originalLiftIterate G hn m (originalGibbsDiagonal G)) = 1 :=
  ⟨originalLiftIterate_posSemidef G hn m _ (originalGibbsDiagonal_posSemidef G hn),
    (originalLiftIterate_trace G hn m _).trans (originalGibbsDiagonal_trace G hn)⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
