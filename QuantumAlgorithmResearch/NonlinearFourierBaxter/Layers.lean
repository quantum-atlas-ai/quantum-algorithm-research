import QuantumAlgorithmResearch.NonlinearFourierBaxter.Frequencies
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Moments
import Mathlib.Data.Fintype.CardEmbedding

open scoped BigOperators
open Finset

namespace L19

noncomputable section

private abbrev LayerWord (m k : ℕ) := (Fin k ⊕ Fin k) → Fin m

private def layerCount {m k : ℕ} (f : Fin k → Fin m) (j : Fin m) :=
  ((univ : Finset (Fin k)).filter fun i => f i = j).card

private theorem layerCount_sum {m k : ℕ} (f : Fin k → Fin m) :
    ∑ j, layerCount f j = k := by
  simpa [layerCount] using (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm

private theorem layerCount_weight {m k : ℕ} (f : Fin k → Fin m) (g : Fin m → ℤ) :
    (∑ j, (layerCount f j : ℤ) * g j) = ∑ i, g (f i) := by
  have h := sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := f)
    (fun _ _ => mem_univ _) g
  simpa [layerCount, nsmul_eq_mul] using h

private theorem layerCount_prod {m k : ℕ} (f : Fin k → Fin m) (g : Fin m → ℂ) :
    (∏ j, g j ^ layerCount f j) = ∏ i, g (f i) := by
  simpa [layerCount] using prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := f)
    (fun _ _ => mem_univ _) g

private def positiveCount {m k : ℕ} (t : LayerWord m k) :=
  layerCount (t ∘ Sum.inl)

private def negativeCount {m k : ℕ} (t : LayerWord m k) :=
  layerCount (t ∘ Sum.inr)

private theorem counts_le_one {m k : ℕ} (t : LayerWord m k) :
    Function.Injective t ↔ ∀ j, positiveCount t j + negativeCount t j ≤ 1 := by
  have hcard (j : Fin m) : positiveCount t j + negativeCount t j =
      ((univ : Finset (Fin k ⊕ Fin k)).filter fun i => t i = j).card := by
    simp only [positiveCount, negativeCount, layerCount, card_filter]
    rw [Fintype.sum_sum_type]
    rfl
  constructor
  · intro h j
    rw [hcard]
    apply card_le_one.mpr
    intro i hi i' hi'
    exact h ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)
  · intro h i i' he
    have hj := card_le_one.mp ((hcard (t i)).symm ▸ h (t i))
    exact hj i (mem_filter.mpr ⟨mem_univ _, rfl⟩) i' (mem_filter.mpr ⟨mem_univ _, he.symm⟩)

private def layerFrequency {m k : ℕ} (h : ℕ) (t : LayerWord m k) : ℤ :=
  ∑ i : Fin k, (momentFrequency h m (t (Sum.inl i)) : ℤ) -
  ∑ i : Fin k, (momentFrequency h m (t (Sum.inr i)) : ℤ)

private theorem layerFrequency_counts {m k : ℕ} (h : ℕ) (t : LayerWord m k) :
    layerFrequency h t = ∑ j, ((positiveCount t j : ℤ) - negativeCount t j) *
      (momentFrequency h m j : ℤ) := by
  simp only [sub_mul, sum_sub_distrib, positiveCount, negativeCount]
  rw [layerCount_weight, layerCount_weight]
  rfl

private theorem matching_counts {m k l h : ℕ} (t : LayerWord m k) (s : LayerWord m l)
    (ht : Function.Injective t) (hl : l ≤ k) (hh : k + l ≤ h)
    (he : layerFrequency h t = layerFrequency h s) :
    k = l ∧ positiveCount t = positiveCount s ∧ negativeCount t = negativeCount s ∧
      Function.Injective s := by
  have hp (j : Fin m) := (counts_le_one t).mp ht j
  have hp_t : (∑ j, positiveCount t j) = k := layerCount_sum _
  have hp_s : (∑ j, positiveCount s j) = l := layerCount_sum _
  have hn_t : (∑ j, negativeCount t j) = k := layerCount_sum _
  have hn_s : (∑ j, negativeCount s j) = l := layerCount_sum _
  have hc := momentFrequency_signed_distinguishes h m (positiveCount t) (negativeCount t)
    (positiveCount s) (negativeCount s)
    (by rw [hp_t, hn_s]; exact hh) (by rw [hn_t, hp_s]; exact hh)
    (by simpa only [layerFrequency_counts] using he)
  have hpos (j : Fin m) : positiveCount t j ≤ positiveCount s j := by
    specialize hp j
    specialize hc j
    omega
  have hneg (j : Fin m) : negativeCount t j ≤ negativeCount s j := by
    specialize hp j
    specialize hc j
    omega
  have hkl : k = l := by
    have hh' := sum_le_sum (s := univ) (fun j _ => hpos j)
    omega
  have hpe : positiveCount t = positiveCount s := by
    funext j
    by_contra hne
    have hj : positiveCount t j < positiveCount s j := lt_of_le_of_ne (hpos j) hne
    have hlt := sum_lt_sum (fun i _ => hpos i) ⟨j, mem_univ _, hj⟩
    omega
  have hne : negativeCount t = negativeCount s := by
    funext j
    by_contra hne
    have hj : negativeCount t j < negativeCount s j := lt_of_le_of_ne (hneg j) hne
    have hlt := sum_lt_sum (fun i _ => hneg i) ⟨j, mem_univ _, hj⟩
    omega
  exact ⟨hkl, hpe, hne, (counts_le_one s).mpr (by simpa only [← hpe, ← hne] using hp)⟩

private def distinctWords (m k : ℕ) : Finset (LayerWord m k) := by
  classical
  exact univ.filter Function.Injective

/-- The selected window of signed sums with (k) positive and (k)
negative, pairwise distinct labels. -/
def spectralLayer (h m k : ℕ) : Finset ℤ :=
  (distinctWords m k).image (layerFrequency h)

private theorem distinctWords_card (m k : ℕ) : (distinctWords m k).card = m.descFactorial (2 * k) := by
  classical
  let e : ((Fin k ⊕ Fin k) ↪ Fin m) ↪ LayerWord m k :=
    ⟨fun f => f, fun f g h => DFunLike.coe_injective h⟩
  have he : distinctWords m k = univ.map e := by
    ext t
    constructor
    · intro ht
      have ht' : Function.Injective t := (mem_filter.mp ht).2
      exact mem_map.mpr ⟨⟨t, ht'⟩, mem_univ _, rfl⟩
    · intro ht
      obtain ⟨f, _, rfl⟩ := mem_map.mp ht
      exact mem_filter.mpr ⟨mem_univ _, f.injective⟩
  rw [he, card_map, card_univ, Fintype.card_embedding_eq]
  simp [two_mul]

/-- The number of frequencies in a selected layer is bounded by the
number of ordered words of the same length. -/
theorem spectralLayer_card_le (h m k : ℕ) : (spectralLayer h m k).card ≤ m ^ (2 * k) := by
  refine card_image_le.trans ((card_le_card (subset_univ (distinctWords m k))).trans_eq ?_)
  simp [Fintype.card_pi, two_mul]

/-- Layers up to order (K) have disjoint frequency supports for the
moment encoding with budget (2K+1). -/
theorem spectralLayer_pairwise (m K : ℕ) :
    ((range (K + 1)) : Set ℕ).PairwiseDisjoint (spectralLayer (2 * K + 1) m) := by
  classical
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro ν hνi hνj
  obtain ⟨t, ht, hti⟩ := mem_image.mp hνi
  obtain ⟨s, hs, hsj⟩ := mem_image.mp hνj
  have htk : Function.Injective t := (mem_filter.mp ht).2
  have hsk : Function.Injective s := (mem_filter.mp hs).2
  have hi' : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rcases le_total j i with h | h
  · exact hne (matching_counts t s htk h (by omega) (hti.trans hsj.symm)).1
  · exact hne (matching_counts s t hsk h (by omega) (hsj.trans hti.symm)).1.symm

/-- The boundary polynomial corresponding to a coefficient on each
moment-encoding frequency. -/
def sparseBoundary (h m : ℕ) (a : Fin m → ℂ) : C(Boundary, ℂ) :=
  ∑ j, a j • fourier (momentFrequency h m j)

private def layerAmplitude {m k : ℕ} (a : Fin m → ℂ) (t : LayerWord m k) : ℂ :=
  (∏ i : Fin k, a (t (Sum.inl i))) * ∏ i : Fin k, star (a (t (Sum.inr i)))

private theorem layerAmplitude_counts {m k : ℕ} (a : Fin m → ℂ) (t s : LayerWord m k)
    (hp : positiveCount t = positiveCount s) (hn : negativeCount t = negativeCount s) :
    layerAmplitude a t = layerAmplitude a s := by
  unfold layerAmplitude
  have hpos (w : LayerWord m k) : (∏ i : Fin k, a (w (Sum.inl i))) =
      ∏ j, a j ^ positiveCount w j := (layerCount_prod (w ∘ Sum.inl) a).symm
  have hneg (w : LayerWord m k) : (∏ i : Fin k, star (a (w (Sum.inr i)))) =
      ∏ j, star (a j) ^ negativeCount w j := (layerCount_prod (w ∘ Sum.inr) (star ∘ a)).symm
  rw [hpos, hpos, hneg, hneg, hp, hn]

private theorem Fourier_tensor {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℂ) :
    (∏ i, a i • (fourier (d i) : C(Boundary, ℂ))) = (∏ i, a i) • fourier (∑ i, d i) := by
  ext z
  simp only [ContinuousMap.prod_apply, ContinuousMap.smul_apply, smul_eq_mul, prod_mul_distrib]
  congr 1
  exact (map_sum (show ℤ →+ Additive ℂ from
    { toFun := fun n => Additive.ofMul (fourier n z)
      map_zero' := fourier_zero
      map_add' := fun _ _ => fourier_add }) _ _).symm

private theorem sparseBoundary_power (h m k : ℕ) (a : Fin m → ℂ) :
    (sparseBoundary h m a * star (sparseBoundary h m a)) ^ k =
      ∑ t : LayerWord m k, layerAmplitude a t • fourier (layerFrequency h t) := by
  classical
  let f : Fin k ⊕ Fin k → Fin m → C(Boundary, ℂ) :=
    Sum.elim (fun _ j => a j • fourier (momentFrequency h m j))
      (fun _ j => star (a j) • fourier (-(momentFrequency h m j : ℤ)))
  have hs : star (sparseBoundary h m a) =
      ∑ j, star (a j) • fourier (-(momentFrequency h m j : ℤ)) := by
    rw [sparseBoundary, star_sum]
    apply sum_congr rfl
    intro j hj
    ext z
    change star (a j * fourier (momentFrequency h m j : ℤ) z) =
      star (a j) * fourier (-(momentFrequency h m j : ℤ)) z
    rw [star_mul, fourier_neg, mul_comm]
    rfl
  have hprod : (sparseBoundary h m a * star (sparseBoundary h m a)) ^ k =
      ∏ i, ∑ j, f i j := by
    rw [Fintype.prod_sum_type, mul_pow, hs]
    simp [f, sparseBoundary]
  rw [hprod, Fintype.prod_sum]
  apply sum_congr rfl
  intro t ht
  let d (i : Fin k ⊕ Fin k) : ℤ :=
    Sum.elim (fun j => (momentFrequency h m (t (Sum.inl j)) : ℤ))
      (fun j => -(momentFrequency h m (t (Sum.inr j)) : ℤ)) i
  let b (i : Fin k ⊕ Fin k) : ℂ :=
    Sum.elim (fun j => a (t (Sum.inl j))) (fun j => star (a (t (Sum.inr j)))) i
  have hf (i : Fin k ⊕ Fin k) : f i (t i) = b i • fourier (d i) := by cases i <;> rfl
  simp_rw [hf]
  rw [Fourier_tensor, Fintype.prod_sum_type, Fintype.sum_sum_type]
  simp [b, d, layerAmplitude, layerFrequency, sum_neg_distrib, sub_eq_add_neg]

private theorem Fourier_sparsePower (h m k : ℕ) (a : Fin m → ℂ) (j : ℤ) :
    fourierCoeff ((sparseBoundary h m a * star (sparseBoundary h m a)) ^ k) j =
      ∑ t ∈ (univ : Finset (LayerWord m k)).filter (fun t => layerFrequency h t = j),
        layerAmplitude a t := by
  classical
  change boundaryCoeff j _ = _
  rw [sparseBoundary_power, map_sum, sum_filter]
  apply sum_congr rfl
  intro t ht
  rw [map_smul]
  change layerAmplitude a t • fourierCoeff (fourier (layerFrequency h t)) j = _
  rw [fourierCoeff_fourier]
  by_cases he : layerFrequency h t = j
  · simp [he]
  · simp [he, Ne.symm he]

private theorem Fourier_neg_circle_pow (j : ℤ) (f : C(Boundary, ℂ)) (k : ℕ) :
    fourierCoeff ((-f) ^ k) j = (-1 : ℂ) ^ k * fourierCoeff (f ^ k) j := by
  change boundaryCoeff j ((-f) ^ k) = (-1 : ℂ) ^ k * boundaryCoeff j (f ^ k)
  have he : (-f) ^ k = (-1 : ℂ) ^ k • (f ^ k) := by
    ext z
    simp only [ContinuousMap.pow_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [← mul_pow, neg_one_mul]
  rw [he, map_smul, smul_eq_mul]

/-- No term from a lower power contributes to an injective layer. -/
theorem sparseFourier_lower_vanish (m K : ℕ) (a : Fin m → ℂ)
    (k : ℕ) (hk : k ≤ K) (j : ℤ) (hj : j ∈ spectralLayer (2 * K + 1) m k)
    (l : ℕ) (hl : l < k) :
    fourierCoeff ((-(sparseBoundary (2 * K + 1) m a *
      star (sparseBoundary (2 * K + 1) m a))) ^ l) j = 0 := by
  classical
  let h := 2 * K + 1
  obtain ⟨t, ht, he⟩ := mem_image.mp hj
  have ht' : Function.Injective t := (mem_filter.mp ht).2
  rw [Fourier_neg_circle_pow, Fourier_sparsePower]
  have hzero : ∑ s ∈ (univ : Finset (LayerWord m l)).filter (fun s => layerFrequency h s = j),
      layerAmplitude a s = 0 := by
    apply sum_eq_zero
    intro s hs
    have hs' := (mem_filter.mp hs).2
    have hkl := (matching_counts t s ht' hl.le (by omega) (he.trans hs'.symm)).1
    omega
  rw [hzero, mul_zero]

/-- With equal coefficient moduli, the leading mass on a selected
layer is exactly the falling-factorial number of distinct words times
the modulus of each word. -/
theorem sparseFourier_leading_mass (m K : ℕ) (a : Fin m → ℂ) (ρ : ℝ)
    (ha : ∀ j, ‖a j‖ = ρ) (k : ℕ) (hk : k ≤ K) :
    (∑ j ∈ spectralLayer (2 * K + 1) m k,
      ‖fourierCoeff ((-(sparseBoundary (2 * K + 1) m a *
        star (sparseBoundary (2 * K + 1) m a))) ^ k) j‖) =
      (m.descFactorial (2 * k) : ℝ) * ρ ^ (2 * k) := by
  classical
  let h := 2 * K + 1
  let G := distinctWords m k
  have hnorm (t : LayerWord m k) : ‖layerAmplitude a t‖ = ρ ^ (2 * k) := by
    simp [layerAmplitude, norm_prod, ha, two_mul, pow_add]
  have hcoeff (j : ℤ) (hj : j ∈ spectralLayer h m k) :
      ‖fourierCoeff ((-(sparseBoundary h m a * star (sparseBoundary h m a))) ^ k) j‖ =
        ∑ _ ∈ G.filter (fun t => layerFrequency h t = j), ρ ^ (2 * k) := by
    obtain ⟨t, ht, he⟩ := mem_image.mp hj
    have ht' : Function.Injective t := (mem_filter.mp ht).2
    have hmatch (s : LayerWord m k) (hs : layerFrequency h s = j) :=
      matching_counts t s ht' le_rfl (by omega) (he.trans hs.symm)
    have hfilter : (univ : Finset (LayerWord m k)).filter (fun s => layerFrequency h s = j) =
        G.filter (fun s => layerFrequency h s = j) := by
      ext s
      simp only [G, distinctWords, mem_filter, mem_univ, true_and]
      exact ⟨fun hs => ⟨(hmatch s hs).2.2.2, hs⟩, And.right⟩
    have hamp (s : LayerWord m k) (hs : s ∈ G.filter (fun s => layerFrequency h s = j)) :
        layerAmplitude a s = layerAmplitude a t := by
      have hm := hmatch s (mem_filter.mp hs).2
      exact layerAmplitude_counts a s t hm.2.1.symm hm.2.2.1.symm
    rw [Fourier_neg_circle_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Fourier_sparsePower, hfilter, sum_congr rfl hamp, sum_const, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast, hnorm]
    simp only [sum_const, nsmul_eq_mul]
  change (∑ j ∈ spectralLayer h m k, _) = _
  rw [sum_congr rfl hcoeff]
  have hm : ∀ t ∈ G, layerFrequency h t ∈ spectralLayer h m k :=
    fun _ ht => mem_image_of_mem _ ht
  rw [sum_fiberwise_of_maps_to (g := layerFrequency h) hm, sum_const]
  simp [G, distinctWords_card, nsmul_eq_mul]

end

end L19
