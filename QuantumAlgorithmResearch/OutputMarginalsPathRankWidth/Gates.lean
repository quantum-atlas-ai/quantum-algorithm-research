import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Reduction

/-! Matrix entries of the gate realization of the shared path construction. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- The normalization of one Hadamard gate, namely `1 / √2`. -/
noncomputable def hadamardScale : ℂ := (Real.sqrt 2 / 2 : ℝ)

/-- The square of the Hadamard normalization is one half. -/
theorem hadamardScale_mul_self : hadamardScale * hadamardScale = (2 : ℂ)⁻¹ := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply Complex.ext
  · simp [hadamardScale, Complex.mul_re, Complex.inv_re]
    nlinarith
  · simp [hadamardScale, Complex.mul_im]

/-- The matrix entry of `H` from one basis bit to another. -/
noncomputable def hadamardEntry (output input : Bit) : ℂ :=
  hadamardScale * bitSign ℂ (output * input)

/-- The diagonal entry of `CZ` on its control and target bits. -/
def czEntry (control target : Bit) : ℂ := bitSign ℂ (control * target)

/-- Conjugating `CZ` by the target Hadamard implements a CNOT on basis states. -/
theorem hadamard_cz_hadamard (control input output : Bit) :
    (∑ z : Bit, hadamardEntry output z * czEntry control z * hadamardEntry z input) =
      if output = control + input then 1 else 0 := by
  change (∑ z : Fin 2, hadamardEntry output z * czEntry control z * hadamardEntry z input) = _
  rw [Fin.sum_univ_two]
  change hadamardEntry output 0 * czEntry control 0 * hadamardEntry 0 input +
      hadamardEntry output 1 * czEntry control 1 * hadamardEntry 1 input = _
  rcases bit_zero_or_one control with rfl | rfl <;>
    rcases bit_zero_or_one input with rfl | rfl <;>
    rcases bit_zero_or_one output with rfl | rfl <;>
    simp [hadamardEntry, czEntry, bitSign, hadamardScale_mul_self] <;> norm_num

/-- Seven `T` gates implement the conjugate phase of one `T` gate. -/
theorem seven_T_phase : omega8 ^ 7 = conj omega8 := by
  rw [show (7 : ℕ) = 3 + 4 by decide, pow_add, omega8_four, mul_neg_one, conj_omega8]

/-- A tensor product of Hadamards, specified by its matrix entries. -/
noncomputable def hadamardLayer {P : Type*} [Fintype P] (output input : Bits P) : ℂ :=
  ∏ i, hadamardEntry (output i) (input i)

/-- The amplitude of the two Hadamard layers surrounding a diagonal phase on zero input. -/
theorem hadamard_sandwich {P : Type*} [Fintype P] [DecidableEq P]
    (phase : Bits P → ℂ) (z : Bits P) :
    (∑ x, hadamardLayer z x * phase x * hadamardLayer x 0) =
      (2 : ℂ)⁻¹ ^ Fintype.card P * ∑ x, phase x * walsh ℂ z x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [hadamardLayer, hadamardEntry, walsh, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Pi.zero_apply, mul_zero, bitSign, ite_true, mul_one]
  change ((hadamardScale ^ Fintype.card P * walsh ℂ z x) * phase x) *
    hadamardScale ^ Fintype.card P =
    (2 : ℂ)⁻¹ ^ Fintype.card P * (phase x * walsh ℂ z x)
  calc
    _ = (hadamardScale * hadamardScale) ^ Fintype.card P * (phase x * walsh ℂ z x) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hadamardScale_mul_self]

/-- Place the observed anchors and the unobserved adjacent rows into one output string. -/
def mergeOutput {V : Type*} (tailSize : V → ℕ) (v : Bits V)
    (u : Bits (Σ i : V, Fin (tailSize i))) : Bits (GroupPort tailSize) :=
  fun i => Fin.cases (v i.1) (fun j => u ⟨i.1, j⟩) i.2

/-- The transpose formula for all port groups, applied to a full output string. -/
def groupedTranspose {V : Type*} (tailSize : V → ℕ) (y : Bits (GroupPort tailSize)) :
    Bits (GroupPort tailSize) :=
  fun i => chainTranspose (fun j => y ⟨i.1, j⟩) i.2

/-- The group suffix scans implement the inverse transpose readout on every output register. -/
theorem groupedTranspose_bijective {V : Type*} (tailSize : V → ℕ) :
    Function.Bijective (groupedTranspose tailSize) := by
  let g (z : Bits (GroupPort tailSize)) (i : GroupPort tailSize) :=
    chainSuffixScan (fun j => z ⟨i.1, j⟩) i.2
  have hl : Function.LeftInverse g (groupedTranspose tailSize) := by
    intro x
    funext i
    exact congrFun (chainTranspose_inverses.1 (fun j => x ⟨i.1, j⟩)) i.2
  have hr : Function.RightInverse g (groupedTranspose tailSize) := by
    intro x
    funext i
    exact congrFun (chainTranspose_inverses.2 (fun j => x ⟨i.1, j⟩)) i.2
  exact ⟨hl.injective, hr.surjective⟩

/-- Pulling a measured output label back through the readout gives exactly its two Walsh factors. -/
theorem groupedTranspose_walsh {V : Type*} [Fintype V] (tailSize : V → ℕ)
    (x : Bits (GroupPort tailSize)) (v : Bits V) (u : Bits (Σ i : V, Fin (tailSize i))) :
    walsh ℂ (groupedTranspose tailSize (mergeOutput tailSize v u)) x =
      walsh ℂ v (anchorMap tailSize x) * walsh ℂ u (parityMap tailSize x) := by
  let y := mergeOutput tailSize v u
  have hp : (∑ i, groupedTranspose tailSize y i * x i) =
      ∑ i, y i * groupedRows tailSize x i := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact (chain_transpose_pairing (fun j => x ⟨i, j⟩) (fun j => y ⟨i, j⟩)).symm
  change walsh ℂ (groupedTranspose tailSize y) x = _
  simp only [walsh, ← bitSign_sum, hp, ← bitSign_add]
  congr 1
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fin.sum_univ_succ, y, mergeOutput, groupedRows, chainRows, anchorMap,
    parityMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_add_distrib]

/-- Three alternating CNOT gates implement a wire swap. -/
theorem swap_by_cnot (a b : Bit) : (a + (a + b), (a + b) + (a + (a + b))) = (b, a) := by
  have h : a + (a + b) = b := by rw [← add_assoc, bit_add_self, zero_add]
  rw [h, add_assoc, bit_add_self, add_zero]

/-- The matrix amplitude of the constructed gate layers and final inverse transpose readout. -/
noncomputable def gateAmplitude {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V]
    {tailSize : V → ℕ} (layout : GroupPort tailSize ≃ P) (phase : Bits P → ℂ) (v : Bits V)
    (u : Bits (Σ i : V, Fin (tailSize i))) : ℂ :=
  let z := groupedTranspose tailSize (mergeOutput tailSize v u)
  ∑ x : Bits P, hadamardLayer z (reindexPath layout x) * phase x *
    hadamardLayer (reindexPath layout x) 0

/-- The physical gate amplitude is the shared representation with its correct common normalization. -/
theorem gateAmplitude_shared {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V]
    {tailSize : V → ℕ} (layout : GroupPort tailSize ≃ P) (phase : Bits P → ℂ) (v : Bits V)
    (u : Bits (Σ i : V, Fin (tailSize i))) :
    gateAmplitude layout phase v u =
      (2 : ℂ)⁻¹ ^ Fintype.card P *
        ∑ x : Bits P, phase x * walsh ℂ v (anchorMap tailSize (reindexPath layout x)) *
          walsh ℂ u (parityMap tailSize (reindexPath layout x)) := by
  classical
  let y := groupedTranspose tailSize (mergeOutput tailSize v u)
  let reindex := Equiv.arrowCongr layout.symm (Equiv.refl Bit)
  change (∑ x : Bits P, hadamardLayer y (reindex x) * phase x * hadamardLayer (reindex x) 0) = _
  rw [← reindex.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [hadamard_sandwich (fun x => phase (reindex.symm x)) y]
  simp only [Fintype.card_congr layout]
  congr 1
  rw [← reindex.sum_comp]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro x _
  change phase x * walsh ℂ y (reindexPath layout x) = _
  rw [groupedTranspose_walsh, mul_assoc]

/-- The gate layers give the shared Born sum for any ordered layout and output prefix. -/
theorem layoutProbability_fromGates {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V]
    [DecidableEq V] {tail : V → ℕ} (layout : GroupPort tail ≃ P) (phase : Bits P → ℂ) (v : Bits V) :
    (∑ u : Bits (Σ i : V, Fin (tail i)),
      gateAmplitude layout phase v u * conj (gateAmplitude layout phase v u)) =
      prefixProbability (layoutObs layout) (layoutUnobs layout) phase
        ((2 : ℂ)⁻¹ ^ Fintype.card P) v := by
  simp only [gateAmplitude_shared, prefixProbability, layoutObs, layoutUnobs,
    AddMonoidHom.comp_apply]

/-- Born measurement of the constructed gate amplitude yields the oracle probability used by the decoder. -/
theorem hardPrefixProbability_fromGates {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (h : ℕ) :
    let layout := groupLayout (@portOwner L R E h) portOwner_surjective
    (∑ u : Bits (Σ i : L ⊕ R, Fin (groupTail (@portOwner L R E h) i)),
      gateAmplitude layout forestPhase 0 u * conj (gateAmplitude layout forestPhase 0 u)) =
        hardPrefixProbability E h :=
  layoutProbability_fromGates (groupLayout (@portOwner L R E h) portOwner_surjective)
    forestPhase 0

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
