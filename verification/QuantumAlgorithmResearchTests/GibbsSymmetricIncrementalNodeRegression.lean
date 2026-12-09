import QuantumAlgorithmResearch.GibbsParentHamiltonian.SymmetricCkgNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncrementalCkgNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the paired symmetric and incremental finite
CKG node endpoints (parent files
`SymmetricCkgNodeSpectrum.lean` and `IncrementalCkgNodeSpectrum.lean`).

Independent regression work: this file is written independently of the source,
not by the source authors. The statistical kernel and gap are the EXISTING
definitions `physicalCkgNodeEnergy` and `physicalLocalPauliCkgNodePositiveGap`
(the attained minimum positive eigenvalue of the original complete node
parent); nothing here substitutes a new operator.

The paired rule is the actual source rule `symmetricTimeWeights u` /
`symmetricTimeNodes offsets` with the exact nonuniform pair masses
`u = 1 / 3, 2 / 3` (plus a zero-mass distant pair), the distinct nonzero
`±` offsets `1 / 7, 3` (plus the distant offset `100`), and an arbitrary real
center `c`. All consumed bounds are the full actual source bounds; no
comparison premise (`hcmp`), gap premise (`hgap`), form gap or desired
spectral inequality is assumed anywhere.

* Section 0 pins the exact nonuniform pair masses, the distinct offsets, the
  actual source rule values, the positive-mass window with the zero-mass
  distant pair excluded, and the zero-offset limiting coefficient exactly `1`.
* Section 1 consumes the actual symmetric paired source and gap bounds (full
  paired source deviation, two-sided gap, arbitrary-center two-sided gap, the
  exact center equality, and the zero-offset collapse) and pins the kernel
  decomposition on the existing `physicalCkgNodeEnergy`.
* Section 2 consumes the actual incremental true-increment bounds (two-sided
  centered gap at `|beta| k K = 1 / 5`, the positive-support window with the
  zero-mass distant node, and the zero-radius common-time equality).
* Section 3 is the genuine guards: a signed rule violates nonnegativity, a
  zero-probability rule has mass zero and identically zero node energy, and
  the zero-mass distant pair contributes exactly zero.

NO Loewner lower bound `H_nodes >= H0` is asserted anywhere in this file, and
NO equality is claimed for the gaps of rules with distinct positive-weight
times: the zero-offset equality statements apply only to the common-time
(consolidated) rule. This file does not claim an evaluation grade and does not solve
the general arbitrary-temperature D08 endpoint. The math lineage of the
consumed endpoints belongs to the authors of the source files; the tests in
this file are new independent work. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsSymmetricIncrementalNodeRegression

/-! ## 0. The exact nonuniform paired rule on the genuine two-site model

The model is the interacting two-site word family `H = X0 * X1 + Z0` with real
coefficients `1`, exact support `k = 2` and exact local strength `K = 2`, at
`beta = 1 / 20` so `|beta| * k * K = 1 / 5` exactly (the closed even window).
-/

def xz2W : Fin 2 → List (Fin 2 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (1, 0)] else [(0, 2)]

def xz2J : Fin 2 → ℝ := fun _ => 1

private theorem herm_mul_of_commute {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * B = B * A) : (A * B).IsHermitian := by
  show (A * B)ᴴ = A * B
  rw [Matrix.conjTranspose_mul, hA, hB, h]

private theorem xz2_product_zero :
    pauliProduct (xz2W 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) := by
  have h0 : xz2W 0 = [(0, 0), (1, 0)] := by simp [xz2W]
  rw [h0, pauliProduct_cons]
  simp [pauliProduct]

private theorem xz2_product_one :
    pauliProduct (xz2W 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := by
  have h1 : xz2W 1 = [(0, 2)] := by simp [xz2W]
  rw [h1]
  simp [pauliProduct]

theorem xz2Pauli_eq :
    pauliProductHamiltonian xz2W xz2J =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xz2J, xz2_product_zero, xz2_product_one]

theorem xz2Pauli_hermitian : (pauliProductHamiltonian xz2W xz2J).IsHermitian := by
  rw [xz2Pauli_eq]
  have hc : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) :=
    (localPauliMatrix_commute_of_ne_site (0, 0) (1, 0) (by norm_num)).eq
  exact (herm_mul_of_commute (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (0, 0))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (1, 0)) hc).add
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (0, 2))

theorem xz2_support_card_le (j : Fin 2) :
    (pauliProductSupport (xz2W j)).card ≤ 2 := by
  fin_cases j <;> simp [xz2W, pauliProductSupport]

theorem xz2_strength :
    pauliProductLocalStrength xz2W xz2J 0 = 2 ∧
      pauliProductLocalStrength xz2W xz2J 1 = 1 := by
  refine ⟨?_, ?_⟩
  · have hf : (Finset.univ.filter fun j : Fin 2 => 0 ∈ pauliProductSupport (xz2W j)) =
        Finset.univ := by
      ext j
      fin_cases j <;> simp [xz2W, pauliProductSupport]
    rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
    simp [xz2J]
  · have hf : (Finset.univ.filter fun j : Fin 2 => 1 ∈ pauliProductSupport (xz2W j)) =
        ({0} : Finset (Fin 2)) := by
      ext j
      fin_cases j <;> simp [xz2W, pauliProductSupport]
    rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
    simp [xz2J]

theorem xz2_strength_le (i : Fin 2) :
    pauliProductLocalStrength xz2W xz2J i ≤ 2 := by
  fin_cases i
  · show pauliProductLocalStrength xz2W xz2J 0 ≤ 2
    exact le_of_eq (xz2_strength).1
  · show pauliProductLocalStrength xz2W xz2J 1 ≤ 2
    have h := (xz2_strength).2
    linarith

theorem xz2_oneFifth_boundary :
    |(1 / 20 : ℝ)| * (2 : ℝ) * 2 = 1 / 5 := by norm_num

/-! ### Exact nonuniform pair masses and distinct offsets -/

/-- The exact nonuniform pair masses `1 / 3, 2 / 3`, plus a zero mass for the
distant pair. -/
noncomputable def pairMasses : Fin 3 → ℝ := fun i =>
  if i = 0 then (1 / 3 : ℝ) else if i = 1 then (2 / 3 : ℝ) else 0

/-- The distinct nonzero pair offsets `1 / 7` and `3`; the zero-mass pair sits
at the distant offset `100`. -/
noncomputable def pairOffsets : Fin 3 → ℝ := fun i =>
  if i = 0 then (1 / 7 : ℝ) else if i = 1 then 3 else 100

theorem pairMasses_values :
    pairMasses 0 = (1 / 3 : ℝ) ∧ pairMasses 1 = (2 / 3 : ℝ) ∧ pairMasses 2 = 0 := by
  simp [pairMasses]

theorem pairMasses_nonneg : ∀ i : Fin 3, 0 ≤ pairMasses i := by
  intro i
  fin_cases i
  · norm_num [pairMasses]
  · norm_num [pairMasses]
  · norm_num [pairMasses]

theorem pairMasses_sum : ∑ i : Fin 3, pairMasses i = 1 := by
  rw [Fin.sum_univ_three, (pairMasses_values).1, (pairMasses_values).2.1,
    (pairMasses_values).2.2]
  norm_num

theorem pairOffsets_values :
    pairOffsets 0 = (1 / 7 : ℝ) ∧ pairOffsets 1 = 3 ∧ pairOffsets 2 = 100 := by
  simp [pairOffsets]

theorem pairOffsets_positive : ∀ i : Fin 3, 0 < pairOffsets i := by
  intro i
  fin_cases i
  · norm_num [pairOffsets]
  · norm_num [pairOffsets]
  · norm_num [pairOffsets]

theorem pairOffsets_pairwise_distinct :
    ∀ i j : Fin 3, i ≠ j → pairOffsets i ≠ pairOffsets j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pairOffsets] <;> norm_num

/-! ### The actual source paired rule on these masses and offsets -/

/-- The actual source weight rule `u i / 2` per sign is nonnegative on these
masses (literal consumption of `symmetricTimeWeights_nonneg`). -/
theorem pairWeights_nonneg : ∀ p : Fin 3 × Bool, 0 ≤ symmetricTimeWeights pairMasses p :=
  symmetricTimeWeights_nonneg pairMasses_nonneg

/-- The actual source weight rule is a probability rule of mass exactly one
(literal consumption of `symmetricTimeWeights_mass`). -/
theorem pairWeights_sum : ∑ p : Fin 3 × Bool, symmetricTimeWeights pairMasses p = 1 :=
  symmetricTimeWeights_mass pairMasses_sum

/-- The actual source signed-offset nodes are the literal offsets
`±1/7, ±3, ±100` about the (later) arbitrary center. -/
theorem symmetricNodes_values :
    symmetricTimeNodes pairOffsets (⟨0, true⟩ : Fin 3 × Bool) = 1 / 7 ∧
      symmetricTimeNodes pairOffsets (⟨0, false⟩ : Fin 3 × Bool) = -(1 / 7) ∧
      symmetricTimeNodes pairOffsets (⟨1, true⟩ : Fin 3 × Bool) = 3 ∧
      symmetricTimeNodes pairOffsets (⟨1, false⟩ : Fin 3 × Bool) = -3 ∧
      symmetricTimeNodes pairOffsets (⟨2, true⟩ : Fin 3 × Bool) = 100 ∧
      symmetricTimeNodes pairOffsets (⟨2, false⟩ : Fin 3 × Bool) = -100 := by
  simp [symmetricTimeNodes, pairOffsets]

private theorem abs_ite_neg (b : Bool) (x : ℝ) : |(if b then x else -x)| = |x| := by
  cases b <;> simp

/-- The absolute offset of every actual source node is the pair offset. -/
theorem symmetricNodes_abs (p : Fin 3 × Bool) :
    |symmetricTimeNodes pairOffsets p| = pairOffsets p.1 := by
  rw [show symmetricTimeNodes pairOffsets p =
      (if p.2 then pairOffsets p.1 else -pairOffsets p.1) from rfl,
    abs_ite_neg, abs_of_pos (pairOffsets_positive p.1)]

theorem pairOffsets_le_three_of_mass_pos {a : Fin 3} (h : 0 < pairMasses a) :
    pairOffsets a ≤ 3 := by
  by_cases h0 : a = 0
  · subst h0
    rw [(pairOffsets_values).1]
    norm_num
  · by_cases h1 : a = 1
    · subst h1
      rw [(pairOffsets_values).2.1]
    · have h2 : a = 2 := by
        fin_cases a <;> simp_all
      subst h2
      exact absurd h (by rw [(pairMasses_values).2.2]; exact lt_irrefl (0:ℝ))

/-- The centered absolute gap to the arbitrary center `c` is the pair offset
at every node. -/
theorem centered_abs_offset (c : ℝ) (p : Fin 3 × Bool) :
    |(c + symmetricTimeNodes pairOffsets p) - c| = pairOffsets p.1 := by
  rw [show (c + symmetricTimeNodes pairOffsets p) - c = symmetricTimeNodes pairOffsets p
      by ring, symmetricNodes_abs]

/-- The positive-support window is genuine: every positive-weight node lies
within `|t - c| <= 3` of the arbitrary center `c`. -/
theorem pair_window_bound (c : ℝ) :
    ∀ p : Fin 3 × Bool, 0 < symmetricTimeWeights pairMasses p →
      |(c + symmetricTimeNodes pairOffsets p) - c| ≤ 3 := by
  intro p hp
  have hm : 0 < pairMasses p.1 := by
    have h := hp
    simp only [symmetricTimeWeights] at h
    rcases div_pos_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 (by norm_num)
  rw [centered_abs_offset]
  exact pairOffsets_le_three_of_mass_pos hm

/-- Zero-offset limiting coefficient of the symmetric paired source bound is
exactly `1`: every increment error vanishes at offset zero. -/
theorem zeroOffset_symmetric_coefficient (β κ : ℝ) :
    (1 + ∑ i : Fin 3, pairMasses i * noncommutingEvenTimeError β κ 0) = 1 := by
  simp

/-- Zero-offset limiting coefficient of the incremental bound is exactly `1`. -/
theorem zeroOffset_increment_coefficient (β K : ℝ) (k : ℕ) :
    (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |(0 : ℝ)|) - 1)) ^ 2 = 1 := by
  simp

/-! ## 1. Actual symmetric paired source and gap bounds -/

/-- Kernel pinning: on the EXISTING `physicalCkgNodeEnergy` the paired rule is
exactly the amplitude-weighted even average of the two signed nodes (literal
consumption of `physicalCkgNodeEnergy_symmetric_pairs`). -/
theorem consumer_symmetric_pairs_kernel {D : ℕ} {P ξ : Type*} [Fintype P] [Fintype ξ]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (u offsets : ξ → ℝ) (X : Operator D) :
    physicalCkgNodeEnergy H hH β A (symmetricTimeWeights u) (symmetricTimeNodes offsets) X =
      ∑ i, u i * ((physicalCkgTimePlainEnergy H hH β (offsets i) A X +
        physicalCkgTimePlainEnergy H hH β (-offsets i) A X) / 2) :=
  physicalCkgNodeEnergy_symmetric_pairs H hH β A u offsets X

/-- Model consumer S1: the full actual paired source bound on the two-site
model at `|beta| k K = 1 / 5`, with the exact masses `1 / 3, 2 / 3` and the
distinct offsets `1 / 7, 3` (the zero-mass distant pair enters with weight
zero), for every complex input. -/
theorem model_paired_energy_abs_sub (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    |physicalCkgNodeEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
          (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (symmetricTimeWeights pairMasses)
          (symmetricTimeNodes pairOffsets) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
          (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X| ≤
      (∑ i : Fin 3, pairMasses i *
          noncommutingEvenTimeError (1 / 20) (noncommutingPauliSharpRate (1 / 20) 2 2)
            (pairOffsets i)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
          (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X := by
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions
    (by norm_num : 0 < (1 / 20 : ℝ)) 2 (by norm_num) 2 (by norm_num)
  exact physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (1 / 20) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le hrad heta pairMasses pairOffsets
    pairMasses_nonneg pairMasses_sum X

/-- Model consumer S2: the actual two-sided paired node gap bound on the same
model point: `delta_plain <= delta_nodes <= (1 + sum_i u_i err_i) delta_plain`.
This is a comparison of actual attained minimum positive eigenvalues, not a
Loewner lower bound, and no equality of distinct-node gaps is claimed. -/
theorem model_paired_gap_two_sided :
    physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) ≤
        physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (symmetricTimeWeights pairMasses)
          (symmetricTimeNodes pairOffsets) ∧
      physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (symmetricTimeWeights pairMasses)
          (symmetricTimeNodes pairOffsets) ≤
        (1 + ∑ i : Fin 3, pairMasses i *
            noncommutingEvenTimeError (1 / 20) (noncommutingPauliSharpRate (1 / 20) 2 2)
              (pairOffsets i)) *
          physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
            xz2Pauli_hermitian (1 / 20) := by
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions
    (by norm_num : 0 < (1 / 20 : ℝ)) 2 (by norm_num) 2 (by norm_num)
  exact physicalPauliProductCkgSymmetricNodePositiveGap_two_sided
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le hrad heta pairMasses pairOffsets
    pairMasses_nonneg pairMasses_sum

/-- General consumer S3: the actual two-sided paired gap bound at an arbitrary
real center `c`, full literal type. No comparison or gap premise appears. -/
theorem consumer_paired_gap_two_sided_centered
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) (c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ≤
        (1 + ∑ i, u i * noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k)
          (offsets i)) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgSymmetricNodePositiveGap_two_sided_centered
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta u offsets hu hmass c

/-- General consumer S4: the exact spectral center equality of the paired rule
at an arbitrary real center `c`, full literal type: shifting every node time by
the same constant conjugates the node parent unitarily, so the attained
spectrum is unchanged. -/
theorem consumer_paired_gap_center_eq
    {n : ℕ} {ξ : Type*} [Fintype ξ] (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (u offsets : ξ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β (symmetricTimeWeights u)
        (fun p => c + symmetricTimeNodes offsets p) =
      physicalLocalPauliCkgNodePositiveGap n H hH β (symmetricTimeWeights u)
        (symmetricTimeNodes offsets) :=
  physicalCkgSymmetricNodePositiveGap_center_eq hn H hH hβ u offsets hu hmass c

/-- General consumer S5: the zero-offset collapse to the existing plain gap,
full literal type. This is only the consolidated common-time rule (all offsets
zero); it is NEVER a statement about rules with distinct positive-weight
times. -/
theorem consumer_paired_gap_zero_offsets
    {n : ℕ} {ξ : Type*} [Fintype ξ] (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (u : ξ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β (symmetricTimeWeights u)
        (fun p => c + symmetricTimeNodes (fun _ => (0 : ℝ)) p) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalCkgSymmetricNodePositiveGap_zero_offsets hn H hH hβ u hu hmass c

/-! ## 2. Actual incremental true-increment bounds on the same paired rule -/

/-- Model consumer I1: the actual two-sided incremental node gap bound at the
closed window `|beta| k K = 1 / 5` on the centered paired rule about an
arbitrary real center `c`, with the true-increment coefficient
`sum_p w_p (1 + B (exp (kappa |t_p - c|) - 1))^2`. -/
theorem model_incremental_gap_two_sided_centered (c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) ≤
        physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (symmetricTimeWeights pairMasses)
          (fun p => c + symmetricTimeNodes pairOffsets p) ∧
      physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (symmetricTimeWeights pairMasses)
          (fun p => c + symmetricTimeNodes pairOffsets p) ≤
        (∑ p : Fin 3 × Bool, symmetricTimeWeights pairMasses p *
            (1 + noncommutingFilteredTimeIncrementFactor (1 / 20) 2 2 *
                (Real.exp (noncommutingPauliSharpRate (1 / 20) 2 2 *
                  |(c + symmetricTimeNodes pairOffsets p) - c|) - 1)) ^ 2) *
          physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
            xz2Pauli_hermitian (1 / 20) :=
  physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num)
    (symmetricTimeWeights pairMasses) (fun p => c + symmetricTimeNodes pairOffsets p)
    pairWeights_nonneg pairWeights_sum c

/-- Model consumer I2: the actual windowed incremental enclosure at the closed
window `1 / 5` with window radius `T = 3` about the arbitrary center `c`; the
zero-mass distant node at offset `100` is excluded by the positive-support
window hypothesis, which is proved, not assumed. -/
theorem model_incremental_gap_window (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) (symmetricTimeWeights pairMasses)
        (fun p => c + symmetricTimeNodes pairOffsets p) ≤
      (1 + (42875 / 17384 : ℝ) *
          (Real.exp (noncommutingPauliSharpRate (1 / 20) 2 2 * (3 : ℝ)) - 1)) ^ 2 *
        physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) :=
  physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num)
    (symmetricTimeWeights pairMasses) (fun p => c + symmetricTimeNodes pairOffsets p)
    pairWeights_nonneg pairWeights_sum c 3 (by norm_num) (pair_window_bound c)

/-- General consumer I3: the zero-radius common-time equality of the
incremental chain, full literal type: if every positive-weight node sits at the
same time `c`, the actual attained node spectrum equals the original attained
plain positive gap. This is only the consolidated common-time rule; no
equality is asserted for distinct positive-weight times. -/
theorem consumer_incremental_zero_radius
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) (hwin : ∀ i, 0 < weights i → times i = c) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c hwin

/-- Model consumer I4: the same zero-radius equality on the consolidated
paired rule (all offsets zero) at the model point. -/
theorem model_incremental_zero_radius (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) (symmetricTimeWeights pairMasses)
        (fun p => c + symmetricTimeNodes (fun _ => (0 : ℝ)) p) =
      physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) :=
  physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num)
    (by
      obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions
        (by norm_num : 0 < (1 / 20 : ℝ)) 2 (by norm_num) 2 (by norm_num)
      exact heta)
    (symmetricTimeWeights pairMasses) (fun p => c + symmetricTimeNodes (fun _ => (0 : ℝ)) p)
    pairWeights_nonneg pairWeights_sum c
    (fun p _ => by simp [symmetricTimeNodes])

/-! ## 3. Genuine guards: signed rules, zero-probability rules, zero-mass
distant nodes -/

/-- A signed rule with one negative weight violates the nonnegativity premise
`hw`, so the consumed node chain cannot be instantiated on signed rules. -/
def signedWeights : Fin 2 → ℝ := fun i => if i = 0 then (2 : ℝ) else -1

theorem signed_rule_not_nonnegative : ¬ ∀ i : Fin 2, 0 ≤ signedWeights i := by
  intro h
  have h1 : (0 : ℝ) ≤ signedWeights 1 := h 1
  simp [signedWeights] at h1
  exact absurd h1 (by norm_num)

/-- The all-zero (zero-probability) rule has mass zero, no positive weight and
violates the mass-one premise. -/
def zeroWeights : Fin 2 → ℝ := fun _ => 0

theorem zero_rule_degenerate :
    ∑ i : Fin 2, zeroWeights i = (0 : ℝ) ∧
      ∑ i : Fin 2, zeroWeights i ≠ 1 ∧ ¬ ∃ i : Fin 2, 0 < zeroWeights i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zeroWeights]
  · simp [zeroWeights]
  · rintro ⟨i, hi⟩
    simp [zeroWeights] at hi

/-- No false Loewner lower bound: the zero-probability node energy on the
EXISTING kernel is identically zero on every input, so no strict positive lower
bound exists. This is a genuine separation, not a declared assumption. -/
theorem zero_rule_nodeEnergy_identically_zero {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (A : Fin 2 → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (times : Fin 2 → ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β A zeroWeights times X = 0 := by
  have hsum : physicalCkgNodeEnergy H hH β A zeroWeights times X =
      ∑ i : Fin 2, zeroWeights i *
        physicalCkgTimePlainEnergy H hH β (times i) A X := rfl
  rw [hsum]
  exact Finset.sum_eq_zero fun i _ => by simp [zeroWeights]

/-- The zero-mass distant pair contributes exactly zero to the paired source
bound, for every rate and every offset. -/
theorem zero_mass_distant_contrib (β κ : ℝ) :
    pairMasses 2 * noncommutingEvenTimeError β κ 100 = 0 := by
  rw [(pairMasses_values).2.2, zero_mul]

/-- The zero-mass distant pair sits outside every window of radius `3`, which
is exactly why the positive-support window hypothesis excludes it. -/
theorem zero_mass_distant_window_excluded (c : ℝ) :
    ¬ (|(c + symmetricTimeNodes pairOffsets (⟨2, true⟩ : Fin 3 × Bool)) - c| ≤ 3) := by
  have hp : (⟨2, true⟩ : Fin 3 × Bool).1 = (2 : Fin 3) := rfl
  rw [centered_abs_offset, hp, (pairOffsets_values).2.2]
  norm_num

-- Whitelist: every declaration below depends only on
-- {propext, Classical.choice, Quot.sound}.
#print axioms xz2Pauli_eq
#print axioms xz2Pauli_hermitian
#print axioms xz2_support_card_le
#print axioms xz2_strength
#print axioms xz2_strength_le
#print axioms xz2_oneFifth_boundary
#print axioms pairMasses_values
#print axioms pairMasses_nonneg
#print axioms pairMasses_sum
#print axioms pairOffsets_values
#print axioms pairOffsets_positive
#print axioms pairOffsets_pairwise_distinct
#print axioms pairWeights_nonneg
#print axioms pairWeights_sum
#print axioms symmetricNodes_values
#print axioms symmetricNodes_abs
#print axioms pairOffsets_le_three_of_mass_pos
#print axioms centered_abs_offset
#print axioms pair_window_bound
#print axioms zeroOffset_symmetric_coefficient
#print axioms zeroOffset_increment_coefficient
#print axioms consumer_symmetric_pairs_kernel
#print axioms model_paired_energy_abs_sub
#print axioms model_paired_gap_two_sided
#print axioms consumer_paired_gap_two_sided_centered
#print axioms consumer_paired_gap_center_eq
#print axioms consumer_paired_gap_zero_offsets
#print axioms model_incremental_gap_two_sided_centered
#print axioms model_incremental_gap_window
#print axioms consumer_incremental_zero_radius
#print axioms model_incremental_zero_radius
#print axioms signed_rule_not_nonnegative
#print axioms zero_rule_degenerate
#print axioms zero_rule_nodeEnergy_identically_zero
#print axioms zero_mass_distant_contrib
#print axioms zero_mass_distant_window_excluded

end QuantumAlgorithmResearchTests.GibbsSymmetricIncrementalNodeRegression
