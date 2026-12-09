import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the positive-time CKG node upper-comparison
chain (parent file
`PositiveTimeCkgNodeUpperComparison.lean`).

Every consumer restates a consumed endpoint with its full literal type and is
proved only by applying the already-strictly-compiled parent theorem, so any
change to the parent's exact type breaks this file. The full normalized Pauli
source `normalizedLocalPauli n` and the real actual positive gaps
`physicalLocalPauliCkgNodePositiveGap` / `physicalLocalPauliCkgPlainPositiveGap`
are retained throughout; no stand-in operator or external form-gap `hgap`
appears anywhere.

* Section 1 fixes the concrete finite node rules: the two-label
  unequal-positive-weight `1/3, 2/3` same-time rule, the empty-mass (all-zero)
  rule, and a signed `2, -1` rule, with their exact arithmetic.
* Section 2 is the four required literal consumers: (a) full-input upper energy
  to actual gap transfer with no external `hgap`, (b) the two-sided probability
  result, (c) the exact singleton at arbitrary nonzero time, (d) the multi-label
  same-time rule with unequal positive weights `1/3` and `2/3`.
* Section 3 adds positive-mass / negative / zero-mass guards so the transfer
  cannot silently extend to signed or empty-mass rules, and records that no
  false Loewner (form) lower bound is asserted: the empty-mass node energy is
  identically zero and therefore admits no positive lower bound.
* Section 4 is a general original-model full-energy cross-consumer tying the
  node gap of the `1/3, 2/3` rule to the genuinely positive actual plain gap.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

open QuantumAlgorithmResearch.GibbsParentHamiltonian

namespace QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. Concrete finite node rules and their exact arithmetic -/

/-- The two-label unequal-positive-weight rule `1/3, 2/3`. -/
noncomputable def w23 : Fin 2 → ℝ := fun i => if i = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)

/-- The empty-mass rule: every node weight is zero. -/
noncomputable def w0 : Fin 2 → ℝ := fun _ => (0 : ℝ)

/-- A signed rule with one negative weight. -/
noncomputable def ws : Fin 2 → ℝ := fun i => if i = 0 then (2 : ℝ) else (-1 : ℝ)

/-- The `1/3, 2/3` weights are literal and unequal. -/
theorem w23_values : w23 0 = (1 / 3 : ℝ) ∧ w23 1 = (2 / 3 : ℝ) ∧ w23 0 ≠ w23 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [w23]
  · simp [w23]
  · norm_num [w23]

/-- The `1/3, 2/3` weights are strictly positive. -/
theorem w23_pos : 0 < w23 0 ∧ 0 < w23 1 := by
  refine ⟨?_, ?_⟩ <;> norm_num [w23]

/-- The `1/3, 2/3` rule is nonnegative on every label. -/
theorem w23_nonneg : ∀ i : Fin 2, 0 ≤ w23 i := by
  intro i
  fin_cases i <;> norm_num [w23]

/-- The `1/3, 2/3` rule has total mass one. -/
theorem w23_sum : ∑ i : Fin 2, w23 i = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [w23]

/-- The empty-mass rule has total mass zero, hence mass different from one. -/
theorem w0_sum_zero : ∑ i : Fin 2, w0 i = (0 : ℝ) ∧ ∑ i : Fin 2, w0 i ≠ 1 := by
  refine ⟨?_, ?_⟩ <;> simp [w0]

/-- The signed rule takes a negative value on its second label. -/
theorem ws_signed : ws 0 = (2 : ℝ) ∧ ws 1 = (-1 : ℝ) := by
  refine ⟨?_, ?_⟩ <;> simp [ws]

/-! ## 2. The four strict literal consumers

Each is proved by a single application of the corresponding parent theorem;
`normalizedLocalPauli n` is the full normalized Pauli source and the gaps are
the real `physicalLocalPauliCkgNodePositiveGap` /
`physicalLocalPauliCkgPlainPositiveGap`. -/

/-- Consumer 2a: full-input upper energy comparison to the actual gap transfer.
The node gap supplies its own form-gap internally, so no external `hgap` is
assumed; the only quantitative input is the complete energy upper bound
`hcmp` over every complex input `X`. -/
theorem consumer_upper_energy_to_actual_gap_transfer
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgNodePositiveGap n H hH β weights times ≤
      c * physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
    hn H hH hβ weights times hw hpos c hc hcmp

/-- Consumer 2b: the two-sided probability result. Once a genuine full-input
energy upper bound has been supplied, the actual node gap is sandwiched between
the actual plain gap and its `c`-scaled value. -/
theorem consumer_two_sided_probability_result
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
        physicalLocalPauliCkgNodePositiveGap n H hH β weights times ∧
      physicalLocalPauliCkgNodePositiveGap n H hH β weights times ≤
        c * physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_two_sided_of_energy_comparison
    hn H hH hβ weights times hw hmass c hc hcmp

/-- Consumer 2c: the exact singleton at an arbitrary time `t` (which may be
nonzero). A single unit-mass node preserves the actual plain gap exactly. -/
theorem consumer_singleton_exact_time
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
        (fun _ : Unit => (1 : ℝ)) (fun _ => t) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_singleton hn H hH hβ t

/-- Consumer 2c (nonzero time made literal): the same exact equality at the
specific nonzero time `t = 1`. -/
theorem consumer_singleton_at_nonzero_time
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
        (fun _ : Unit => (1 : ℝ)) (fun _ => (1 : ℝ)) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_singleton hn H hH hβ 1

/-- Consumer 2d: the multi-label same-time rule with unequal positive weights
`1/3` and `2/3`. At any single common time the actual node gap equals the
actual plain gap exactly. -/
theorem consumer_multi_label_1_3_2_3_same_time
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β w23 (fun _ => t) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_constant_time hn H hH hβ w23
    (fun i => w23_nonneg i) w23_sum t

/-! ## 3. Positive-mass / negative / zero-mass guards, and no false Loewner
lower bound

These guards pin the exact hypotheses `hw`, `hpos`, `hmass` that the parent
transfer theorems require. They are literally false for the signed and the
empty-mass rules, so the transfer cannot be instantiated there and cannot
silently extend to signed or empty-mass rules. -/

/-- Positive-mass guard: the mass-one `1/3, 2/3` rule genuinely carries a
positive weight, so the `hpos` premise of the transfer is satisfied there
(consumed from `positive_weight_of_mass_one`). -/
theorem guard_positive_mass_has_positive_weight : ∃ i : Fin 2, 0 < w23 i :=
  positive_weight_of_mass_one w23 w23_sum

/-- Negative (signed) guard: the signed rule `2, -1` violates the nonnegativity
premise `hw`, so the transfer theorems cannot be applied to signed rules. -/
theorem guard_signed_rule_not_nonnegative : ¬ ∀ i : Fin 2, 0 ≤ ws i := by
  intro h
  have h1 : (0 : ℝ) ≤ ws 1 := h 1
  simp [ws] at h1
  exact absurd h1 (by norm_num)

/-- Zero-mass (empty) guard: the all-zero rule has total mass zero, so the
mass-one premise `hmass` is false and no positive weight exists; the transfer
theorems cannot be applied to empty-mass rules. -/
theorem guard_zero_mass_rule_degenerate :
    ∑ i : Fin 2, w0 i = (0 : ℝ) ∧ ∑ i : Fin 2, w0 i ≠ 1 ∧ ¬ ∃ i : Fin 2, 0 < w0 i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [w0]
  · simp [w0]
  · rintro ⟨i, hi⟩
    simp [w0] at hi

/-- No false Loewner lower bound (empty-mass): the empty-mass node energy is
identically zero on every input, so it is not bounded below by any positive
quantity. Hence no positive form / Loewner lower bound can hold for an
empty-mass rule, and none is asserted here. -/
theorem guard_empty_mass_energy_identically_zero
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (weights times : ι → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hzero : ∀ i, weights i = (0 : ℝ)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 := by
  have hsum : physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X =
      ∑ i : ι, weights i * physicalCkgTimePlainEnergy H hH β (times i)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := rfl
  rw [hsum]
  exact Finset.sum_eq_zero (fun i _ => by rw [hzero i, zero_mul])

/-- No false Loewner lower bound (empty-mass), negated form: the empty-mass node
energy admits no strict positive lower bound. -/
theorem guard_empty_mass_no_positive_lower
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (times : ι → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ¬ (0 < physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (fun _ => (0 : ℝ)) times X) := by
  have h := guard_empty_mass_energy_identically_zero H hH β (fun _ => (0 : ℝ)) times X
    (fun _ => rfl)
  rw [h]
  exact lt_irrefl _

/-! ## 4. General original-model full-energy cross-consumer

For the `1/3, 2/3` same-time rule the actual node gap is genuinely positive and
equals the genuinely positive actual plain gap of the original model (the full
normalized Pauli source). This crosses the node-gap chain with the original
model's full-energy positivity, without adding any desired conclusion as a
premise. -/

theorem cross_original_model_full_energy_positive_gap
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    0 < physicalLocalPauliCkgNodePositiveGap n H hH β w23 (fun _ => t) ∧
      physicalLocalPauliCkgNodePositiveGap n H hH β w23 (fun _ => t) =
        physicalLocalPauliCkgPlainPositiveGap n H hH β ∧
      0 < physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [physicalLocalPauliCkgNodePositiveGap_constant_time hn H hH hβ w23
      (fun i => w23_nonneg i) w23_sum t]
    exact physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ
  · exact physicalLocalPauliCkgNodePositiveGap_constant_time hn H hH hβ w23
      (fun i => w23_nonneg i) w23_sum t
  · exact physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ

/-! ## 4b. Concrete noncommuting one-qubit model `H = X + Z`

A genuinely noncommuting total Hamiltonian built only from in-scope public Pauli
lemmas: `X + Z` on one qubit, Hermitian, with `Z` and `X` anticommuting. The
same full normalized Pauli source and real actual positive gap are consumed for
this concrete noncommuting model. -/

/-- The concrete one-qubit Hamiltonian `X + Z`. -/
noncomputable def xzH : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)

/-- `X + Z` is literally the sum `localPauliMatrix 1 (0,0) + localPauliMatrix 1 (0,2)`. -/
theorem xzH_eq : xzH = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := rfl

/-- `X + Z` is Hermitian. -/
theorem xzH_hermitian : xzH.IsHermitian :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

/-- The two terms anticommute: `Z * X = -(X * Z)`, the noncommuting structure
of the concrete model (public `localPauliZX_neg_XZ`). -/
theorem xz_anticommute :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  rw [localPauliMatrix_x 1 0, localPauliMatrix_z 1 0]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0

/-- The concrete model `X + Z` is genuinely noncommuting. -/
theorem xz_noncommuting :
    ¬ Commute (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  intro h
  have hcomm : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := h.eq
  rw [xz_anticommute] at hcomm
  have hsum : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) +
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 :=
    add_eq_zero_iff_eq_neg.mpr hcomm
  have h2 : (2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = 0 := by
    rw [two_smul]
    exact hsum
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h0 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 :=
    (smul_eq_zero.mp h2).resolve_left h2ne
  have hX2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)
  have hX0 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) = 0 := by
    calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * 1 := (mul_one _).symm
      _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
          rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)]
      _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
          rw [← mul_assoc]
      _ = 0 * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by rw [h0]
      _ = 0 := zero_mul _
  have h10 : (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) = 0 := by
    rw [← hX2, hX0, zero_mul]
  exact zero_ne_one h10.symm

/-- The concrete noncommuting model `H = X + Z`: the `1/3, 2/3` same-time node
gap equals the genuinely positive actual plain gap. -/
theorem cross_concrete_noncommuting_X_plus_Z_gap
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    physicalLocalPauliCkgNodePositiveGap 1 xzH xzH_hermitian β w23 (fun _ => t) =
        physicalLocalPauliCkgPlainPositiveGap 1 xzH xzH_hermitian β ∧
      0 < physicalLocalPauliCkgPlainPositiveGap 1 xzH xzH_hermitian β := by
  refine ⟨?_, ?_⟩
  · exact physicalLocalPauliCkgNodePositiveGap_constant_time (by norm_num) xzH xzH_hermitian
      hβ w23 w23_nonneg w23_sum t
  · exact physicalLocalPauliCkgPlainPositiveGap_pos (by norm_num) xzH xzH_hermitian hβ

end QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression

-- Whitelist: every declaration below depends only on
-- {propext, Classical.choice, Quot.sound}.
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.w23_values
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.w23_pos
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.w23_nonneg
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.w23_sum
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.w0_sum_zero
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.ws_signed
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.consumer_upper_energy_to_actual_gap_transfer
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.consumer_two_sided_probability_result
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.consumer_singleton_exact_time
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.consumer_singleton_at_nonzero_time
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.consumer_multi_label_1_3_2_3_same_time
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.guard_positive_mass_has_positive_weight
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.guard_signed_rule_not_nonnegative
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.guard_zero_mass_rule_degenerate
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.guard_empty_mass_energy_identically_zero
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.guard_empty_mass_no_positive_lower
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.cross_original_model_full_energy_positive_gap
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.xzH_eq
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.xzH_hermitian
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.xz_anticommute
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.xz_noncommuting
#print axioms QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression.cross_concrete_noncommuting_X_plus_Z_gap
