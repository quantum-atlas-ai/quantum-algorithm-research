module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRaw

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Classical records on the same material oracle
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- A common-randomness realization fixes a deterministic adaptive procedure.
A halted leaf carries its predicted phase at the right band endpoint. -/
public inductive PhaseQueryTree where
  | halt (phase : ℝ)
  | read (point : ℝ × ℝ) (next : ℕ → PhaseQueryTree)

/-- The actual ordered address/word transcript and the output on a material. -/
@[expose] public noncomputable def PhaseQueryTree.run
    (oracle : (ℝ × ℝ) → ℕ) : PhaseQueryTree → List ((ℝ × ℝ) × ℕ) × ℝ
  | .halt phase => ([], phase)
  | .read point next =>
    let word := oracle point
    let rest := (next word).run oracle
    ((point, word) :: rest.1, rest.2)

/-- Agreement along the empty transcript forces the entire adaptive execution to agree. -/
private theorem run_eq_of_agree (empty marked : (ℝ × ℝ) → ℕ) (tree : PhaseQueryTree)
    (h : ∀ read ∈ (tree.run empty).1, marked read.1 = read.2) :
    tree.run marked = tree.run empty := by
  induction tree with
  | halt p => rfl
  | read p next ih =>
    have hp : marked p = empty p := h (p, empty p) (by simp [PhaseQueryTree.run])
    have hn : (next (empty p)).run marked = (next (empty p)).run empty := by
      apply ih
      intro read hr
      exact h read (by simp [PhaseQueryTree.run, hr])
    simp only [PhaseQueryTree.run, hp, hn]

private noncomputable def touched {M : ℕ} (reads : List ((ℝ × ℝ) × ℕ)) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i => ∃ read ∈ reads, read.1.2 ∈ exchangeSupport i

/-- Every query in the empty transcript can add at most one candidate. -/
private theorem touched_card {M : ℕ} (reads : List ((ℝ × ℝ) × ℕ)) :
    (touched (M := M) reads).card ≤ reads.length := by
  classical
  induction reads with
  | nil => simp [touched]
  | cons read reads ih =>
    let hits : Finset (Fin M) := Finset.univ.filter fun i => read.1.2 ∈ exchangeSupport i
    have hcard : hits.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hn
      exact exchangeSupport_disjoint hn (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have h : touched (M := M) (read :: reads) = hits ∪ touched reads := by
      ext i
      simp [touched, hits, or_and_right, exists_or]
    rw [h, List.length_cons]
    exact (Finset.card_union_le _ _).trans (by omega)

/-- An untouched marked material gives the same full record as the empty material. -/
private theorem run_material_eq {M : ℕ} (tree : PhaseQueryTree) (i : Fin M)
    (hi : i ∉ touched (tree.run (materialWord (none : Option (Fin M)))).1) :
    tree.run (materialWord (some i)) = tree.run (materialWord (none : Option (Fin M))) := by
  apply run_eq_of_agree
  intro read hr
  have hword (oracle : (ℝ × ℝ) → ℕ) (A : PhaseQueryTree)
      (rec : (ℝ × ℝ) × ℕ) (hm : rec ∈ (A.run oracle).1) : oracle rec.1 = rec.2 := by
    induction A with
    | halt p => simp [PhaseQueryTree.run] at hm
    | read p next ih =>
      simp only [PhaseQueryTree.run, List.mem_cons] at hm
      rcases hm with heq | hmem
      · cases heq
        rfl
      · exact ih _ hmem
  rw [← hword _ _ _ hr]
  by_contra hdiff
  apply hi
  classical
  unfold touched
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, read, hr,
    materialWord_changes_only_on_support i read.1 hdiff⟩

/-- The success indicator evaluates the actual endpoint output for a fixed
random tape and the given material. -/
@[expose] public noncomputable def classicalEndpointGood {M : ℕ} (tree : PhaseQueryTree)
    (truth : Option (Fin M) → ℝ) (eps : ℝ) (label : Option (Fin M)) : ℝ :=
  if |(tree.run (materialWord label)).2 - truth label| ≤ eps then 1 else 0

/-- On each shared tape, simultaneous successes can charge only touched candidates. -/
private theorem good_sum_le {M : ℕ} (tree : PhaseQueryTree) (truth : Option (Fin M) → ℝ) (eps : ℝ)
    (hgap : ∀ i, 2 * eps < |truth (some i) - truth none|) :
    (∑ i : Fin M, classicalEndpointGood tree truth eps (some i)) +
      (M : ℝ) * classicalEndpointGood tree truth eps none ≤
    (M : ℝ) + ((tree.run (materialWord (none : Option (Fin M)))).1.length : ℝ) := by
  classical
  let reads := (tree.run (materialWord (none : Option (Fin M)))).1
  let touchedSet := touched (M := M) reads
  let out := (tree.run (materialWord (none : Option (Fin M)))).2
  have hone (label : Option (Fin M)) : classicalEndpointGood tree truth eps label ≤ 1 := by
    unfold classicalEndpointGood
    split <;> norm_num
  by_cases hzero : |out - truth none| ≤ eps
  · have hz : classicalEndpointGood tree truth eps none = 1 := ite_eq_left hzero
    have hsum :
        (∑ i : Fin M, classicalEndpointGood tree truth eps (some i)) ≤ touchedSet.card := by
      rw [show (touchedSet.card : ℝ) = ∑ i : Fin M, if i ∈ touchedSet then (1 : ℝ) else 0 by
        simp]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ touchedSet
      · simpa only [hi, ite_true] using hone (some i)
      · rw [ite_eq_right hi]
        unfold classicalEndpointGood
        rw [run_material_eq tree i hi]
        have hb : ¬ |out - truth (some i)| ≤ eps := by
          intro hb
          have hx := abs_sub_le (truth (some i)) out (truth none)
          rw [abs_sub_comm (truth (some i)) out] at hx
          linarith only [hgap i, hx, hb, hzero]
        rw [ite_eq_right hb]
    have hc : (touchedSet.card : ℝ) ≤ reads.length := by exact_mod_cast touched_card (M := M) reads
    rw [hz, mul_one]
    linarith only [hsum, hc]
  · have hz : classicalEndpointGood tree truth eps none = 0 := ite_eq_right hzero
    have hsum : (∑ i : Fin M, classicalEndpointGood tree truth eps (some i)) ≤ M := by
      calc
        _ ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => hone (some i)
        _ = _ := by simp
    rw [hz, mul_zero, add_zero]
    exact hsum.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Couple one randomized algorithm's runs using the same random tape. The
tree may depend on the tape, and the tape distribution can be arbitrary.
Integrability is needed for a finite expected query count. -/
public theorem classical_endpoint_query_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (algorithm : Ω → PhaseQueryTree)
    (truth : Option (Fin M) → ℝ) (eps : ℝ)
    (hgap : ∀ i, 2 * eps < |truth (some i) - truth none|)
    (hGood : ∀ label, Integrable (fun seed => classicalEndpointGood (algorithm seed) truth eps label) μ)
    (hCost : Integrable (fun seed => (((algorithm seed).run
      (materialWord (none : Option (Fin M)))).1.length : ℝ)) μ)
    (hCorrect : ∀ label, 2 / 3 ≤ ∫ seed, classicalEndpointGood (algorithm seed) truth eps label ∂μ) :
    (M : ℝ) / 3 ≤ ∫ seed, (((algorithm seed).run (materialWord (none : Option (Fin M)))).1.length : ℝ) ∂μ := by
  let good := fun label seed => classicalEndpointGood (algorithm seed) truth eps label
  let cost := fun seed => (((algorithm seed).run (materialWord (none : Option (Fin M)))).1.length : ℝ)
  have hsum : Integrable (fun seed => ∑ i : Fin M, good (some i) seed) μ :=
    integrable_finsetSum _ fun i _ => hGood (some i)
  have h := integral_mono (hsum.add ((hGood none).const_mul (M : ℝ)))
    ((integrable_const (M : ℝ)).add hCost) (fun seed => good_sum_le (algorithm seed) truth eps hgap)
  change (∫ seed, (∑ i : Fin M, good (some i) seed) + (M : ℝ) * good none seed ∂μ) ≤
    ∫ seed, (M : ℝ) + cost seed ∂μ at h
  rw [integral_add hsum ((hGood none).const_mul _), integral_const_mul,
    integral_add (integrable_const _) hCost, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hGood (some i))] at h
  have hm : (∑ _ : Fin M, (2 / 3 : ℝ)) ≤ ∑ i : Fin M, ∫ seed, good (some i) seed ∂μ :=
    Finset.sum_le_sum fun i _ => hCorrect (some i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have hn := mul_le_mul_of_nonneg_left (hCorrect none) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  change _ ≤ (M : ℝ) * (∫ seed, good none seed ∂μ) at hn
  change _ ≤ ∫ seed, cost seed ∂μ
  linarith only [h, hm, hn]

/-- The cubic dispersion gap separates the actual endpoint phases after
subtracting both fifth-order errors within the promised parameter window. -/
public theorem actual_endpoint_gap {M : ℕ} (c η T₀ kmax eps γ : ℝ)
    (frequency : Option (Fin M) → ℝ → ℝ) (dispersion : Option (Fin M) → ℝ)
    (hη : 0 < η) (hT : 0 < T₀) (hk : 0 < kmax) (hγ : 0 < γ)
    (hscale : (η * kmax)^2 ≤ γ / 256)
    (heps : eps ≤ T₀ * kmax^3 * γ / 4)
    (hcubic : ∀ i, γ ≤ dispersion (some i) - dispersion none)
    (hfreq : ∀ label, |frequency label (η * kmax) -
      (c * (η * kmax) + dispersion label * (η * kmax)^3)| ≤ 8 * (η * kmax)^5) :
    ∀ i, 2 * eps < |T₀ / η^2 * (frequency (some i) (η * kmax) / η) -
      T₀ / η^2 * (frequency none (η * kmax) / η)| := by
  intro i
  let A := T₀ / η^2 / η
  have hA : 0 ≤ A := by unfold A; positivity
  have hAeq : A * (η * kmax)^3 = T₀ * kmax^3 := by
    unfold A
    field_simp [hη.ne']
  let err := fun label => frequency label (η * kmax) -
    (c * (η * kmax) + dispersion label * (η * kmax)^3)
  have hdiff : frequency (some i) (η * kmax) - frequency none (η * kmax) =
      (dispersion (some i) - dispersion none) * (η * kmax)^3 + err (some i) - err none := by
    unfold err
    ring
  have h₁ : -(8 * (η * kmax)^5) ≤ err (some i) := (abs_le.mp (hfreq (some i))).1
  have h₂ : err none ≤ 8 * (η * kmax)^5 := (abs_le.mp (hfreq none)).2
  have h₃ := mul_le_mul_of_nonneg_right (hcubic i) (show 0 ≤ (η * kmax)^3 by positivity)
  have h₄ : (γ - 16 * (η * kmax)^2) * (η * kmax)^3 ≤
      frequency (some i) (η * kmax) - frequency none (η * kmax) := by
    rw [hdiff]
    nlinarith only [h₁, h₂, h₃]
  have h₅ := mul_le_mul_of_nonneg_left h₄ hA
  rw [show A * ((γ - 16 * (η * kmax)^2) * (η * kmax)^3) =
      (γ - 16 * (η * kmax)^2) * (A * (η * kmax)^3) by ring, hAeq] at h₅
  have h₆ := mul_le_mul_of_nonneg_right hscale (show 0 ≤ T₀ * kmax^3 by positivity)
  have hp : 0 < T₀ * kmax^3 * γ := by positivity
  have h₇ : A * (frequency (some i) (η * kmax) - frequency none (η * kmax)) =
      T₀ / η^2 * (frequency (some i) (η * kmax) / η) -
        T₀ / η^2 * (frequency none (η * kmax) / η) := by unfold A; ring
  rw [h₇] at h₅
  exact (show 2 * eps < _ by nlinarith only [h₅, h₆, heps, hp]).trans_le (le_abs_self _)

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
