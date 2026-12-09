module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.FixedWeightEdges
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.QLSAdversary
public import Qatlib.Foundations.QueryWordCore.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

The input-dependent phase oracle and the edge progress of the actual counted
circuit. In the Boolean Fourier basis the inactive answer component has a
constant input bit, so it contributes no masked edges.
-/

@[expose] public section

open Matrix Finset
open scoped Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.QueryProgress

variable {X H : Type} [Fintype X] [Fintype H] [DecidableEq H]

/-- One Boolean phase query on the full address, control, and workspace basis. -/
def oracle (input : X → H → Bool) (x : X) : Matrix H H ℂ :=
  Matrix.diagonal (fun i => if input x i then -1 else 1)

omit [Fintype X] in
/-- The oracle is a diagonal unitary with entries in `{1,-1}`. -/
theorem oracle_unitary (input : X → H → Bool) (x : X) :
    oracle input x ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [oracle, Matrix.mul_apply, Matrix.diagonal_apply]
    cases input x i <;> simp
  · simp [oracle, Matrix.mul_apply, Matrix.diagonal_apply, hij]

omit [Fintype X] in
/-- The phase oracle multiplies each basis amplitude by its input-dependent sign. -/
theorem oracle_apply (input : X → H → Bool) (x : X) (v : QState H) (i : H) :
    ApplyGate (oracle input x) v i = if input x i then -(v i) else v i := by
  rw [ApplyGate, oracle, Matrix.mulVec_diagonal]
  cases input x i <;> simp

/-- Progress is the sum of the real state overlaps on all directed edges. -/
noncomputable def progress (edge : X → X → Bool) (state : X → QState H) : ℝ :=
  ∑ x, ∑ y, if edge x y then (Inner (state x) (state y)).re else 0

/-- A coordinate mask retains exactly those directed edges distinguished by the query. -/
def mask (edge : X → X → Bool) (input : X → H → Bool) (i : H) (x y : X) : Prop :=
  edge x y = true ∧ input x i ≠ input y i

/-- A term of the phase query progress difference vanishes on an indistinguishable
edge. On a distinguishing edge it is bounded by the two squared amplitudes. -/
theorem phase_term_bound (adj bx byy : Bool) (u v : ℂ) :
    (if adj then (star u * v).re else 0) -
      (if adj then (star (if bx then -u else u) * (if byy then -v else v)).re else 0) ≤
        if adj = true ∧ bx ≠ byy then ‖u‖ ^ 2 + ‖v‖ ^ 2 else 0 := by
  have h := Complex.re_le_norm (star u * v)
  rw [norm_mul, norm_star] at h
  simp at h
  cases adj <;> cases bx <;> cases byy <;> simp <;>
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- The progress difference of one actual query is bounded by the maximal
masked row degree. Symmetry accounts for the contribution at the second endpoint. -/
theorem progress_query (edge : X → X → Bool) (input : X → H → Bool)
    (he : ∀ x y, edge x y = edge y x) (D : ℕ)
    (hD : ∀ i x, (Finset.univ.filter (mask edge input i x)).card ≤ D)
    (state : X → QState H) (hs : ∀ x, Normalized (state x)) :
    progress edge state ≤
      progress edge (fun x => ApplyGate (oracle input x) (state x)) + 2 * D * Fintype.card X := by
  classical
  let s := fun (i : H) (x : X) => ‖state x i‖ ^ 2
  let P := mask edge input
  have hp (i : H) (x y : X) : P i x y ↔ P i y x := by
    simp only [P, mask, he x y, ne_comm (a := input x i)]
  have hleft (i : H) (x : X) :
      (∑ y : X, if P i x y then s i x else 0) ≤ D * s i x := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD i x) (sq_nonneg _)
  have hright (i : H) :
      (∑ x : X, ∑ y : X, if P i x y then s i y else 0) =
        ∑ x : X, ∑ y : X, if P i x y then s i x else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hp i y x]
  have hmask :
      (∑ x : X, ∑ y : X, ∑ i : H, if P i x y then s i x + s i y else 0) ≤
        2 * D * Fintype.card X := by
    rw [show (∑ x : X, ∑ y : X, ∑ i : H, if P i x y then s i x + s i y else 0) =
        (∑ i : H, ∑ x : X, ∑ y : X, if P i x y then s i x + s i y else 0) by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset H))]]
    simp_rw [ite_add_zero, Finset.sum_add_distrib, hright]
    have hb : (∑ i : H, ∑ x : X, ∑ y : X, if P i x y then s i x else 0) ≤
        D * Fintype.card X := by
      calc
        _ ≤ ∑ i : H, ∑ x : X, D * s i x :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hleft i x
        _ = _ := by
          rw [Finset.sum_comm]
          have hnorm (x : X) : (∑ i : H, s i x) = 1 := hs x
          calc
            _ = ∑ x : X, (D : ℝ) * (∑ i : H, s i x) := by simp_rw [Finset.mul_sum]
            _ = _ := by simp [hnorm, mul_comm]
    linarith
  have sumProgress (st : X → QState H) : progress edge st =
      ∑ x : X, ∑ y : X, ∑ i : H, if edge x y then (star (st x i) * st y i).re else 0 := by
    unfold progress
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : edge x y = true
    · simp [hxy, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Complex.re_sum]
    · simp [hxy]
  apply sub_le_iff_le_add'.mp
  rw [sumProgress state, sumProgress (fun x => ApplyGate (oracle input x) (state x))]
  simp_rw [← Finset.sum_sub_distrib, oracle_apply]
  exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun i _ => phase_term_bound (edge x y) (input x i) (input y i)
      (state x i) (state y i)).trans (by simpa only [P, mask, s] using hmask)

/-- For a word of actual gates and phase queries the total loss is charged only
to its explicit query instructions. -/
theorem progress_run (edge : X → X → Bool) (input : X → H → Bool)
    (he : ∀ x y, edge x y = edge y x) (D : ℕ)
    (hD : ∀ i x, (Finset.univ.filter (mask edge input i x)).card ≤ D)
    (C : Circuit H) (hC : IsUnitaryCircuit C)
    (state : X → QState H) (hs : ∀ x, Normalized (state x)) :
    progress edge state ≤ progress edge (fun x => Run (oracle input x) C (state x)) +
      2 * (QueryCount C : ℝ) * D * Fintype.card X := by
  induction C generalizing state with
  | nil => simp [Run]
  | cons op C ih =>
    cases op with
    | gate U =>
      obtain ⟨hU, htail⟩ := (isUnitaryCircuit_gate U C).mp hC
      have h := ih htail (fun x => ApplyGate U (state x))
        (fun x => normalized_applyGate hU (hs x))
      simpa [Run, progress, inner_applyGate hU] using h
    | query =>
      have h := ih ((isUnitaryCircuit_query C).mp hC)
        (fun x => ApplyGate (oracle input x) (state x))
        (fun x => normalized_applyGate (oracle_unitary input x) (hs x))
      have hstep := progress_query edge input he D hD state hs
      simp only [Run, queryCount_query, Nat.cast_add, Nat.cast_one]
      linarith

/-- The probability of a recorded set of basis outcomes. -/
noncomputable def outcomeMass (st : QState H) (event : H → Prop) : ℝ :=
  ∑ i, if event i then ‖st i‖ ^ 2 else 0

omit [DecidableEq H] in
/-- The complement of a basis event on a normalized state has the remaining mass. -/
theorem outcomeMass_not (st : QState H) (hs : Normalized st) (event : H → Prop) :
    outcomeMass st (fun i => ¬event i) = 1 - outcomeMass st event := by
  unfold outcomeMass
  apply eq_sub_of_add_eq
  rw [add_comm, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hs
  by_cases hi : event i <;> simp [hi]

omit [DecidableEq H] in
/-- Splitting the measured output into two opposite labels bounds the real
overlap by the two products of correct and incorrect outcome masses. -/
theorem readout_overlap (v w : QState H) (hv : Normalized v) (hw : Normalized w)
    (event : H → Prop) :
    (Qatlib.Foundations.PureStateMath.Inner v w).re ≤
      √(outcomeMass v event * (1 - outcomeMass w (fun i => ¬event i))) +
      √((1 - outcomeMass v event) * outcomeMass w (fun i => ¬event i)) := by
  have hpart (S : Finset H) :
      (∑ i ∈ S, (star (v i) * w i).re) ≤
        √((∑ i ∈ S, ‖v i‖ ^ 2) * ∑ i ∈ S, ‖w i‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖v i‖) (fun i => ‖w i‖)))
    simpa only [norm_mul, norm_star] using Complex.re_le_norm (star (v i) * w i)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H) event
    (fun i => (star (v i) * w i).re)
  rw [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Complex.re_sum]
  change (∑ i : H, (star (v i) * w i).re) ≤ _
  rw [← hsplit]
  have hwl : outcomeMass w event = 1 - outcomeMass w (fun i => ¬event i) := by
    linarith [outcomeMass_not w hw event]
  have hmass (st : QState H) (S : Finset H) (P : H → Prop)
      (hS : ∀ i, i ∈ S ↔ P i) :
      (∑ i ∈ S, ‖st i‖ ^ 2) = outcomeMass st P := by
    unfold outcomeMass
    have hEq : S = Finset.univ.filter P := by
      ext i
      simp [hS]
    rw [hEq, Finset.sum_filter]
  have helem (i : H) : i ∈ Finset.univ.filter event ↔ event i := by simp
  have hnot (i : H) : i ∈ Finset.univ.filter (fun i => ¬event i) ↔ ¬event i := by simp
  have h₁ := hpart (Finset.univ.filter event)
  have h₂ := hpart (Finset.univ.filter (fun i => ¬event i))
  rw [hmass v _ _ helem, hmass w _ _ helem] at h₁
  rw [hmass v _ _ hnot, hmass w _ _ hnot] at h₂
  have hh :
      (∑ i ∈ Finset.univ.filter event, (star (v i) * w i).re) +
        (∑ i ∈ Finset.univ.filter (fun i => ¬event i), (star (v i) * w i).re) ≤
        √(outcomeMass v event * outcomeMass w event) +
        √(outcomeMass v (fun i => ¬event i) * outcomeMass w (fun i => ¬event i)) :=
    add_le_add h₁ h₂
  rwa [hwl, outcomeMass_not v hv event] at hh

omit [DecidableEq H] in
/-- A regular directed graph gives its full degree as the initial overlap of
the input-independent starting state, once for each input. -/
theorem progress_initial (edge : X → X → Bool) (L : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (fun y => edge x y)).card = L)
    (start : QState H) (hs : Normalized start) :
    progress edge (fun _ => start) = (L : ℝ) * Fintype.card X := by
  have ho : Qatlib.Foundations.PureStateMath.Inner start start = 1 :=
    (normalized_iff_inner_self start).mp hs
  unfold progress
  simp only [ho, Complex.one_re]
  have hr (x : X) : (∑ y, if edge x y then (1 : ℝ) else 0) = L := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hreg x]
  simp [hr, mul_comm]

/-- The fixed-weight counting lemma consumes the actual query circuit. The
terminal progress bound must hold for that circuit's measured output,
and the degree certificates concern the real input and mask graph. -/
theorem fixedWeight_circuit_budget [Nonempty X]
    (edge : X → X → Bool) (input : X → H → Bool) (he : ∀ x y, edge x y = edge y x)
    (rows high gap : ℕ) (hg : 0 < gap) (hhigh : gap ≤ high)
    (hreg : ∀ x, (Finset.univ.filter (fun y => edge x y)).card = rows * Nat.choose high gap)
    (hD : ∀ i x, (Finset.univ.filter (mask edge input i x)).card ≤
      Nat.choose (high - 1) (gap - 1))
    (C : Circuit H) (hC : IsUnitaryCircuit C) (start : QState H) (hs : Normalized start)
    (hfinal : progress edge (fun x => Run (oracle input x) C start) ≤
      (31 / 32 : ℝ) * progress edge (fun _ => start)) :
    rows * high ≤ 64 * QueryCount C * gap := by
  have hcount : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := progress_run edge input he _ hD C hC (fun _ => start) (fun _ => hs)
  have hi := progress_initial edge _ hreg start hs
  rw [hi] at h hfinal
  have hscaled : ((rows * Nat.choose high gap : ℕ) : ℝ) * Fintype.card X ≤
      (64 * (QueryCount C : ℝ) * Nat.choose (high - 1) (gap - 1)) * Fintype.card X := by
    linarith
  apply fixed_weight_budget rows high gap (QueryCount C) hg hhigh
  exact_mod_cast (mul_le_mul_iff_left₀ hcount).mp hscaled


/-- The finite set of directed edges used for the measured terminal progress. -/
def directedEdges (edge : X → X → Bool) : Finset (X × X) :=
  Finset.univ.filter (fun q => edge q.1 q.2)

omit [DecidableEq H] in
/-- Summing over the directed edge set agrees with the circuit progress functional. -/
theorem progress_eq_edgeSum (edge : X → X → Bool) (state : X → QState H) :
    progress edge state =
      ∑ q ∈ directedEdges edge, (Qatlib.Foundations.PureStateMath.Inner (state q.1) (state q.2)).re := by
  simp [progress, directedEdges, Finset.sum_filter, Fintype.sum_prod_type]

omit [DecidableEq H] in
/-- A measured outcome mass lies in the unit interval on a normalized state. -/
theorem outcomeMass_mem (st : QState H) (hs : Normalized st) (test : H → Prop) :
    outcomeMass st test ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by split <;> positivity
  · have hn : 0 ≤ outcomeMass st (fun i => ¬test i) :=
      Finset.sum_nonneg fun i _ => by split <;> positivity
    rw [outcomeMass_not st hs test] at hn
    exact sub_nonneg.mp hn

omit [DecidableEq H] in
/-- Opposite labels on an edge determine complementary tests on the same
measurement of the two terminal quantum states. Averaging their measured
error masses bounds final progress on the original graph. -/
theorem final_progress_of_measured_errors (edge : X → X → Bool)
    (test : X × X → H → Prop) (st : X → QState H) (hs : ∀ x, Normalized (st x))
    (hpos : 0 < (directedEdges edge).card) (ε : ℝ) (hε : ε ≤ 3 / 8)
    (h₁ : (∑ q ∈ directedEdges edge, outcomeMass (st q.1) (test q)) /
      (directedEdges edge).card = ε)
    (h₂ : (∑ q ∈ directedEdges edge, outcomeMass (st q.2) (fun i => ¬test q i)) /
      (directedEdges edge).card = ε) :
    progress edge st ≤ (31 / 32 : ℝ) * (directedEdges edge).card := by
  let S := directedEdges edge
  let N : ℝ := S.card
  let w : X × X → ℝ := fun _ => N⁻¹
  let p : X × X → ℝ := fun q => outcomeMass (st q.1) (test q)
  let q : X × X → ℝ := fun q => outcomeMass (st q.2) (fun i => ¬test q i)
  let ov : X × X → ℝ := fun q => (Qatlib.Foundations.PureStateMath.Inner (st q.1) (st q.2)).re
  have hN : 0 < N := by
    change (0 : ℝ) < ((directedEdges edge).card : ℝ)
    exact_mod_cast hpos
  have hmass : ∑ xy ∈ S, w xy = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have hleft : ∑ xy ∈ S, w xy * p xy = ε := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul]
    exact h₁
  have hright : ∑ xy ∈ S, w xy * q xy = ε := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul]
    exact h₂
  have hOb (xy : X × X) :
      ov xy ≤ √((1 - p xy) * q xy) + √(p xy * (1 - q xy)) := by
    simpa only [ov, p, q, add_comm] using
      (readout_overlap (st xy.1) (st xy.2) (hs xy.1) (hs xy.2) (test xy))
  have hbound := final_overlap_bound S w p q ov ε (fun _ _ => inv_nonneg.mpr hN.le) hmass
    (fun xy _ => outcomeMass_mem _ (hs xy.1) _) (fun xy _ => outcomeMass_mem _ (hs xy.2) _)
    hleft hright hε (fun xy _ => hOb xy)
  rw [← Finset.mul_sum, ← div_eq_inv_mul] at hbound
  rw [progress_eq_edgeSum]
  exact (div_le_iff₀ hN).mp hbound

end ExplicitQLS.QueryProgress
