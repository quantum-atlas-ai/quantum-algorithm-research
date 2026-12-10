module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CycleConvergence
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteTicketSampling
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.LinearCombination

/-!

# Executed finite-ticket cycle solver
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {E V : Type} [Fintype E] {m : ℕ}

/-- The data used by the cycle solver. The decomposition property identifies a
fundamental basis of the circulation subspace through its actual chord coordinates. -/
structure IntegerCycles (E V : Type) [Fintype E] (m : ℕ) where
  resistance : E → ℕ
  positive : ∀ e, 0 < resistance e
  chord : Fin m ↪ E
  cycle : Fin m → E → ℤ
  chord_unit : ∀ i, cycle i (chord i) = 1
  divergence : (E → ℝ) →ₗ[ℝ] (V → ℝ)
  circulation : ∀ i, divergence (fun e => (cycle i e : ℝ)) = 0
  decompose : ∀ z : E → ℝ, divergence z = 0 → ∀ e, z e = ∑ i, z (chord i) * (cycle i e : ℝ)

namespace IntegerCycles

variable (G : IntegerCycles E V m)

/-- Integer cycle energies, calculated from the literal table. -/
def energyNat (i : Fin m) : ℕ :=
  ∑ e, G.resistance e * (G.cycle i e).natAbs ^ 2

/-- A rounded-up integer weighting of the actual tree stretch. -/
def score (i : Fin m) : ℕ :=
  G.energyNat i / G.resistance (G.chord i) + 1

/-- The finite input to the conductance-ticket decoder. -/
def scores : List ℕ := List.ofFn G.score

theorem score_pos (i : Fin m) : 0 < G.score i := Nat.succ_pos _

theorem score_dominates (i : Fin m) :
    G.energyNat i ≤ G.score i * G.resistance (G.chord i) := by
  have hdecomp := Nat.mod_add_div (G.energyNat i) (G.resistance (G.chord i))
  have hmod := Nat.mod_lt (G.energyNat i) (G.positive (G.chord i))
  unfold score
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (G.energyNat i / G.resistance (G.chord i))]
  omega

theorem sum_scores : G.scores.sum = ∑ i, G.score i := by
  rw [scores, List.ofFn_eq_map]
  rfl

theorem sum_scores_pos (hm : 0 < m) : 0 < G.scores.sum := by
  rw [sum_scores]
  exact (G.score_pos ⟨0, hm⟩).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))

/-- The real resistance and cycle used to state the decoded correctness contract. -/
def weight (e : E) : ℝ := G.resistance e

def realCycle (i : Fin m) (e : E) : ℝ := G.cycle i e

theorem energyNat_eq (i : Fin m) :
    (G.energyNat i : ℝ) = flowEnergy G.weight (G.realCycle i) := by
  simp only [energyNat, flowEnergy, weight, realCycle, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine sum_congr rfl fun e _ => ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem energy_pos (i : Fin m) : 0 < flowEnergy G.weight (G.realCycle i) := by
  have hTerm : G.weight (G.chord i) ≤ flowEnergy G.weight (G.realCycle i) := by
    have h := single_le_sum (f := fun e => G.weight e * G.realCycle i e ^ 2)
      (fun e _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mem_univ (G.chord i))
    simpa [realCycle, G.chord_unit i, flowEnergy] using h
  have hPositive : 0 < G.weight (G.chord i) := by unfold weight; exact_mod_cast G.positive (G.chord i)
  exact hPositive.trans_le hTerm

/-- The iteration consumes one valid integer ticket and executes its selected cycle. -/
def iterate (f : E → ℤ) (ticket : Fin G.scores.sum) : E → ℤ :=
  let chosen := locateTicket G.scores ticket.val
  chosen.elim f (fun i => stepIntegerCycle G.resistance f
    (G.cycle (i.cast (List.length_ofFn))))

/-- Run the actual tickets in order, with the latest integer flow as the next input. -/
def solve (f : E → ℤ) {d : ℕ} (seed : Fin d → Fin G.scores.sum) : E → ℤ :=
  (List.ofFn seed).foldl G.iterate f

theorem solve_cons (f : E → ℤ) {d : ℕ} (first : Fin G.scores.sum) (tail : Fin d → Fin G.scores.sum) :
    G.solve f (Fin.cons first tail) = G.solve (G.iterate f first) tail := by
  rw [solve, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.foldl_cons, solve]

/-- The energy score is calculated on the final decoded flow. -/
noncomputable def gap (scale : ℕ) (opt : E → ℝ) (f : E → ℤ) : ℝ :=
  flowEnergy G.weight (decodeFlow scale f - opt)

/-- This feasible flow invariant is preserved on every random branch. -/
theorem iterate_feasible (scale : ℕ) (f : E → ℤ) (ticket : Fin G.scores.sum) :
    G.divergence (decodeFlow scale (G.iterate f ticket)) =
      G.divergence (decodeFlow scale f) := by
  obtain ⟨i, hi⟩ := locateTicket_exists G.scores ticket.val ticket.isLt
  let j := i.cast (List.length_ofFn : G.scores.length = m)
  have he : decodeFlow scale (stepIntegerCycle G.resistance f (G.cycle j)) =
      correctFlow (decodeFlow scale f) (G.realCycle j)
        ((integerCycleNumerator G.resistance f (G.cycle j) 1 : ℝ) / scale) := by
    funext e
    simp only [decodeFlow, stepIntegerCycle, correctFlow, realCycle, Int.cast_add, Int.cast_mul]
    ring
  rw [iterate, hi]
  change G.divergence (decodeFlow scale (stepIntegerCycle G.resistance f (G.cycle j))) = _
  rw [he]
  exact correctFlow_conserves G.divergence _ _ _ (G.circulation j)

/-- The exact finite probability law for the next iterate, including duplicate score tickets. -/
theorem mean_iterate (f : E → ℤ) (F : (E → ℤ) → ℝ) :
    seedMean (fun ticket => F (G.iterate f ticket)) =
      (∑ i, (G.score i : ℝ) * F (stepIntegerCycle G.resistance f (G.cycle i))) /
        (G.scores.sum : ℝ) := by
  let castIndex : Fin G.scores.length ≃ Fin m := {
    toFun := Fin.cast List.length_ofFn
    invFun := Fin.cast List.length_ofFn.symm
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl }
  let eval (i : Fin G.scores.length) := F (stepIntegerCycle G.resistance f (G.cycle (castIndex i)))
  have h (t : Fin G.scores.sum) :
      F (G.iterate f t) = (locateTicket G.scores t.val).elim 0 eval := by
    obtain ⟨i, hi⟩ := locateTicket_exists G.scores t.val t.isLt
    simp only [iterate, hi, Option.elim_some]
    rfl
  simp only [seedMean, h, Fintype.card_fin, ticket_sum_weighted]
  congr 1
  refine Fintype.sum_equiv castIndex _ _ fun i => ?_
  have hGet : G.scores.get i = G.score (castIndex i) := by
    change (List.ofFn G.score)[i.val] = _
    rw [List.getElem_ofFn]
    rfl
  rw [hGet]

/-- All rounding losses are bounded by the sum of the circuit energies, an
explicit number computed from the input, divided by the square of the scale. -/
noncomputable def rounding (scale : ℕ) : ℝ :=
  (∑ i, flowEnergy G.weight (G.realCycle i)) * (1 / (scale : ℝ)) ^ 2

/-- One executed draw contracts the expected gap. Its rate comes from the exact
ticket count of the instantiated solver. -/
theorem mean_iterate_gap (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (f : E → ℤ)
    (opt : E → ℝ) (hFeas : G.divergence (decodeFlow scale f) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0) :
    seedMean (fun ticket => G.gap scale opt (G.iterate f ticket)) ≤
      (1 - 1 / (G.scores.sum : ℝ)) * G.gap scale opt f + G.rounding scale := by
  let z := decodeFlow scale f - opt
  have hZ : G.divergence z = 0 := by simp [z, hFeas]
  have hLoss (i : Fin m) :
      flowEnergy G.weight (G.realCycle i) * (1 / (scale : ℝ)) ^ 2 ≤ G.rounding scale := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact single_le_sum (fun j _ => (G.energy_pos j).le) (mem_univ i)
  have hUpdate (i : Fin m) :
      G.gap scale opt (stepIntegerCycle G.resistance f (G.cycle i)) ≤ G.gap scale opt f -
        cycleResidual G.weight z (G.realCycle i) ^ 2 / flowEnergy G.weight (G.realCycle i) +
        G.rounding scale := by
    have h := stepIntegerCycle_progress G.resistance f (G.cycle i) scale hs opt
      (G.energy_pos i) (hOpt _ (G.circulation i))
    exact h.trans (add_le_add le_rfl (hLoss i))
  rw [G.mean_iterate, G.sum_scores, Nat.cast_sum]
  apply weightedCycle_progress G.weight z (fun e => by unfold weight; exact_mod_cast G.positive e)
    G.chord G.realCycle (G.decompose z hZ) (fun i => (G.score i : ℝ)) _ (fun _ => Nat.cast_nonneg _)
  · have ht := G.sum_scores_pos hm
    rw [G.sum_scores] at ht
    exact_mod_cast ht
  · exact G.energy_pos
  · intro i
    rw [← G.energyNat_eq]
    unfold weight
    exact_mod_cast G.score_dominates i
  · exact hUpdate

theorem solve_snoc (f : E → ℤ) {d : ℕ} (prior : Fin d → Fin G.scores.sum)
    (last : Fin G.scores.sum) :
    G.solve f (Fin.snoc prior last) = G.iterate (G.solve f prior) last := by
  rw [solve, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, solve]

/-- All flow iterates use actual tickets and retain the initial demand across the
entire run. -/
theorem solve_feasible (scale : ℕ) (f : E → ℤ) (d : ℕ) (seed : Fin d → Fin G.scores.sum) :
    G.divergence (decodeFlow scale (G.solve f seed)) = G.divergence (decodeFlow scale f) := by
  induction d with
  | zero => simp [solve]
  | succ d ih =>
    rw [← Fin.snoc_init_self seed, G.solve_snoc, G.iterate_feasible, ih]

/-- The contraction factor of one exact integer ticket draw. -/
noncomputable def contraction : ℝ := 1 - 1 / (G.scores.sum : ℝ)

/-- The executed solver has geometric decrease to a fixed-point rounding floor.
The rate and floor are computed from its integer tables. -/
theorem mean_solve_gap (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (f : E → ℤ)
    (opt : E → ℝ) (hFeas : G.divergence (decodeFlow scale f) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0) (d : ℕ) :
    seedMean (fun seed : Fin d → Fin G.scores.sum => G.gap scale opt (G.solve f seed)) ≤
      G.contraction ^ d * G.gap scale opt f + G.rounding scale * (G.scores.sum : ℝ) := by
  let W := (G.scores.sum : ℝ)
  let α := G.contraction
  let R := G.rounding scale
  let : Nonempty (Fin G.scores.sum) := ⟨⟨0, G.sum_scores_pos hm⟩⟩
  have hW : 0 < W := by dsimp [W]; exact_mod_cast G.sum_scores_pos hm
  have hOne : 1 ≤ W := by dsimp [W]; exact_mod_cast (Nat.succ_le_of_lt (G.sum_scores_pos hm))
  have hAlpha : 0 ≤ α := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hW).mpr (by simpa only [one_mul] using hOne)
  have hR : 0 ≤ R := mul_nonneg (sum_nonneg fun i _ => (G.energy_pos i).le) (sq_nonneg _)
  change seedMean _ ≤ α ^ d * G.gap scale opt f + R * W
  induction d with
  | zero =>
    simp [solve, seedMean_const, mul_nonneg hR hW.le]
  | succ d ih =>
    let e : ((Fin d → Fin G.scores.sum) × Fin G.scores.sum) ≃
        (Fin (d + 1) → Fin G.scores.sum) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Fin G.scores.sum))
    rw [← seedMean_equiv e, seedMean_prod (fun prior last => G.gap scale opt (G.solve f (e (prior, last))))]
    calc
      _ ≤ seedMean (fun prior : Fin d → Fin G.scores.sum =>
          α * G.gap scale opt (G.solve f prior) + R) := by
        refine seedMean_mono fun prior => ?_
        change seedMean (fun last => G.gap scale opt (G.solve f (Fin.snoc prior last))) ≤ _
        simp only [solve_snoc]
        have hP : G.divergence (decodeFlow scale (G.solve f prior)) = G.divergence opt :=
          (G.solve_feasible scale f d prior).trans hFeas
        exact G.mean_iterate_gap hm scale hs (G.solve f prior) opt hP hOpt
      _ = α * seedMean (fun prior : Fin d → Fin G.scores.sum =>
          G.gap scale opt (G.solve f prior)) + R := by
        rw [seedMean_add, seedMean_mul, seedMean_const]
      _ ≤ α * (α ^ d * G.gap scale opt f + R * W) + R :=
        add_le_add (mul_le_mul_of_nonneg_left ih hAlpha) le_rfl
      _ = _ := by
        have hCancel : α * W + 1 = W := by
          change (1 - 1 / W) * W + 1 = W
          rw [sub_mul, div_mul_cancel₀ _ hW.ne']
          ring
        rw [pow_succ]
        linear_combination R * hCancel

/-- Integer numerator of the final resistance energy, obtained by scanning the
returned edge flow and summing the literal weighted squares. -/
def readoutNumerator (f : E → ℤ) : ℤ :=
  ∑ e, (G.resistance e : ℤ) * f e ^ 2

theorem readout_refines (scale : ℕ) (f : E → ℤ) :
    ((G.readoutNumerator f : ℝ) / (scale : ℝ) ^ 2) = flowEnergy G.weight (decodeFlow scale f) := by
  simp only [readoutNumerator, flowEnergy, decodeFlow, weight, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Int.cast_pow, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- The actual integer readout meets the relative resistance test with the
probability supplied by solver contraction and finite-word rounding. -/
theorem readout_relative_failure (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (f : E → ℤ)
    (opt : E → ℝ) (hFeas : G.divergence (decodeFlow scale f) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0)
    (hR : 0 < flowEnergy G.weight opt) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    seedChance (fun seed : Fin d → Fin G.scores.sum =>
      |(G.readoutNumerator (G.solve f seed) : ℝ) / (scale : ℝ) ^ 2 - flowEnergy G.weight opt| >
        ε * flowEnergy G.weight opt) ≤
      (G.contraction ^ d * G.gap scale opt f + G.rounding scale * (G.scores.sum : ℝ)) /
        (ε * flowEnergy G.weight opt) := by
  have hGap (seed : Fin d → Fin G.scores.sum) : 0 ≤ G.gap scale opt (G.solve f seed) :=
    flowEnergy_nonneg _ _ (fun _ => Nat.cast_nonneg _)
  have hRaw (seed : Fin d → Fin G.scores.sum) :
      |(G.readoutNumerator (G.solve f seed) : ℝ) / (scale : ℝ) ^ 2 - flowEnergy G.weight opt| =
        G.gap scale opt (G.solve f seed) := by
    have hZ : G.divergence (decodeFlow scale (G.solve f seed) - opt) = 0 := by
      simp [G.solve_feasible scale f d seed, hFeas]
    rw [G.readout_refines, flow_gap_eq _ _ _ (hOpt _ hZ)]
    exact abs_of_nonneg (hGap seed)
  simp_rw [hRaw]
  refine (seedChance_mono (fun _ h => h.le)).trans ((seedChance_ge _ hGap _ (by positivity)).trans ?_)
  exact div_le_div_of_nonneg_right (G.mean_solve_gap hm scale hs f opt hFeas hOpt d) (by positivity)

end IntegerCycles

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
