module

public import QuantumAlgorithmResearch.SinglePairResistance.ResistanceWitness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Real-coordinate query progress with local word permutations and terminal Born measurements.
For complex algorithms the workspace basis includes a real/imaginary coordinate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Query

/-- Flip one hidden bit. -/
def flip {q : ℕ} (x : Fin q → Bool) (i : Fin q) : Fin q → Bool :=
  fun j => if j = i then !x j else x j

/-- The other endpoint of a labelled cube edge returns along the same edge. -/
theorem flip_flip {q : ℕ} (x : Fin q → Bool) (i : Fin q) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

/-- Flipping any other bit leaves the word's controlling bit unchanged. -/
theorem flip_apply_ne {q : ℕ} (x : Fin q → Bool) {i j : Fin q} (h : j ≠ i) :
    flip x i j = x j := by
  simp [flip, h]

variable {A B : Type*} [Fintype A] [Fintype B]

/-- State amplitudes indexed by address and all remaining real coordinates. -/
abbrev State (A B : Type*) := A → B → ℝ

/-- Address-local squared mass. -/
def mass (ψ : State A B) (a : A) : ℝ := ∑ b, ψ a b ^ 2

/-- Real inner product of two query states. -/
def overlap (ψ φ : State A B) : ℝ := ∑ a, ∑ b, ψ a b * φ a b

/-- Squared norm is the total address mass. -/
theorem overlap_self (ψ : State A B) : overlap ψ ψ = ∑ a, mass ψ a := by
  simp [overlap, mass, pow_two]

/-- A fixed word or a word controlled by one named hidden bit. The response register
is transformed by the specified reversible word operation in either case. -/
structure WordOracle (q : ℕ) (A B : Type*) where
  owner : A → Option (Fin q)
  perm : A → Bool → Equiv.Perm B

/-- Apply the word oracle coherently in the address register. -/
def WordOracle.act {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (ψ : State A B) : State A B :=
  fun a b => ψ a ((O.perm a ((O.owner a).elim false x)).symm b)

/-- A bit lookup into one ancillary Boolean. A fixed address reads zero. -/
def WordOracle.lookup {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool) (a : A)
    (ancilla : Bool) : Bool :=
  Bool.xor ancilla ((O.owner a).elim false x)

/-- Compute the controlling bit, apply the fixed reversible reply rule, then uncompute. -/
def WordOracle.simulate {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (a : A) (b : B × Bool) : B × Bool :=
  let selected := O.lookup x a b.2
  (O.perm a selected b.1, O.lookup x a selected)

omit [Fintype A] [Fintype B] in
/-- Two bit lookups realize the word permutation and restore a zero ancilla on each basis state. -/
theorem WordOracle.simulate_clean {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (a : A) (b : B) :
    O.simulate x a (b, false) = (O.perm a ((O.owner a).elim false x) b, false) := by
  cases h : (O.owner a).elim false x <;> simp [WordOracle.simulate, WordOracle.lookup, h]

omit [Fintype A] in
/-- The query preserves squared mass at every address. -/
theorem WordOracle.mass_act {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (ψ : State A B) (a : A) : mass (O.act x ψ) a = mass ψ a := by
  unfold mass WordOracle.act
  exact Equiv.sum_comp (O.perm a ((O.owner a).elim false x)).symm (fun b => ψ a b ^ 2)

/-- A query preserves norm. -/
theorem WordOracle.norm_act {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (ψ : State A B) : overlap (O.act x ψ) (O.act x ψ) = overlap ψ ψ := by
  simp only [overlap_self, O.mass_act]

omit [Fintype A] [Fintype B] in
/-- At a given address a single flip can affect its permutation only at the owning bit. -/
theorem WordOracle.act_flip_eq {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (ψ : State A B) (i : Fin q) (a : A) (ha : O.owner a ≠ some i) :
    O.act (flip x i) ψ a = O.act x ψ a := by
  funext b
  cases h : O.owner a with
  | none => simp [WordOracle.act, h]
  | some j =>
    have hj : j ≠ i := fun hij => ha (by simp [h, hij])
    simp [WordOracle.act, h, flip_apply_ne x hj]

omit [Fintype A] [Fintype B] in
/-- One address has at most one single-bit flip capable of changing its action. -/
theorem WordOracle.unique_changing_flip {q : ℕ} (O : WordOracle q A B)
    (x : Fin q → Bool) (ψ : State A B) (a : A) {i j : Fin q}
    (hi : O.act (flip x i) ψ a ≠ O.act x ψ a)
    (hj : O.act (flip x j) ψ a ≠ O.act x ψ a) : i = j := by
  have hᵢ : O.owner a = some i := not_ne_iff.mp fun h => hi (O.act_flip_eq x ψ i a h)
  have hⱼ : O.owner a = some j := not_ne_iff.mp fun h => hj (O.act_flip_eq x ψ j a h)
  exact Option.some.inj (hᵢ.symm.trans hⱼ)

/-- Mass on the collection of addresses that read one bit. -/
def WordOracle.bitMass {q : ℕ} (O : WordOracle q A B) (ψ : State A B) (i : Fin q) : ℝ :=
  ∑ a, if O.owner a = some i then mass ψ a else 0

/-- The bit-owned address blocks are disjoint; fixed addresses cost no mass. -/
theorem WordOracle.sum_bitMass_le {q : ℕ} (O : WordOracle q A B) (ψ : State A B) :
    ∑ i, O.bitMass ψ i ≤ overlap ψ ψ := by
  unfold WordOracle.bitMass
  rw [Finset.sum_comm, overlap_self]
  refine Finset.sum_le_sum fun a _ => ?_
  cases O.owner a with
  | none => simpa [mass] using
      (Finset.sum_nonneg fun b (_ : b ∈ (Finset.univ : Finset B)) => sq_nonneg (ψ a b))
  | some j => simp

omit [Fintype A] in
/-- At one address, the absolute real overlap is bounded by half the total squared mass. -/
private theorem block_bound (ψ φ : State A B) (a : A) :
    |∑ b, ψ a b * φ a b| ≤ (mass ψ a + mass φ a) / 2 := by
  rw [abs_le, neg_le]
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    unfold mass
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by nlinarith [sq_nonneg (ψ a b + φ a b)]
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    unfold mass
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by nlinarith [sq_nonneg (ψ a b - φ a b)]

/-- The change for a single cube edge is paid by the two owned address masses. -/
theorem WordOracle.change_le {q : ℕ} (O : WordOracle q A B) (x : Fin q → Bool)
    (i : Fin q) (ψ φ : State A B) :
    overlap ψ φ - overlap (O.act x ψ) (O.act (flip x i) φ) ≤
      O.bitMass ψ i + O.bitMass φ i := by
  unfold overlap WordOracle.bitMass
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : O.owner a = some i
  · simp only [h, ↓reduceIte]
    have before := le_abs_self (∑ b, ψ a b * φ a b) |>.trans (block_bound ψ φ a)
    have after := (abs_le.mp (block_bound (O.act x ψ) (O.act (flip x i) φ) a)).1
    rw [O.mass_act, O.mass_act] at after
    linarith
  · rw [O.act_flip_eq x φ i a h]
    simp only [h, ↓reduceIte, add_zero, WordOracle.act]
    rw [show (∑ b, ψ a ((O.perm a ((O.owner a).elim false x)).symm b) *
        φ a ((O.perm a ((O.owner a).elim false x)).symm b)) = ∑ b, ψ a b * φ a b from
      Equiv.sum_comp (O.perm a ((O.owner a).elim false x)).symm (fun b => ψ a b * φ a b)]
    simp

/-- A basis measurement followed by classical decoding. Its event probability is Born mass. -/
def probability (outcome : A → B → ℝ) (E : ℝ → Prop) (ψ : State A B) : ℝ :=
  ∑ a, ∑ b, if E (outcome a b) then ψ a b ^ 2 else 0

/-- Successful discrimination by a terminal event bounds the terminal overlap.
The rational constant uses weights 2/3 and 3/2 for the event and its complement. -/
theorem overlap_of_event (outcome : A → B → ℝ) (E : ℝ → Prop)
    (ψ φ : State A B) (hψ : overlap ψ ψ = 1) (hφ : overlap φ φ = 1)
    (hp : 2 / 3 ≤ probability outcome E ψ) (hr : probability outcome E φ ≤ 1 / 3) :
    overlap ψ φ ≤ 17 / 18 := by
  have pointwise (a : A) (b : B) :
      ψ a b * φ a b ≤ (3 / 4 * ψ a b ^ 2 + 1 / 3 * φ a b ^ 2) +
        (if E (outcome a b) then -(5 / 12) * ψ a b ^ 2 + 5 / 12 * φ a b ^ 2 else 0) := by
    split
    · nlinarith [sq_nonneg (2 * ψ a b - 3 * φ a b)]
    · nlinarith [sq_nonneg (3 * ψ a b - 2 * φ a b)]
  unfold overlap at hψ hφ ⊢
  simp only [← pow_two] at hψ hφ
  unfold probability at hp hr
  have summed := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset A)) =>
    Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset B)) => pointwise a b
  have distribute (a : A) (b : B) :
      (if E (outcome a b) then -(5 / 12 : ℝ) * ψ a b ^ 2 + 5 / 12 * φ a b ^ 2 else 0) =
        -(5 / 12 : ℝ) * (if E (outcome a b) then ψ a b ^ 2 else 0) +
          5 / 12 * (if E (outcome a b) then φ a b ^ 2 else 0) := by split <;> ring
  simp only [distribute, Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  linarith

/-- Disjoint relative-error events give the distinguishing event used in the overlap bound. -/
theorem overlap_of_separated (outcome : A → B → ℝ) (ψ φ : State A B)
    {ε R S : ℝ} (sep : Separated ε R S)
    (hψ : overlap ψ ψ = 1) (hφ : overlap φ φ = 1)
    (hp : 2 / 3 ≤ probability outcome (Acceptable ε R) ψ)
    (hr : 2 / 3 ≤ probability outcome (Acceptable ε S) φ) :
    overlap ψ φ ≤ 17 / 18 := by
  refine overlap_of_event outcome (Acceptable ε R) ψ φ hψ hφ hp ?_
  have hsum : probability outcome (Acceptable ε R) φ +
      probability outcome (Acceptable ε S) φ ≤ 1 := by
    rw [← hφ]
    unfold probability overlap
    simp only [← Finset.sum_add_distrib, ← pow_two]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases h : Acceptable ε R (outcome a b)
    · simp [h, sep _ h]
    · by_cases h' : Acceptable ε S (outcome a b) <;> simp [h, h', sq_nonneg]
  linarith

/-- A finite word-query program. Between queries, the same norm/overlap preserving map
acts on every input. The final fixed basis readout includes any measurement ancillas. -/
structure Program (A B : Type*) [Fintype A] [Fintype B] (T : ℕ) where
  initial : State A B
  normalized : overlap initial initial = 1
  between : Fin T → State A B → State A B
  preserves : ∀ t ψ φ, overlap (between t ψ) (between t φ) = overlap ψ φ
  outcome : A → B → ℝ

/-- State after the first n queries, including their respective following fixed maps. -/
def Program.run {q T : ℕ} (P : Program A B T) (O : WordOracle q A B)
    (x : Fin q → Bool) : ℕ → State A B
  | 0 => P.initial
  | n + 1 => if h : n < T then P.between ⟨n, h⟩ (O.act x (P.run O x n)) else P.run O x n

/-- The state is normalized at every intermediate time. -/
theorem Program.run_normalized {q T : ℕ} (P : Program A B T) (O : WordOracle q A B)
    (x : Fin q → Bool) (n : ℕ) : overlap (P.run O x n) (P.run O x n) = 1 := by
  induction n with
  | zero => exact P.normalized
  | succ n ih =>
    by_cases h : n < T <;> simp [Program.run, h, P.preserves, O.norm_act, ih]

/-- Unnormalized real overlap summed over all distinguishable oriented cube edges. -/
def progress {q : ℕ} (good : (Fin q → Bool) → Fin q → Prop)
    (ψ : (Fin q → Bool) → State A B) : ℝ :=
  ∑ i, ∑ x, if good x i then overlap (ψ x) (ψ (flip x i)) else 0

/-- In a single query the average progress falls by at most two, even when some edges are omitted. -/
theorem step_progress {q : ℕ} (O : WordOracle q A B)
    (good : (Fin q → Bool) → Fin q → Prop) (ψ : (Fin q → Bool) → State A B)
    (norm : ∀ x, overlap (ψ x) (ψ x) = 1) :
    progress good ψ - progress good (fun x => O.act x (ψ x)) ≤
      2 * (Fintype.card (Fin q → Bool) : ℝ) := by
  unfold progress
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ x, (O.bitMass (ψ x) i + O.bitMass (ψ (flip x i)) i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
      by_cases h : good x i
      · simpa only [h, ↓reduceIte] using O.change_le x i (ψ x) (ψ (flip x i))
      · have nonneg (φ : State A B) : 0 ≤ O.bitMass φ i := by
          unfold WordOracle.bitMass
          refine Finset.sum_nonneg fun a _ => ?_
          split
          · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          · exact le_rfl
        simp only [h, ↓reduceIte, sub_self]
        exact add_nonneg (nonneg _) (nonneg _)
    _ = 2 * ∑ x, ∑ i, O.bitMass (ψ x) i := by
      have reindex (i : Fin q) :
          ∑ x, O.bitMass (ψ (flip x i)) i = ∑ x, O.bitMass (ψ x) i := by
        let e : Equiv.Perm (Fin q → Bool) :=
          ⟨fun x => flip x i, fun x => flip x i, fun x => flip_flip x i, fun x => flip_flip x i⟩
        exact Equiv.sum_comp e (fun x => O.bitMass (ψ x) i)
      simp only [Finset.sum_add_distrib, reindex, ← two_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ _x : Fin q → Bool, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (O.sum_bitMass_le (ψ x)).trans_eq (norm x)
        _ = _ := by simp

/-- For normalized input states, the average (per-input) progress drops by at most two. -/
theorem average_step_progress {q : ℕ} (O : WordOracle q A B)
    (good : (Fin q → Bool) → Fin q → Prop) (ψ : (Fin q → Bool) → State A B)
    (hψ : ∀ x, overlap (ψ x) (ψ x) = 1) :
    (progress good ψ - progress good (fun x => O.act x (ψ x))) /
      (Fintype.card (Fin q → Bool) : ℝ) ≤ 2 := by
  have hN : (0 : ℝ) < Fintype.card (Fin q → Bool) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ : Fin q => false⟩)
  exact (div_le_iff₀ hN).2 (step_progress O good ψ hψ)

/-- A real-coordinate word-query algorithm needs a linear number of queries whenever
every input has a linear number of separated single flips. -/
theorem query_lower_bound {q T : ℕ} (P : Program A B T) (O : WordOracle q A B)
    (R : (Fin q → Bool) → ℝ) (ε c : ℝ)
    (neighbors : ∀ x, c ≤ ((Finset.univ.filter fun i =>
      Separated ε (R x) (R (flip x i))).card : ℝ))
    (success : ∀ x, 2 / 3 ≤ probability P.outcome (Acceptable ε (R x)) (P.run O x T)) :
    c / 36 ≤ (T : ℝ) := by
  let good := fun x i => Separated ε (R x) (R (flip x i))
  let W := fun n => progress good (fun x => P.run O x n)
  let N := (Fintype.card (Fin q → Bool) : ℝ)
  have Npos : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ : Fin q => false⟩)
  have initial : c * N ≤ W 0 := by
    unfold W progress
    rw [Finset.sum_comm]
    simp only [Program.run, P.normalized, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    change c * N ≤ ∑ x, ((Finset.univ.filter (good x)).card : ℝ)
    calc
      _ = ∑ _x : Fin q → Bool, c := by simp [N, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x _ => neighbors x
  have final : W T ≤ (17 / 18 : ℝ) * W 0 := by
    unfold W progress
    simp only [Finset.mul_sum, Program.run, P.normalized]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
    by_cases h : good x i
    · simp only [h, ↓reduceIte, mul_one]
      exact overlap_of_separated P.outcome _ _ h (P.run_normalized O x T)
        (P.run_normalized O (flip x i) T) (success x) (success (flip x i))
    · simp [h]
  have telescoped (n : ℕ) (hn : n ≤ T) : W 0 - W n ≤ 2 * N * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : n < T := hn
      have step := step_progress O good (fun x => P.run O x n) (fun x => P.run_normalized O x n)
      have same : W (n + 1) = progress good (fun x => O.act x (P.run O x n)) := by
        simp only [W, progress, Program.run, dite_eq_left h, P.preserves]
      change W n - _ ≤ 2 * N at step
      rw [← same] at step
      push_cast
      linarith [ih (Nat.le_of_lt h)]
  have bound := telescoped T le_rfl
  have product : (c / 36) * N ≤ (T : ℝ) * N := by linarith
  exact le_of_mul_le_mul_right product Npos

end QuantumAlgorithmResearch.SinglePairResistance.Query
