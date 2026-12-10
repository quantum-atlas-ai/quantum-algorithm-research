module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.AdaptiveCompilation

/-!

# Actual path charge and removal of unused query slots
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open NormedSpace Finset
open scoped BigOperators

@[expose] public section

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H] {T : ℕ}

namespace InstrumentTree

variable (P : InstrumentTree I H A T)

/-- A live history actually invokes the oracle at this layer of the formal tree. -/
def hasCall (i : Fin T) : Prop :=
  ∃ h ∈ P.live i.val, P.action i h ≠ .halted

instance (i : Fin T) : Decidable (P.hasCall i) := inferInstanceAs (Decidable (∃ h ∈ P.live i.val, _))

/-- Count the primitives on the unique path to a given node. -/
def pathCharge : ℕ → H → ℕ
  | 0, _ => 0
  | n + 1, h => if hn : n < T then
      let i : Fin T := ⟨n, hn⟩
      pathCharge n (P.parent i h) + (P.action i (P.parent i h)).charge
    else pathCharge n h

/-- The literal worst-case charge along the terminal of any branch of the tree. -/
def hardBudget : ℕ := (P.live T).sup (P.pathCharge T)

/-- The common circuit only needs a charged slot for rows with a real call. -/
def chargedLayers : ℕ → ℕ
  | 0 => 0
  | n + 1 => chargedLayers n + if hn : n < T then if P.hasCall ⟨n, hn⟩ then 1 else 0 else 0

private theorem charge_eq_one {a : OracleAction} (h : a ≠ .halted) : a.charge = 1 := by
  cases a <;> simp_all [OracleAction.charge]

theorem chargedLayers_le (n : ℕ) : P.chargedLayers n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold chargedLayers
    split
    · split <;> omega
    · omega

/-- Every path pays at most the number of charged rows on its prefix. -/
theorem pathCharge_le_layers (n : ℕ) (hn : n ≤ T) (h : H) (hh : h ∈ P.live n) :
    P.pathCharge n h ≤ P.chargedLayers n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hi : n < T := hn
    let i : Fin T := ⟨n, hi⟩
    have hp := P.parent_live i h hh
    have he := ih hi.le (P.parent i h) hp
    rw [pathCharge, dite_eq_left hi, chargedLayers, dite_eq_left hi]
    by_cases ha : P.action i (P.parent i h) = .halted
    · have hz : (P.action i (P.parent i h)).charge = 0 := by rw [ha]; rfl
      change P.pathCharge n (P.parent i h) + (P.action i (P.parent i h)).charge ≤ _
      rw [hz]
      omega
    · have hCall : P.hasCall i := ⟨P.parent i h, hp, ha⟩
      change P.pathCharge n (P.parent i h) + (P.action i (P.parent i h)).charge ≤
        P.chargedLayers n + if P.hasCall i then 1 else 0
      rw [charge_eq_one ha, ite_eq_left hCall]
      omega

/-- A querying history has made a call in every preceding row, since free operations
are grouped between charged calls, and halted histories cannot resume calling. -/
theorem pathCharge_at_call (n : ℕ) (hn : n < T) (h : H) (hh : h ∈ P.live n)
    (ha : P.action ⟨n, hn⟩ h ≠ .halted) : P.pathCharge n h = n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hi : n < T := by omega
    let i : Fin T := ⟨n, hi⟩
    have hp := P.parent_live i h hh
    have hc : P.action i (P.parent i h) ≠ .halted := fun he => ha (P.halted_stays i hn h hh he)
    rw [pathCharge, dite_eq_left hi]
    change P.pathCharge n (P.parent i h) + (P.action i (P.parent i h)).charge = _
    rw [ih hi (P.parent i h) hp hc, charge_eq_one hc]

variable [Nonempty A]

/-- Completeness prevents a live node from dying without a terminal child. -/
theorem exists_live_child (i : Fin T) (h : H) (hh : h ∈ P.live i.val) :
    ∃ j ∈ P.live (i.val + 1), P.parent i j = h := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  by_contra! he
  have hEmpty : (P.live (i.val + 1)).filter (fun j => P.parent i j = h) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj => he j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have hf := P.complete i h hh (EuclideanSpace.single a (1 : ℂ))
  rw [hEmpty, sum_empty, PiLp.norm_single, norm_one] at hf
  norm_num at hf

/-- Any live prefix extends to a live terminal with at least that many charges. -/
theorem pathCharge_le_hardBudget (n : ℕ) (hn : n ≤ T) (h : H) (hh : h ∈ P.live n) :
    P.pathCharge n h ≤ P.hardBudget := by
  revert h hh
  refine Nat.decreasingInduction (motive := fun n _ => ∀ h ∈ P.live n, P.pathCharge n h ≤ P.hardBudget)
    ?_ (fun _ hh => Finset.le_sup hh) hn
  · intro n hn ih h hh
    let i : Fin T := ⟨n, hn⟩
    obtain ⟨j, hj, hp⟩ := P.exists_live_child i h hh
    have he : P.pathCharge (n + 1) j =
        P.pathCharge n (P.parent i j) + (P.action i (P.parent i j)).charge := by
      simp only [pathCharge, hn, ↓reduceDIte, i]
    have hBound := ih j hj
    rw [he, hp] at hBound
    exact (Nat.le_add_right _ _).trans hBound

/-- The common charged length equals the maximum real primitive count on a path. -/
theorem chargedLayers_eq_hardBudget : P.chargedLayers T = P.hardBudget := by
  apply le_antisymm
  · have hBound (n : ℕ) (hn : n ≤ T) : P.chargedLayers n ≤ P.hardBudget := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hi : n < T := hn
        let i : Fin T := ⟨n, hi⟩
        rw [chargedLayers, dite_eq_left hi]
        by_cases hCall : P.hasCall i
        · rw [ite_eq_left hCall]
          obtain ⟨h, hh, ha⟩ := hCall
          obtain ⟨j, hj, hp⟩ := P.exists_live_child i h hh
          have he : P.pathCharge (n + 1) j = n + 1 := by
            rw [pathCharge, dite_eq_left hi]
            change P.pathCharge n (P.parent i j) + (P.action i (P.parent i j)).charge = _
            rw [hp, P.pathCharge_at_call n hi h hh ha, charge_eq_one ha]
          exact (Nat.add_le_add_right (P.chargedLayers_le n) 1).trans
            (show n + 1 ≤ P.pathCharge (n + 1) j by rw [he]) |>.trans
              (P.pathCharge_le_hardBudget _ hn _ hj)
        · rw [ite_eq_right hCall, Nat.add_zero]
          exact ih hi.le
    exact hBound T le_rfl
  · exact Finset.sup_le (fun h hh => P.pathCharge_le_layers T le_rfl h hh)

end InstrumentTree

/-- The initial preparation and actual circuit, with the input state norm certificate. -/
structure CompiledInstrument (I : Type) [Fintype I] where
  initial : Amplitudes I
  initial_bound : ‖initial‖ ≤ 1
  slots : List (QuerySlot (Amplitudes I))

namespace CompiledInstrument

/-- Compose a free operation into the last gate, or into the initial preparation if
there has been no call yet. -/
noncomputable def appendFree (c : CompiledInstrument I) (K : AmplitudeOperator I) (hK : ‖K‖ ≤ 1) :
    CompiledInstrument I :=
  match c.slots with
  | [] => ⟨K c.initial, (K.le_of_opNorm_le hK _).trans (by simpa using c.initial_bound), []⟩
  | slot :: slots =>
    let next : QuerySlot (Amplitudes I) := {
      slot with
      gate := K * slot.gate
      gate_bound := by
        refine (norm_mul_le _ _).trans ?_
        simpa using mul_le_mul hK slot.gate_bound (norm_nonneg _) zero_le_one }
    ⟨c.initial, c.initial_bound, next :: slots⟩

theorem appendFree_length (c : CompiledInstrument I) (K : AmplitudeOperator I) (hK : ‖K‖ ≤ 1) :
    (c.appendFree K hK).slots.length = c.slots.length := by
  cases hs : c.slots <;> simp [appendFree, hs]

theorem appendFree_eval (c : CompiledInstrument I) (K : AmplitudeOperator I) (hK : ‖K‖ ≤ 1) (θ : ℝ) :
    purifiedState (c.appendFree K hK).initial θ (c.appendFree K hK).slots =
      K (purifiedState c.initial θ c.slots) := by
  cases hs : c.slots <;> simp [appendFree, hs, purifiedState, QuerySlot.operator, mul_apply_eq_comp]

end CompiledInstrument

namespace InstrumentTree

variable (P : InstrumentTree I H A T)

private theorem unused_generator (i : Fin T) (hi : ¬P.hasCall i) :
    (P.potentialSlot i).generator = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  ext j
  change P.branchGenerator i (P.layout j).1 (historySlice P.layout v (P.layout j).1) (P.layout j).2 = 0
  unfold branchGenerator
  split
  · rename_i hj
    have ha : P.action i (P.layout j).1 = .halted := by
      by_contra hh
      exact hi ⟨_, hj, hh⟩
    simp [ha, OracleAction.generator]
  · simp

/-- Compile charged rows, merging other rows into neighboring free gates. In branches that
have already halted, the coherent zero generator pads the shared charged clock. -/
noncomputable def compile : ℕ → CompiledInstrument I
  | 0 => ⟨P.initial, P.initial_bound, []⟩
  | n + 1 => if hn : n < T then
      let i : Fin T := ⟨n, hn⟩
      let c := compile n
      if P.hasCall i then {c with slots := P.potentialSlot i :: c.slots}
      else c.appendFree (P.instrumentGate i) (P.instrumentGate_contracts i)
    else compile n

/-- There are no charged slots for idle-only rows. -/
theorem compile_length (n : ℕ) : (P.compile n).slots.length = P.chargedLayers n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < T
    · by_cases hc : P.hasCall ⟨n, hn⟩ <;>
        simp [compile, chargedLayers, hn, hc, ih, CompiledInstrument.appendFree_length, Nat.add_comm]
    · simp [compile, chargedLayers, hn, ih]

/-- Removing unused rows preserves the actual coherent state at every angle. -/
theorem compile_eval (n : ℕ) (θ : ℝ) :
    purifiedState (P.compile n).initial θ (P.compile n).slots =
      purifiedState P.initial θ (P.potentialPrefix n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < T
    · by_cases hc : P.hasCall ⟨n, hn⟩
      · simp [compile, potentialPrefix, hn, hc, purifiedState, ih]
      · have hg := P.unused_generator ⟨n, hn⟩ hc
        simp only [compile, potentialPrefix, hn, ↓reduceDIte, hc, ↓reduceIte,
          CompiledInstrument.appendFree_eval, ih, purifiedState, QuerySlot.operator, hg,
          smul_zero, exp_zero, mul_one]
        rfl
    · simpa only [compile, potentialPrefix, hn, ↓reduceDIte] using ih

/-- The compiled charge is the literal maximum over terminal histories. -/
theorem compile_hardBudget [Nonempty A] : (P.compile T).slots.length = P.hardBudget :=
  (P.compile_length T).trans P.chargedLayers_eq_hardBudget

end InstrumentTree

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
