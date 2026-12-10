module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.InstrumentDensity
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.DyadicHardBudget
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RotationOracle

/-!

# Hard query lower bound with operational adaptive records
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open scoped BigOperators
open Finset

@[expose] public section

variable {Y E S H A : Type} [Fintype Y] [Fintype E] [Fintype S] [Fintype H] [Fintype A]
  [DecidableEq H] [DecidableEq A] {T : ℕ}

namespace InstrumentTree

/-- Change only the computational-basis placement of the registers. This is useful for
putting the public record outside the environment in the terminal partial trace. -/
noncomputable def reindex {I J : Type} [Fintype I] [Fintype J]
    (P : InstrumentTree I H A T) (layout : J ≃ H × A) : InstrumentTree J H A T where
  layout := layout
  initial := WithLp.toLp 2 fun j => P.initial (P.layout.symm (layout j))
  initial_bound := by
    have hSlice (h : H) : historySlice layout (WithLp.toLp 2 fun j =>
        P.initial (P.layout.symm (layout j))) h = historySlice P.layout P.initial h := by
      ext a
      simp only [historySlice_apply, Equiv.apply_symm_apply]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sq_history layout]
    simp_rw [hSlice]
    rw [← norm_sq_history P.layout]
    exact pow_le_pow_left₀ (norm_nonneg _) P.initial_bound 2
  live := P.live
  initial_live h hh := by
    ext a
    simp only [historySlice_apply, Equiv.apply_symm_apply]
    exact congrArg (fun v : Amplitudes A => v a) (P.initial_live h hh)
  oracle := P.oracle
  oracle_skew := P.oracle_skew
  oracle_contracts := P.oracle_contracts
  action := P.action
  parent := P.parent
  parent_live := P.parent_live
  kraus := P.kraus
  complete := P.complete
  halted_stays := P.halted_stays

omit [DecidableEq A] in
/-- Relabeling registers preserves each history's charge at every prefix. -/
theorem reindex_pathCharge {I J : Type} [Fintype I] [Fintype J]
    (P : InstrumentTree I H A T) (layout : J ≃ H × A) :
    ∀ n h, (P.reindex layout).pathCharge n h = P.pathCharge n h := by
  intro n h
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < T
    · simp only [pathCharge, hn, ↓reduceDIte]
      change (P.reindex layout).pathCharge n (P.parent ⟨n, hn⟩ h) + _ = _ + _
      rw [ih]
      rfl
    · simpa only [pathCharge, hn, ↓reduceDIte] using ih h

omit [DecidableEq A] in
/-- Relabeling registers preserves the amplitude at each resolved history. -/
theorem reindex_runBranch {I J : Type} [Fintype I] [Fintype J]
    (P : InstrumentTree I H A T) (layout : J ≃ H × A) (θ : ℝ) (n : ℕ) (h : H) :
    (P.reindex layout).runBranch θ n h = P.runBranch θ n h := by
  induction n generalizing h with
  | zero =>
    ext a
    simp only [runBranch, reindex, historySlice_apply, Equiv.apply_symm_apply]
  | succ n ih =>
    by_cases hn : n < T
    · have hLive : (P.reindex layout).live = P.live := rfl
      have hParent : (P.reindex layout).parent = P.parent := rfl
      simp only [runBranch, hn, ↓reduceDIte, hLive, hParent, ih]
      rfl
    · simpa only [runBranch, hn, ↓reduceDIte] using ih h

omit [DecidableEq A] in
/-- Relabeling registers keeps the structural maximum charge. -/
theorem reindex_hardBudget {I J : Type} [Fintype I] [Fintype J]
    (P : InstrumentTree I H A T) (layout : J ≃ H × A) :
    (P.reindex layout).hardBudget = P.hardBudget := by
  unfold hardBudget
  exact Finset.sup_congr rfl fun h _ => P.reindex_pathCharge layout T h

/-- The terminal public record and its subnormalized output density. Both private Kraus
history labels and discarded quantum coordinates are summed out. -/
noncomputable def terminalDensity (P : InstrumentTree (Y × (E × S)) H A T) (θ : ℝ) (y : Y) :
    Matrix S S ℂ :=
  fun i j => ∑ e : E,
    let p := P.layout (y, e, i)
    let q := P.layout (y, e, j)
    if p.1 = q.1 then P.runDensity θ T p.1 p.2 q.2 else 0

/-- The layout must put the public label and private history in classical coordinates:
varying the output-system coordinate of any record leaves its resolved history fixed. -/
def RecordsClassical (P : InstrumentTree (Y × (E × S)) H A T) : Prop :=
  ∀ y e i j, (P.layout (y, e, i)).1 = (P.layout (y, e, j)).1

/-- The compiled program preserves every matrix entry of each subnormalized
conditional output, and thus every event probability and every conditional state. -/
theorem compile_terminalDensity (P : InstrumentTree (Y × (E × S)) H A T)
    (hClassical : P.RecordsClassical) (θ : ℝ) (y : Y) :
    recordDensity (purifiedState (P.compile T).initial θ (P.compile T).slots) y =
      P.terminalDensity θ y := by
  have h (x : Y × (E × S)) :
      purifiedState (P.compile T).initial θ (P.compile T).slots x =
        P.runBranch θ T (P.layout x).1 (P.layout x).2 := by
    have hs := P.defer_branch θ T (P.layout x).1
    rw [← P.compile_eval] at hs
    simpa only [historySlice_apply, Prod.eta, Equiv.symm_apply_apply] using
      congrArg (fun v : Amplitudes A => v (P.layout x).2) hs
  ext i j
  simp only [recordDensity, terminalDensity, h, P.runDensity_eq,
    Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ite_eq_left (hClassical y e i j), hClassical y e i j]

/-- The right-hand side is the classical-quantum accuracy test on the executed terminal
branches. Its mass is obtained from the trace of the actual terminal density. -/
def TerminalAccuracy (P : InstrumentTree (Y × (E × S)) H A T)
    (θ : ℝ) (target : Matrix S S ℂ) (ε : ℝ) : Prop :=
  ∃ good : Finset Y,
    (2 / 3 ≤ ∑ y ∈ good, permutationScore (Equiv.refl S) (P.terminalDensity θ y)) ∧
    ∀ y ∈ good,
      let m := permutationScore (Equiv.refl S) (P.terminalDensity θ y)
      (P.terminalDensity θ y - (m : ℂ) • target).traceNorm ≤ 2 * ε * m

/-- Exact preservation of each record transports the complete conditional accuracy test. -/
theorem compile_terminalAccuracy (P : InstrumentTree (Y × (E × S)) H A T)
    (hClassical : P.RecordsClassical) (θ : ℝ) (target : Matrix S S ℂ) (ε : ℝ) :
    AccurateRecords (purifiedState (P.compile T).initial θ (P.compile T).slots) target ε ↔
      P.TerminalAccuracy θ target ε := by
  unfold AccurateRecords TerminalAccuracy
  simp_rw [P.compile_terminalDensity hClassical]

end InstrumentTree

/-- Accuracy of the executed instrument on both original dyadic source balls. -/
def DyadicInstrumentAccuracy {m : ℕ} (head tail : Fin m) (ρ Cfine Crough : ℝ)
    (P : InstrumentTree (Y × (E × Fin m)) H A T) : Prop :=
  (∀ θ x, AdmissibleDyadic 1 (ρ ^ 3) x (rotationObservation head tail θ) →
    P.TerminalAccuracy θ (solutionTarget x) (Cfine * ρ ^ 2)) ∧
  (∀ θ x, AdmissibleDyadic (1 / 4) (ρ ^ 3) x (rotationObservation head tail θ) →
    P.TerminalAccuracy θ (solutionTarget x) (Crough * ρ))

/-- A hard dyadic mode works against every finite instrument tree grouped by its charged
queries. The lower bound measures the maximum charge over its live terminal histories. -/
theorem dyadic_instrument_query_lower (Cfine Crough : ℝ) (hf : 0 ≤ Cfine) (hr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
          ∀ {Y E H A : Type} [Fintype Y] [Fintype E] [Fintype H] [Fintype A]
            [DecidableEq Y] [DecidableEq H] [DecidableEq A] [Nonempty A] [Nonempty (Y × (E × Fin m))]
            {T : ℕ} (P : InstrumentTree (Y × (E × Fin m)) H A T), P.RecordsClassical →
            DyadicInstrumentAccuracy ⟨0, hm⟩ tail ρ Cfine Crough P →
            1 / (192 * (R + 1)) < (P.hardBudget : ℝ) * ρ ^ 3 ∧
            1 / (128 * R) ≤ (P.hardBudget : ℝ) * ρ ^ 2 := by
  obtain ⟨R, hR, r, hr, hBounds⟩ := dyadic_purified_query_lower Cfine Crough hf hr
  refine ⟨R, hR, r, hr, ?_⟩
  intro ρ hρ hSmall m hm hSpectrum
  obtain ⟨tail, ht, hBudget⟩ := hBounds ρ hρ hSmall m hm hSpectrum
  refine ⟨tail, ht, ?_⟩
  intro Y E H A _ _ _ _ _ _ _ _ _ T P hClassical hAccuracy
  have h : DyadicRotationAccuracy ⟨0, hm⟩ tail ρ Cfine Crough
      (fun θ => purifiedState (P.compile T).initial θ (P.compile T).slots) :=
    ⟨fun θ x hx => (P.compile_terminalAccuracy hClassical ..).mpr (hAccuracy.1 θ x hx),
      fun θ x hx => (P.compile_terminalAccuracy hClassical ..).mpr (hAccuracy.2 θ x hx)⟩
  simpa only [P.compile_hardBudget] using hBudget _ _ (P.compile T).initial_bound h

section CanonicalRecord

variable {K W : Type} [Fintype K] [Fintype W] [DecidableEq Y] [DecidableEq S]
  [DecidableEq K] [DecidableEq W]

/-- The public label and private history are classical, and the workspace and output
register are quantum. The placement leaves the workspace private. -/
def recordLayout : (Y × ((K × W) × S)) ≃ (Y × K) × (W × S) :=
  (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodAssoc K W S)).trans
    (Equiv.prodAssoc Y K (W × S)).symm

omit [DecidableEq S] [DecidableEq W] in
/-- An arbitrary circuit with the stated classical and quantum registers has a
canonical output layout. The classical condition is a consequence of this layout. -/
theorem canonicalRecords {I : Type} [Fintype I]
    (P : InstrumentTree I (Y × K) (W × S) T) :
    (P.reindex recordLayout).RecordsClassical := by
  intro y e i j
  rfl

/-- Hard budgets for operational finite instruments with an actual public record.
The layout and all analytical hypotheses are discharged by the compilation. -/
theorem dyadic_recorded_query_lower (Cfine Crough : ℝ) (hf : 0 ≤ Cfine) (hr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
          ∀ {I Y K W : Type} [Fintype I] [Fintype Y] [Fintype K] [Fintype W]
            [DecidableEq Y] [DecidableEq K] [DecidableEq W]
            [Nonempty Y] [Nonempty K] [Nonempty W]
            {T : ℕ} (P : InstrumentTree I (Y × K) (W × Fin m) T),
            DyadicInstrumentAccuracy ⟨0, hm⟩ tail ρ Cfine Crough (P.reindex recordLayout) →
            1 / (192 * (R + 1)) < (P.hardBudget : ℝ) * ρ ^ 3 ∧
            1 / (128 * R) ≤ (P.hardBudget : ℝ) * ρ ^ 2 := by
  obtain ⟨R, hR, r, hr, hBounds⟩ := dyadic_instrument_query_lower Cfine Crough hf hr
  refine ⟨R, hR, r, hr, ?_⟩
  intro ρ hρ hSmall m hm hSpectrum
  obtain ⟨tail, ht, hBudget⟩ := hBounds ρ hρ hSmall m hm hSpectrum
  refine ⟨tail, ht, ?_⟩
  intro I Y K W _ _ _ _ _ _ _ _ _ _ T P hAccuracy
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [P.reindex_hardBudget] using
    hBudget (Y := Y) (E := K × W) (P.reindex recordLayout) (canonicalRecords P) hAccuracy

end CanonicalRecord

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
