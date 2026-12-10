import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphModel
import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The actual clean graph register, with its existing label retained

These are proof coordinates for the physical input/output subspace. They do
not implement a state loader, rank legal states, or enumerate configurations.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open scoped Classical

def graphLabelStart (n q degree : ℕ) : ℕ := 2 * n + 4 + compilerWorkCount q degree

/-- Literal two-bit spin encoding; all auxiliary bits are zero except the
existing label. Symbol 2 is vacancy, symbols 0 and 1 are its occupied colours. -/
def graphEncode (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) :
    Reg (compilerQubits n q degree) := fun w =>
  if h : w.val < 2 * n then
    (x ⟨w.val / 2, by omega⟩).val.testBit (w.val % 2)
  else if h : graphLabelStart n q degree ≤ w.val then
    label ⟨w.val - graphLabelStart n q degree, by
      have hh := w.isLt
      unfold compilerQubits at hh
      unfold graphLabelStart at *
      omega⟩
  else false

private theorem graphEncode_system (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool)
    (w : Fin (compilerQubits n q degree)) (u : Fin n) (b : Fin 2)
    (hw : w.val = 2 * u.val + b.val) : graphEncode n q degree x label w = (x u).val.testBit b.val := by
  have hu := u.isLt
  have hb := b.isLt
  have hs : w.val < 2 * n := by omega
  have hd : w.val / 2 = u.val := by omega
  have hm : w.val % 2 = b.val := by omega
  simp [graphEncode, hs, hd, hm]

theorem graphEncode_aux (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool)
    (w : Fin (compilerQubits n q degree)) (hl : 2 * n ≤ w.val)
    (hu : w.val < graphLabelStart n q degree) : graphEncode n q degree x label w = false := by
  simp [graphEncode, show ¬ w.val < 2 * n by omega, show ¬ graphLabelStart n q degree ≤ w.val by omega]

theorem graphEncode_label (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) (i : Fin q) :
    graphEncode n q degree x label (compilerLabelWire n q degree i) = label i := by
  have hsys : ¬ (compilerLabelWire n q degree i).val < 2 * n := by
    dsimp [compilerLabelWire]
    omega
  have hl : graphLabelStart n q degree ≤ (compilerLabelWire n q degree i).val := by
    dsimp [compilerLabelWire, graphLabelStart]
    omega
  rw [graphEncode, dif_neg hsys, dif_pos hl]
  congr 1
  apply Fin.ext
  simp [compilerLabelWire, graphLabelStart]

theorem graphEncode_siteLocal (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool)
    (site : Fin n) (k : Fin 9) :
    graphEncode n q degree x label (siteWire n q degree site k) = basis false (x site) 0 k := by
  have hwork : 3 ≤ compilerWorkCount q degree := by unfold compilerWorkCount; omega
  fin_cases k
  · exact graphEncode_system n q degree x label _ site 0 rfl
  · exact graphEncode_system n q degree x label _ site 1 rfl
  all_goals
    change graphEncode n q degree x label _ = false
    apply graphEncode_aux <;> dsimp [siteWire, graphLabelStart] <;> omega

/-- Every local basis replacement is the same literal configuration update,
including both occupied colours and vacancy, with all auxiliary bits clean. -/
theorem graphEncode_replace (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool)
    (site : Fin n) (j : Fin 3) :
    embed (siteWire n q degree site) (graphEncode n q degree x label) (basis false j 0) =
      graphEncode n q degree (Function.update x site j) label := by
  funext w
  by_cases hr : w ∈ Set.range (siteWire n q degree site)
  · obtain ⟨k, rfl⟩ := hr
    rw [embed_on _ (siteWire_injective n q degree site), graphEncode_siteLocal]
    simp
  · rw [embed_off _ _ _ w hr]
    by_cases hs : w.val < 2 * n
    · let u : Fin n := ⟨w.val / 2, by omega⟩
      have hne : u ≠ site := by
        intro he
        have hd : w.val / 2 = site.val := congrArg Fin.val he
        have hh : w.val = 2 * site.val ∨ w.val = 2 * site.val + 1 := by omega
        rcases hh with hh | hh
        · apply hr
          exact ⟨0, Fin.ext (by simpa [siteWire] using hh.symm)⟩
        · apply hr
          exact ⟨1, Fin.ext (by simpa [siteWire] using hh.symm)⟩
      simp only [graphEncode, dif_pos hs]
      rw [Function.update_of_ne hne]
    · simp only [graphEncode, dif_neg hs]

theorem graphEncode_work_clean (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) :
    ∀ w ∈ compilerWork n q degree, graphEncode n q degree x label w = false := by
  intro w hw
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  apply graphEncode_aux <;> dsimp [compilerWorkWire, graphLabelStart]
  · omega
  · have hk := k.isLt
    omega

theorem graphEncode_siteWork_clean (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) :
    ∀ w ∈ siteWork n q degree, graphEncode n q degree x label w = false :=
  fun w hw => graphEncode_work_clean n q degree x label w (List.mem_of_mem_take hw)

private theorem spinBits_injective : ∀ (j k : Fin 3),
    j.val.testBit 0 = k.val.testBit 0 → j.val.testBit 1 = k.val.testBit 1 → j = k := by decide +kernel

/-- Derived from actual bit coordinates, with no assumed isometry certificate. -/
theorem graphEncode_injective (n q degree : ℕ) :
    Function.Injective (fun p : SpinConfig n × (Fin q → Bool) => graphEncode n q degree p.1 p.2) := by
  rintro ⟨x, label⟩ ⟨y, label'⟩ he
  have hx : x = y := by
    funext site
    apply spinBits_injective
    · have h := congrFun he (siteWire n q degree site 0)
      simpa only [graphEncode_siteLocal, basis, Fin.val_zero] using h
    · have h := congrFun he (siteWire n q degree site 1)
      simpa only [graphEncode_siteLocal, basis, Fin.val_one] using h
  have hl : label = label' := by
    funext i
    have h := congrFun he (compilerLabelWire n q degree i)
    simpa only [graphEncode_label] using h
  exact Prod.ext hx hl

private theorem spin_high_true (j : Fin 3) : j.val.testBit 1 = true ↔ j = 2 := by
  fin_cases j <;> decide

/-- The physical high-bit AND really is the original graph vacancy predicate.
Only membership of the supplied adjacency row is used; no graph oracle is run. -/
theorem graphEncode_neighbour_predicate {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (x : SpinConfig n) (label : Fin q → Bool) :
    (ns.map (siteHigh n q degree)).all (graphEncode n q degree x label) =
      contextFree (colourContext G site x) := by
  rw [colourContext_free]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.decide_iff]
  rw [colouredFree_iff]
  constructor
  · intro h u hu
    have hh := h (siteHigh n q degree u) (List.mem_map.mpr ⟨u, (hmem u).mpr hu, rfl⟩)
    exact (spin_high_true (x u)).mp ((graphEncode_system n q degree x label _ u 1 rfl).symm.trans hh)
  · intro h w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [graphEncode_system n q degree x label _ u 1 rfl]
    exact (spin_high_true (x u)).mpr (h u ((hmem u).mp hu))

/-- All abstract site-entry premises are proved from the actual legal input. -/
theorem graphEncode_siteEntry {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (x : ColouredConfig G) (label : Fin q → Bool) :
    siteEntry (siteWire n q degree site) (graphEncode n q degree x.val label)
        (colourContext G site x.val) = graphEncode n q degree x.val label := by
  rw [siteEntry, colourContext_spin, graphEncode_replace]
  simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
