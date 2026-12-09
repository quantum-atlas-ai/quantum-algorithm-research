import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPairs
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSupportCounts
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical

def labelLo {N : ℕ} : SourceLabel N → ℕ
  | .inl (j, _) => j.val
  | .inr e => e.val

def labelHi {N : ℕ} : SourceLabel N → ℕ
  | .inl (j, _) => j.val + 1
  | .inr e => e.val + 2

def labelInside {N : ℕ} (lo hi : ℕ) (s : SourceLabel N) : Prop :=
  lo ≤ labelLo s ∧ labelHi s ≤ hi

theorem labelLo_lt_hi {N : ℕ} (s : SourceLabel N) : labelLo s < labelHi s := by
  rcases s with ⟨j, b⟩ | e <;> simp only [labelLo, labelHi] <;> omega

theorem label_width_le_two {N : ℕ} (s : SourceLabel N) :
    labelHi s - labelLo s ≤ 2 := by
  rcases s with ⟨j, b⟩ | e <;> simp only [labelLo, labelHi] <;> omega

theorem labelHi_le_register {N : ℕ} (s : SourceLabel N) : labelHi s ≤ N := by
  rcases s with ⟨j, b⟩ | e
  · simp only [labelHi]
    exact j.isLt
  · simp only [labelHi]
    have he := e.isLt
    omega

theorem labelInside_register {N : ℕ} (s : SourceLabel N) : labelInside 0 N s :=
  ⟨Nat.zero_le _, labelHi_le_register s⟩

/-- A potential pair with a source supported inside an interval must touch it. -/
theorem labelTouches_of_inside_potentialPair {N : ℕ} (lo hi : ℕ)
    (u s : SourceLabel N) (hs : labelInside lo hi s) (hp : potentialPair u s) :
    labelTouches lo hi u := by
  rcases u with ⟨i, b⟩ | e <;> rcases s with ⟨j, c⟩ | f
  · simp only [labelInside, labelLo, labelHi] at hs
    have hv := congrArg Fin.val hp.1
    simp only [labelTouches]
    omega
  · simp only [labelInside, labelLo, labelHi] at hs
    change i = edgeLeft f ∨ i = edgeRight f at hp
    rcases hp with hp | hp
    · have hv := congrArg Fin.val hp
      simp only [edgeLeft] at hv
      simp only [labelTouches]
      omega
    · have hv := congrArg Fin.val hp
      simp only [edgeRight] at hv
      simp only [labelTouches]
      omega
  · simp only [labelInside, labelLo, labelHi] at hs
    change j = edgeLeft e ∨ j = edgeRight e at hp
    rcases hp with hp | hp
    · have hv := congrArg Fin.val hp
      simp only [edgeLeft] at hv
      simp only [labelTouches]
      omega
    · have hv := congrArg Fin.val hp
      simp only [edgeRight] at hv
      simp only [labelTouches]
      omega
  · exact False.elim hp

theorem not_potentialPair_of_not_touches {N : ℕ} (lo hi : ℕ)
    (u s : SourceLabel N) (hs : labelInside lo hi s) (hu : ¬ labelTouches lo hi u) :
    ¬ potentialPair u s := fun hp => hu (labelTouches_of_inside_potentialPair lo hi u s hs hp)

theorem labelTouches_mono {N : ℕ} (lo hi lo' hi' : ℕ) (s : SourceLabel N)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (hs : labelTouches lo hi s) :
    labelTouches lo' hi' s := by
  rcases s with ⟨j, b⟩ | e <;> simp only [labelTouches] at hs ⊢ <;> omega

theorem labelInside_mono {N : ℕ} (lo hi lo' hi' : ℕ) (s : SourceLabel N)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (hs : labelInside lo hi s) :
    labelInside lo' hi' s :=
  ⟨hlo.trans hs.1, hs.2.trans hhi⟩

def extendLo {N : ℕ} (lo : ℕ) (u : SourceLabel N) : ℕ := min lo (labelLo u)

def extendHi {N : ℕ} (hi : ℕ) (u : SourceLabel N) : ℕ := max hi (labelHi u)

theorem extend_interval_contains {N : ℕ} (lo hi : ℕ) (u : SourceLabel N) :
    extendLo lo u ≤ lo ∧ hi ≤ extendHi hi u ∧
      labelInside (extendLo lo u) (extendHi hi u) u :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩

theorem labelInside_extend_of_inside {N : ℕ} (lo hi : ℕ) (u s : SourceLabel N)
    (hs : labelInside lo hi s) : labelInside (extendLo lo u) (extendHi hi u) s :=
  labelInside_mono lo hi _ _ s (extend_interval_contains lo hi u).1
    (extend_interval_contains lo hi u).2.1 hs

theorem extend_interval_ordered {N : ℕ} (lo hi : ℕ) (u : SourceLabel N)
    (hlohi : lo ≤ hi) : extendLo lo u ≤ extendHi hi u :=
  (extend_interval_contains lo hi u).1.trans
    (hlohi.trans (extend_interval_contains lo hi u).2.1)

/-- Touching is essential: an arbitrary distant label need not have this bound. -/
theorem extend_width_le {N : ℕ} (lo hi : ℕ) (u : SourceLabel N)
    (hlohi : lo ≤ hi) (hu : labelTouches lo hi u) :
    extendHi hi u - extendLo lo u ≤ hi - lo + 1 := by
  rcases u with ⟨j, b⟩ | e <;>
    simp only [labelTouches] at hu <;>
    simp only [extendHi, extendLo, labelHi, labelLo] <;> omega

theorem labels_inside_hull {N : ℕ} (s t : SourceLabel N) :
    labelInside (min (labelLo s) (labelLo t)) (max (labelHi s) (labelHi t)) s ∧
      labelInside (min (labelLo s) (labelLo t)) (max (labelHi s) (labelHi t)) t :=
  ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩

theorem potentialPair_hull_width {N : ℕ} (s t : SourceLabel N)
    (hp : potentialPair s t) :
    max (labelHi s) (labelHi t) - min (labelLo s) (labelLo t) ≤ 2 := by
  rcases s with ⟨i, b⟩ | e <;> rcases t with ⟨j, c⟩ | f
  · have hv := congrArg Fin.val hp.1
    simp only [labelHi, labelLo]
    omega
  · change i = edgeLeft f ∨ i = edgeRight f at hp
    rcases hp with hp | hp
    · have hv := congrArg Fin.val hp
      simp only [edgeLeft] at hv
      simp only [labelHi, labelLo]
      omega
    · have hv := congrArg Fin.val hp
      simp only [edgeRight] at hv
      simp only [labelHi, labelLo]
      omega
  · change j = edgeLeft e ∨ j = edgeRight e at hp
    rcases hp with hp | hp
    · have hv := congrArg Fin.val hp
      simp only [edgeLeft] at hv
      simp only [labelHi, labelLo]
      omega
    · have hv := congrArg Fin.val hp
      simp only [edgeRight] at hv
      simp only [labelHi, labelLo]
      omega
  · exact False.elim hp

#print axioms labelLo_lt_hi
#print axioms label_width_le_two
#print axioms labelHi_le_register
#print axioms labelInside_register
#print axioms labelTouches_of_inside_potentialPair
#print axioms not_potentialPair_of_not_touches
#print axioms labelTouches_mono
#print axioms labelInside_mono
#print axioms extend_interval_contains
#print axioms labelInside_extend_of_inside
#print axioms extend_interval_ordered
#print axioms extend_width_le
#print axioms labels_inside_hull
#print axioms potentialPair_hull_width
end TrotterNonquadraticResearch
