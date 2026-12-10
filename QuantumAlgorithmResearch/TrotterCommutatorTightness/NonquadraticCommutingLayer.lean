import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSeriesSupport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! A commuting source layer is pruned once using its initial interval.
All list positions, repeated source labels and signed scales are retained. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff)
open scoped Classical BigOperators

def sourceSeriesWord {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ) :
    PowerSeries (Joint (RegisterMatrix N)) :=
  (xs.map (fun z => sourceSeriesExp z a)).prod

def sourceSeriesConjList {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ)
    (F : PowerSeries (Joint (RegisterMatrix N))) :
    PowerSeries (Joint (RegisterMatrix N)) :=
  sourceSeriesWord xs a * F * sourceSeriesWord xs.reverse (-a)

def layerCommute {N : ℕ} (xs : List (TaggedStage N)) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, Commute (taggedValue x) (taggedValue y)

private theorem series_commute_of_coefficients {R : Type} [Ring R]
    (F G : PowerSeries R)
    (h : ∀ i j, Commute (PowerSeries.coeff i F) (PowerSeries.coeff j G)) :
    Commute F G := by
  change F*G=G*F
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_bij (fun ij _ => (ij.2,ij.1)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij ⊢
    omega
  · intro ij _ kl _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro ij hij
    refine ⟨(ij.2,ij.1), ?_, rfl⟩
    simp only [Finset.mem_antidiagonal] at hij ⊢
    omega
  · intro ij _
    exact (h ij.1 ij.2).eq

private theorem coefficientExp_commute_pair {R : Type} [Ring R] [Algebra ℝ R]
    (x y : R) (a b : ℝ) (h : Commute x y) :
    Commute (coefficientExp x a) (coefficientExp y b) := by
  apply series_commute_of_coefficients
  intro i j
  rw [coefficientExp_coeff, coefficientExp_coeff]
  change ((a^i/(i.factorial : ℝ)) • x^i) * ((b^j/(j.factorial : ℝ)) • y^j) =
    ((b^j/(j.factorial : ℝ)) • y^j) * ((a^i/(i.factorial : ℝ)) • x^i)
  simp only [smul_mul_smul_comm]
  rw [((h.pow_left i).pow_right j).eq,
    mul_comm (a^i/(i.factorial : ℝ)) (b^j/(j.factorial : ℝ))]

/-- Commuting actual signed generators give commuting formal exponentials
at independently chosen real time scales. -/
theorem sourceSeriesExp_commute {N : ℕ} (x y : TaggedStage N) (a b : ℝ)
    (h : Commute (taggedValue x) (taggedValue y)) :
    Commute (sourceSeriesExp x a) (sourceSeriesExp y b) :=
  coefficientExp_commute_pair (taggedValue x) (taggedValue y) a b h

@[simp] theorem sourceSeriesWord_nil (N : ℕ) (a : ℝ) :
    sourceSeriesWord ([] : List (TaggedStage N)) a = 1 := rfl

@[simp] theorem sourceSeriesWord_cons {N : ℕ} (z : TaggedStage N)
    (xs : List (TaggedStage N)) (a : ℝ) :
    sourceSeriesWord (z::xs) a = sourceSeriesExp z a * sourceSeriesWord xs a := rfl

theorem sourceSeriesWord_append {N : ℕ} (xs ys : List (TaggedStage N)) (a : ℝ) :
    sourceSeriesWord (xs++ys) a = sourceSeriesWord xs a * sourceSeriesWord ys a := by
  simp only [sourceSeriesWord, List.map_append, List.prod_append]

@[simp] theorem sourceSeriesConjList_nil {N : ℕ} (a : ℝ)
    (F : PowerSeries (Joint (RegisterMatrix N))) :
    sourceSeriesConjList [] a F = F := by
  simp only [sourceSeriesConjList, List.reverse_nil, sourceSeriesWord_nil, one_mul, mul_one]

theorem sourceSeriesConjList_cons {N : ℕ} (z : TaggedStage N)
    (xs : List (TaggedStage N)) (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N))) :
    sourceSeriesConjList (z::xs) a F =
      sourceSeriesExp z a * sourceSeriesConjList xs a F * sourceSeriesExp z (-a) := by
  unfold sourceSeriesConjList
  rw [sourceSeriesWord_cons, List.reverse_cons, sourceSeriesWord_append]
  simp only [sourceSeriesWord_cons, sourceSeriesWord_nil, mul_one]
  noncomm_ring

theorem sourceSeriesConjList_append {N : ℕ} (xs ys : List (TaggedStage N))
    (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N))) :
    sourceSeriesConjList (xs++ys) a F =
      sourceSeriesConjList xs a (sourceSeriesConjList ys a F) := by
  unfold sourceSeriesConjList
  rw [sourceSeriesWord_append, List.reverse_append, sourceSeriesWord_append]
  noncomm_ring

/-- A generator commuting with every original occurrence also commutes with
their complete formal word, with independently signed real time scales. -/
theorem sourceSeriesExp_commute_word {N : ℕ} (z : TaggedStage N)
    (xs : List (TaggedStage N)) (a b : ℝ)
    (h : ∀ x ∈ xs, Commute (taggedValue z) (taggedValue x)) :
    Commute (sourceSeriesExp z a) (sourceSeriesWord xs b) := by
  revert h
  induction xs with
  | nil =>
    intro _
    rw [sourceSeriesWord_nil]
    exact Commute.one_right _
  | cons x xs ih =>
    intro h
    rw [sourceSeriesWord_cons]
    exact (sourceSeriesExp_commute z x a b (h x List.mem_cons_self)).mul_right
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem commuting_head_conjugation_last {N : ℕ} (z : TaggedStage N)
    (xs : List (TaggedStage N)) (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N)))
    (h : ∀ x ∈ xs, Commute (taggedValue z) (taggedValue x)) :
    sourceSeriesConjList (z::xs) a F =
      sourceSeriesConjList xs a (sourceSeriesExp z a * F * sourceSeriesExp z (-a)) := by
  have hp := sourceSeriesExp_commute_word z xs a a h
  have hm := sourceSeriesExp_commute_word z xs.reverse (-a) (-a)
    (fun x hx => h x (List.mem_reverse.mp hx))
  unfold sourceSeriesConjList
  rw [sourceSeriesWord_cons, List.reverse_cons, sourceSeriesWord_append]
  simp only [sourceSeriesWord_cons, sourceSeriesWord_nil, mul_one]
  rw [hp.eq, ← hm.eq]
  noncomm_ring

/-- Filtering uses the initial interval once. Pairwise commutation moves a
discarded gate next to F before applying the exact one-gate pruning theorem. -/
theorem commutingLayer_filter_conjugation {N : ℕ} (lo hi : ℕ)
    (xs : List (TaggedStage N)) (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N)))
    (hF : SeriesSpatialSupport lo hi F) (hc : layerCommute xs) :
    sourceSeriesConjList xs a F =
      sourceSeriesConjList
        (xs.filter (fun z => decide (labelTouches lo hi z.2))) a F := by
  revert hc
  induction xs with
  | nil => intro _; rfl
  | cons z xs ih =>
    intro hc
    have ht : layerCommute xs := by
      intro x hx y hy
      exact hc x (List.mem_cons_of_mem z hx) y (List.mem_cons_of_mem z hy)
    have hz : ∀ x ∈ xs, Commute (taggedValue z) (taggedValue x) :=
      fun x hx => hc z List.mem_cons_self x (List.mem_cons_of_mem z hx)
    by_cases hzI : labelTouches lo hi z.2
    · have hf : (z::xs).filter (fun u => decide (labelTouches lo hi u.2)) =
          z :: xs.filter (fun u => decide (labelTouches lo hi u.2)) := by simp [hzI]
      rw [hf]
      simp only [sourceSeriesConjList_cons, ih ht]
    · have hf : (z::xs).filter (fun u => decide (labelTouches lo hi u.2)) =
          xs.filter (fun u => decide (labelTouches lo hi u.2)) := by simp [hzI]
      rw [hf, commuting_head_conjugation_last z xs a F hz,
        series_prune_of_not_touches lo hi F hF z hzI a]
      exact ih ht

/-- A word of gates inside a region preserves the region's source commutant.
No pairwise-commutation premise is needed for this support statement. -/
theorem sourceSeriesConjList_support {N : ℕ} (lo hi : ℕ)
    (xs : List (TaggedStage N)) (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N)))
    (hF : SeriesSpatialSupport lo hi F)
    (hxs : ∀ z ∈ xs, labelInside lo hi z.2) :
    SeriesSpatialSupport lo hi (sourceSeriesConjList xs a F) := by
  revert hxs
  induction xs with
  | nil =>
    intro _
    simpa only [sourceSeriesConjList_nil] using hF
  | cons z xs ih =>
    intro hxs
    rw [sourceSeriesConjList_cons]
    exact seriesSpatialSupport_conjugation lo hi lo hi (sourceSeriesConjList xs a F)
      (ih (fun x hx => hxs x (List.mem_cons_of_mem z hx))) le_rfl le_rfl z
      (hxs z List.mem_cons_self) a

/-- After exact pruning only retained gates need fit the containing interval. -/
theorem commutingLayer_filter_support {N : ℕ} (lo hi lo' hi' : ℕ)
    (xs : List (TaggedStage N)) (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N)))
    (hF : SeriesSpatialSupport lo hi F) (hc : layerCommute xs)
    (hl : lo' ≤ lo) (hh : hi ≤ hi')
    (hkept : ∀ z ∈ xs.filter (fun u => decide (labelTouches lo hi u.2)),
      labelInside lo' hi' z.2) :
    SeriesSpatialSupport lo' hi' (sourceSeriesConjList xs a F) := by
  rw [commutingLayer_filter_conjugation lo hi xs a F hF hc]
  exact sourceSeriesConjList_support lo' hi' _ a F
    (seriesSpatialSupport_mono lo hi lo' hi' F hF hl hh) hkept

#print axioms sourceSeriesWord
#print axioms sourceSeriesConjList
#print axioms layerCommute
#print axioms sourceSeriesExp_commute
#print axioms sourceSeriesWord_nil
#print axioms sourceSeriesWord_cons
#print axioms sourceSeriesWord_append
#print axioms sourceSeriesConjList_nil
#print axioms sourceSeriesConjList_cons
#print axioms sourceSeriesConjList_append
#print axioms sourceSeriesExp_commute_word
#print axioms commutingLayer_filter_conjugation
#print axioms sourceSeriesConjList_support
#print axioms commutingLayer_filter_support
end TrotterNonquadraticResearch
