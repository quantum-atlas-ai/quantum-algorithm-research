import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCommutingLayer
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLayerGeometry
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! A finite cone for actual source layers. Layer data records only gate
commutation, source kind and original occurrence multiplicity. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators

theorem sourceSeriesWord_reverse_inverse {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ) :
    sourceSeriesWord xs a * sourceSeriesWord xs.reverse (-a) = 1 := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [sourceSeriesWord_cons, List.reverse_cons, sourceSeriesWord_append]
    simp only [sourceSeriesWord_cons, sourceSeriesWord_nil, mul_one]
    calc
      _ = sourceSeriesExp z a *
          (sourceSeriesWord xs a * sourceSeriesWord xs.reverse (-a)) *
          sourceSeriesExp z (-a) := by noncomm_ring
      _ = 1 := by rw [ih, mul_one, sourceSeriesExp_inverse]

/-- Equality of forward formal words gives equality of their inverse words
without cancellation in the noncommutative coefficient ring. -/
theorem sourceSeriesConjList_eq_of_word_eq {N : ℕ} (xs ys : List (TaggedStage N))
    (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N)))
    (h : sourceSeriesWord xs a = sourceSeriesWord ys a) :
    sourceSeriesConjList xs a F = sourceSeriesConjList ys a F := by
  have hx : sourceSeriesWord xs.reverse (-a) * sourceSeriesWord xs a = 1 := by
    simpa only [List.reverse_reverse, neg_neg] using
      sourceSeriesWord_reverse_inverse xs.reverse (-a)
  have hy := sourceSeriesWord_reverse_inverse ys a
  have he : sourceSeriesWord xs.reverse (-a) = sourceSeriesWord ys.reverse (-a) := by
    calc
      _ = sourceSeriesWord xs.reverse (-a) *
          (sourceSeriesWord ys a * sourceSeriesWord ys.reverse (-a)) := by rw [hy,mul_one]
      _ = (sourceSeriesWord xs.reverse (-a) * sourceSeriesWord xs a) *
          sourceSeriesWord ys.reverse (-a) := by rw [h]; noncomm_ring
      _ = _ := by rw [hx,one_mul]
  simp only [sourceSeriesConjList,h,he]

/-- `none` is a ZZ layer; `some b` is one onsite species. These are
structural source facts, not hypotheses about a target error or a cone. -/
structure LocalSourceLayer (N : ℕ) where
  shape : Option Bool
  gates : List (TaggedStage N)
  commutes : layerCommute gates
  kind : ∀ z ∈ gates, match shape with
    | none => IsBondLabel z.2
    | some b => IsOnsiteLabel b z.2
  multiplicity : ∀ l, labelMultiplicity gates l ≤ if shape.isNone then 2 else 1

def layerBondWeight {N : ℕ} (L : LocalSourceLayer N) : ℕ :=
  if L.shape.isNone then 1 else 0

def layerLo {N : ℕ} (L : LocalSourceLayer N) (lo : ℕ) : ℕ :=
  if L.shape.isNone then lo-1 else lo

def layerHi {N : ℕ} (L : LocalSourceLayer N) (hi : ℕ) : ℕ :=
  if L.shape.isNone then hi+1 else hi

def layerBondCount {N : ℕ} (Ls : List (LocalSourceLayer N)) : ℕ :=
  (Ls.map layerBondWeight).sum

def layerGates {N : ℕ} (Ls : List (LocalSourceLayer N)) : List (TaggedStage N) :=
  Ls.flatMap LocalSourceLayer.gates

private theorem layer_interval {N : ℕ} (L : LocalSourceLayer N) (lo hi : ℕ)
    (hh : lo ≤ hi) :
    layerLo L lo ≤ lo ∧ hi ≤ layerHi L hi ∧ layerLo L lo ≤ layerHi L hi ∧
      layerHi L hi-layerLo L lo ≤ hi-lo+2*layerBondWeight L := by
  cases hs : L.shape with
  | none => simpa [layerLo,layerHi,layerBondWeight,hs] using expanded_interval_geometry lo hi hh
  | some b => simp [layerLo,layerHi,layerBondWeight,hs,hh]

private theorem layer_kept_length {N : ℕ} (L : LocalSourceLayer N) (lo hi : ℕ)
    (hh : lo ≤ hi) :
    (L.gates.filter (fun z => decide (labelTouches lo hi z.2))).length ≤ 2*(hi-lo+1) := by
  cases hs : L.shape with
  | none =>
    exact retained_bond_twice lo hi L.gates hh
      (fun z hz => by simpa [hs] using L.kind z hz)
      (fun l => by simpa [hs] using L.multiplicity l)
  | some b =>
    have h := retained_onsite_once b lo hi L.gates
      (fun z hz => by simpa [hs] using L.kind z hz)
      (fun l => by simpa [hs] using L.multiplicity l)
    omega

private theorem layer_kept_support {N : ℕ} (L : LocalSourceLayer N) (lo hi : ℕ)
    (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N)))
    (hF : SeriesSpatialSupport lo hi F) :
    SeriesSpatialSupport (layerLo L lo) (layerHi L hi)
      (sourceSeriesConjList
        (L.gates.filter (fun z => decide (labelTouches lo hi z.2))) a F) := by
  have hcontains : layerLo L lo ≤ lo ∧ hi ≤ layerHi L hi := by
    cases hs : L.shape <;> simp [layerLo,layerHi,hs]
  apply sourceSeriesConjList_support _ _ _ a F
    (seriesSpatialSupport_mono lo hi _ _ F hF hcontains.1 hcontains.2)
  intro z hz
  have hzmem := (List.mem_filter.mp hz).1
  have ht : labelTouches lo hi z.2 := of_decide_eq_true (List.mem_filter.mp hz).2
  cases hs : L.shape with
  | none =>
    have hk : IsBondLabel z.2 := by simpa [hs] using L.kind z hzmem
    simpa [layerLo,layerHi,hs] using bond_touch_inside_expanded lo hi z.2 hk ht
  | some b =>
    have hk : IsOnsiteLabel b z.2 := by simpa [hs] using L.kind z hzmem
    simpa [layerLo,layerHi,hs] using onsite_touch_inside lo hi b z.2 hk ht

/-- A cone is an exact formal conjugation equality, with a support interval and an
occurrence bound independent of register size. Only ZZ layers enlarge it. -/
theorem localSourceLayers_cone {N : ℕ} (Ls : List (LocalSourceLayer N))
    (lo hi : ℕ) (hh : lo ≤ hi) (a : ℝ)
    (F : PowerSeries (Joint (RegisterMatrix N))) (hF : SeriesSpatialSupport lo hi F) :
    ∃ (ys : List (TaggedStage N)) (lo' hi' : ℕ),
      lo' ≤ lo ∧ hi ≤ hi' ∧ lo' ≤ hi' ∧
      hi'-lo' ≤ hi-lo+2*layerBondCount Ls ∧
      sourceSeriesConjList (layerGates Ls) a F = sourceSeriesConjList ys a F ∧
      SeriesSpatialSupport lo' hi' (sourceSeriesConjList ys a F) ∧
      ys.length ≤ 2*Ls.length*(hi-lo+2*layerBondCount Ls+1) ∧
      (∀ z ∈ ys, ∃ L ∈ Ls, z ∈ L.gates) ∧ ys.Sublist (layerGates Ls) := by
  induction Ls with
  | nil =>
    refine ⟨[],lo,hi,le_rfl,le_rfl,hh,?_,?_,?_,?_,?_,?_⟩
    · simp [layerBondCount]
    · rfl
    · simpa using hF
    · simp
    · simp
    · exact List.Sublist.refl []
  | cons L Ls ih =>
    obtain ⟨ys,l,h,hl,hh',hlh,hw,he,hsp,hlen,hmem,hsub⟩ := ih
    let kept := L.gates.filter (fun z => decide (labelTouches l h z.2))
    have hI := layer_interval L l h hlh
    have hcount : layerBondCount (L::Ls)=layerBondWeight L+layerBondCount Ls := rfl
    have hbound : h-l ≤ hi-lo+2*layerBondCount (L::Ls) := by omega
    have hsmall : hi-lo+2*layerBondCount Ls ≤ hi-lo+2*layerBondCount (L::Ls) := by omega
    have hklen : kept.length ≤ 2*(hi-lo+2*layerBondCount (L::Ls)+1) :=
      (layer_kept_length L l h hlh).trans
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hbound 1))
    have hylen : ys.length ≤ 2*Ls.length*(hi-lo+2*layerBondCount (L::Ls)+1) :=
      hlen.trans (Nat.mul_le_mul_left (2*Ls.length) (Nat.add_le_add_right hsmall 1))
    refine ⟨kept++ys,layerLo L l,layerHi L h,hI.1.trans hl,hh'.trans hI.2.1,
      hI.2.2.1,?_,?_,?_,?_,?_,?_⟩
    · have hw' := hI.2.2.2
      omega
    · change sourceSeriesConjList (L.gates++layerGates Ls) a F = _
      rw [sourceSeriesConjList_append,he,
        commutingLayer_filter_conjugation l h L.gates a _ hsp L.commutes,
        ← sourceSeriesConjList_append]
    · rw [sourceSeriesConjList_append]
      exact layer_kept_support L l h a _ hsp
    · calc
        _ = kept.length+ys.length := List.length_append
        _ ≤ 2*(hi-lo+2*layerBondCount (L::Ls)+1)+
            2*Ls.length*(hi-lo+2*layerBondCount (L::Ls)+1) := Nat.add_le_add hklen hylen
        _ = _ := by simp only [List.length_cons]; ring
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ⟨L,List.mem_cons_self,(List.mem_filter.mp hz).1⟩
      · obtain ⟨M,hM,hz⟩ := hmem z hz
        exact ⟨M,List.mem_cons_of_mem L hM,hz⟩
    · exact (List.filter_sublist (p := fun z => decide (labelTouches l h z.2))
        (l := L.gates)).append hsub

#print axioms sourceSeriesWord_reverse_inverse
#print axioms sourceSeriesConjList_eq_of_word_eq
#print axioms LocalSourceLayer
#print axioms localSourceLayers_cone
end TrotterNonquadraticResearch
