module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Image

set_option autoImplicit false

/-!

# Relaxed one-singleton promise family

Primary source: Belovs, arXiv:2604.05133v1, Definitions 4.3, 4.7 and 4.8,
Proposition 4.4 and Theorem 6.16.

The cited query model scores a designated block of the hidden partition.
On the relaxed equal-element inputs, that block is not always a function of
the oracle string, while the Boolean question “does some repeated letter
exist?” is constantly true on the one-singleton family below. Proposition 4.4
folds the resulting strict/relaxed gap into a factor `1 + O(n²/q)` under the
hypothesis `q = Ω(n²)`. The theorems here compute the gap exactly, with no
asymptotic envelope: after every input symbol has been read, at least
`q * (n - 1)` hidden types are still missed, and one explicit function of the
whole string meets that count.

This does not solve Boolean semiring matrix multiplication. It does not
expand the search-to-decision sentence after Theorem 6.16, and it does not
remove the alphabet hypothesis from the query lower bound.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.BooleanSemiringMatmul

open Classical

/-- Hidden singleton index `μ`, block value `bv`, singleton value `sv`. -/
abbrev Outcome (n q : ℕ) := Fin n × Fin q × Fin q

/-- Relaxed string: the singleton carries `singVal`, every other index carries `blockVal`. -/
def relaxedString {n q : ℕ} (μ : Fin n) (blockVal singVal : Fin q) : Fin n → Fin q :=
  fun i => if i = μ then singVal else blockVal

lemma relaxedString_eq {n q : ℕ} (μ : Fin n) (blockVal singVal : Fin q) :
    relaxedString μ blockVal singVal μ = singVal := by
  unfold relaxedString
  simp

lemma relaxedString_ne {n q : ℕ} {μ i : Fin n} (blockVal singVal : Fin q) (h : i ≠ μ) :
    relaxedString μ blockVal singVal i = blockVal := by
  unfold relaxedString
  simp [h]

lemma relaxedString_const {n q : ℕ} (μ : Fin n) (a : Fin q) :
    relaxedString μ a a = fun _ => a := by
  funext i
  by_cases h : i = μ
  · simp [relaxedString, h]
  · simp [relaxedString, h]

theorem relaxedString_const_indep {n q : ℕ} (μ μ' : Fin n) (a : Fin q) :
    relaxedString μ a a = relaxedString μ' a a := by
  rw [relaxedString_const μ a, relaxedString_const μ' a]

/-- Boolean output: some two indices carry the same letter. -/
def hasEqualPair {n q : ℕ} (y : Fin n → Fin q) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ y i = y j

lemma pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (by decide : (0 : ℕ) < 3) hn

lemma one_le_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ n :=
  Nat.le_trans (by decide : (1 : ℕ) ≤ 3) hn

lemma nat_sub_one_ne_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : n - 1 ≠ 1 := by
  intro heq
  have hn2 : n = 1 + (n - 1) := (Nat.add_sub_of_le (one_le_of_three_le hn)).symm
  rw [heq] at hn2
  simp at hn2
  exact absurd (hn2 ▸ hn) (by decide : ¬ (3 : ℕ) ≤ 2)

theorem hasEqualPair_relaxed {n q : ℕ} (hn : 3 ≤ n) (μ : Fin n)
    (blockVal singVal : Fin q) : hasEqualPair (relaxedString μ blockVal singVal) := by
  have h0 : 0 < n := pos_of_three_le hn
  have h1 : 1 < n := Nat.lt_of_lt_of_le (by decide : (1 : ℕ) < 3) hn
  have h2 : 2 < n := Nat.lt_of_lt_of_le (by decide : (2 : ℕ) < 3) hn
  let z : Fin n := ⟨0, h0⟩
  let o : Fin n := ⟨1, h1⟩
  let t : Fin n := ⟨2, h2⟩
  have zne_o : z ≠ o := by
    intro h
    exact absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 1)
  have zne_t : z ≠ t := by
    intro h
    exact absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 2)
  have one_t : o ≠ t := by
    intro h
    exact absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 2)
  by_cases hμz : μ = z
  · have ho : o ≠ μ := by
      intro h
      exact zne_o (hμz.symm.trans h.symm)
    have ht : t ≠ μ := by
      intro h
      exact zne_t (hμz.symm.trans h.symm)
    refine ⟨o, t, one_t, ?_⟩
    rw [relaxedString_ne blockVal singVal ho, relaxedString_ne blockVal singVal ht]
  · by_cases hμo : μ = o
    · have hz : z ≠ μ := by
        intro h
        exact zne_o (h.trans hμo)
      have ht : t ≠ μ := by
        intro h
        exact one_t (hμo.symm.trans h.symm)
      refine ⟨z, t, zne_t, ?_⟩
      rw [relaxedString_ne blockVal singVal hz, relaxedString_ne blockVal singVal ht]
    · have hz : z ≠ μ := by
        intro h
        exact hμz h.symm
      have ho : o ≠ μ := by
        intro h
        exact hμo h.symm
      refine ⟨z, o, zne_o, ?_⟩
      rw [relaxedString_ne blockVal singVal hz, relaxedString_ne blockVal singVal ho]

def valueCount {n q : ℕ} (y : Fin n → Fin q) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => y j = y i).card

lemma valueCount_singleton {n q : ℕ} {μ : Fin n} {blockVal singVal : Fin q}
    (h : blockVal ≠ singVal) : valueCount (relaxedString μ blockVal singVal) μ = 1 := by
  unfold valueCount
  have hfilter :
      (Finset.univ.filter fun j : Fin n =>
          relaxedString μ blockVal singVal j = relaxedString μ blockVal singVal μ) = {μ} := by
    ext j
    constructor
    · intro hj
      have hjv := (Finset.mem_filter.mp hj).2
      rw [relaxedString_eq] at hjv
      by_cases hjm : j = μ
      · exact Finset.mem_singleton.mpr hjm
      · rw [relaxedString_ne blockVal singVal hjm] at hjv
        exact absurd hjv h
    · intro hj
      have hjm : j = μ := Finset.mem_singleton.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [hjm, relaxedString_eq]
  rw [hfilter, Finset.card_singleton]

lemma valueCount_block {n q : ℕ} {μ i : Fin n} {blockVal singVal : Fin q}
    (h : blockVal ≠ singVal) (hi : i ≠ μ) :
    valueCount (relaxedString μ blockVal singVal) i = n - 1 := by
  unfold valueCount
  have hyi : relaxedString μ blockVal singVal i = blockVal :=
    relaxedString_ne blockVal singVal hi
  have hfilter :
      (Finset.univ.filter fun j : Fin n =>
          relaxedString μ blockVal singVal j = relaxedString μ blockVal singVal i) =
        Finset.univ.erase μ := by
    ext j
    constructor
    · intro hj
      have hjv := (Finset.mem_filter.mp hj).2
      rw [hyi] at hjv
      by_cases hjm : j = μ
      · rw [hjm, relaxedString_eq] at hjv
        exact absurd hjv.symm h
      · exact Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩
    · intro hj
      rcases Finset.mem_erase.mp hj with ⟨hjm, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [relaxedString_ne blockVal singVal hjm, hyi]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]

lemma valueCount_const_all {n q : ℕ} {μ i : Fin n} {a : Fin q} :
    valueCount (relaxedString μ a a) i = n := by
  unfold valueCount
  have hfilter :
      (Finset.univ.filter fun j : Fin n =>
          relaxedString μ a a j = relaxedString μ a a i) = Finset.univ := by
    ext j
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [relaxedString_const]
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- Full input access. On a unique deviant letter, return its index; otherwise return `0`. -/
noncomputable def fullAccessWitness {n q : ℕ} (hn0 : 0 < n) (y : Fin n → Fin q) : Fin n :=
  if h : ∃ i : Fin n, valueCount y i = 1 then Classical.choose h else ⟨0, hn0⟩

lemma fullAccessWitness_off {n q : ℕ} (hn0 : 0 < n) (hn : 3 ≤ n) (μ : Fin n)
    {blockVal singVal : Fin q} (h : blockVal ≠ singVal) :
    fullAccessWitness hn0 (relaxedString μ blockVal singVal) = μ := by
  unfold fullAccessWitness
  split_ifs with hex
  · have hspec := Classical.choose_spec hex
    by_contra hne
    have hcount := valueCount_block h hne
    rw [hspec] at hcount
    exact absurd hcount.symm (nat_sub_one_ne_one_of_three_le hn)
  · exact absurd ⟨μ, valueCount_singleton h⟩ hex

lemma fullAccessWitness_const {n q : ℕ} (hn0 : 0 < n) (hn : 3 ≤ n) (μ : Fin n) (a : Fin q) :
    fullAccessWitness hn0 (relaxedString μ a a) = ⟨0, hn0⟩ := by
  unfold fullAccessWitness
  split_ifs with hex
  · rcases hex with ⟨i, hi⟩
    rw [valueCount_const_all (μ := μ) (i := i) (a := a)] at hi
    exact absurd (hi ▸ hn) (by decide : ¬ (3 : ℕ) ≤ 1)
  · rfl

def successFinset (n q : ℕ) (f : (Fin n → Fin q) → Fin n) : Finset (Outcome n q) :=
  Finset.univ.filter fun o => f (relaxedString o.1 o.2.1 o.2.2) = o.1

def offOutcomes (n q : ℕ) : Finset (Outcome n q) :=
  Finset.univ.filter fun o => ¬ o.2.1 = o.2.2

def constOutcomes (n q : ℕ) : Finset (Outcome n q) :=
  Finset.univ.filter fun o => o.2.1 = o.2.2

def diagHit (n q : ℕ) (hn0 : 0 < n) : Finset (Outcome n q) :=
  Finset.univ.filter fun o => o.2.1 = o.2.2 ∧ o.1 = ⟨0, hn0⟩

lemma card_outcome (n q : ℕ) :
    Finset.card (Finset.univ : Finset (Outcome n q)) = n * q * q := by
  rw [Finset.card_univ]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

lemma card_constOutcomes (n q : ℕ) : Finset.card (constOutcomes n q) = n * q := by
  classical
  let g : Fin n × Fin q → Outcome n q := fun p => (p.1, p.2, p.2)
  have hinj : Function.Injective g := by
    intro p p' h
    cases p with
    | mk μ a =>
      cases p' with
      | mk μ' a' =>
        have h1 := congrArg (fun o : Outcome n q => o.1) h
        have h2 := congrArg (fun o : Outcome n q => o.2.1) h
        subst h1
        subst h2
        rfl
  have himg : Finset.image g Finset.univ = constOutcomes n q := by
    ext o
    constructor
    · intro ho
      rcases Finset.mem_image.mp ho with ⟨p, _, hp⟩
      cases p with
      | mk μ a =>
        subst hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro ho
      cases o with
      | mk μ p =>
        cases p with
        | mk bv sv =>
          have heq : bv = sv := (Finset.mem_filter.mp ho).2
          subst heq
          exact Finset.mem_image.mpr ⟨(μ, bv), Finset.mem_univ _, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

lemma card_off (n q : ℕ) : Finset.card (offOutcomes n q) = n * q * (q - 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Outcome n q))) (fun o => o.2.1 = o.2.2)
  have hsum :
      Finset.card (constOutcomes n q) + Finset.card (offOutcomes n q) =
        Finset.card (Finset.univ : Finset (Outcome n q)) := by
    simpa [constOutcomes, offOutcomes] using hsplit
  rw [card_constOutcomes n q, card_outcome n q] at hsum
  have hdiff : n * q * (q - 1) = n * q * q - n * q := by
    simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (n * q) q 1
  calc
    Finset.card (offOutcomes n q)
        = n * q + Finset.card (offOutcomes n q) - n * q := by rw [Nat.add_sub_cancel_left]
    _ = n * q * q - n * q := by rw [hsum]
    _ = n * q * (q - 1) := by rw [← hdiff]

lemma card_diagHit (n q : ℕ) (hn0 : 0 < n) : Finset.card (diagHit n q hn0) = q := by
  classical
  let g : Fin q → Outcome n q := fun a => (⟨0, hn0⟩, a, a)
  have hinj : Function.Injective g := by
    intro a b h
    exact congrArg (fun o : Outcome n q => o.2.1) h
  have himg : Finset.image g Finset.univ = diagHit n q hn0 := by
    ext o
    constructor
    · intro ho
      rcases Finset.mem_image.mp ho with ⟨a, _, ha⟩
      subst ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩
    · intro ho
      cases o with
      | mk μ p =>
        cases p with
        | mk bv sv =>
          have heq : bv = sv := (Finset.mem_filter.mp ho).2.1
          have hμ : μ = ⟨0, hn0⟩ := (Finset.mem_filter.mp ho).2.2
          subst heq
          subst hμ
          exact Finset.mem_image.mpr ⟨bv, Finset.mem_univ _, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma card_const_success_le {n q : ℕ} (f : (Fin n → Fin q) → Fin n) :
    Finset.card ((successFinset n q f).filter fun o => o.2.1 = o.2.2) ≤ q := by
  classical
  let s := (successFinset n q f).filter fun o => o.2.1 = o.2.2
  let g : Fin q → Outcome n q := fun a => (f (fun _ => a), a, a)
  have hsub : s ⊆ Finset.image g Finset.univ := by
    intro o ho
    cases o with
    | mk μ p =>
      cases p with
      | mk bv sv =>
        have hsucc : (μ, bv, sv) ∈ successFinset n q f := (Finset.mem_filter.mp ho).1
        have heq : bv = sv := (Finset.mem_filter.mp ho).2
        have hf : f (relaxedString μ bv sv) = μ := (Finset.mem_filter.mp hsucc).2
        subst heq
        have hμ : μ = f (fun _ => bv) := by rw [← hf, relaxedString_const μ bv]
        subst hμ
        exact Finset.mem_image.mpr ⟨bv, Finset.mem_univ _, rfl⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  simpa [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := g))

lemma off_success_card_le {n q : ℕ} (f : (Fin n → Fin q) → Fin n) :
    Finset.card ((successFinset n q f).filter fun o => ¬ o.2.1 = o.2.2) ≤
      n * q * (q - 1) := by
  refine le_trans (Finset.card_le_card ?_) (le_of_eq (card_off n q))
  intro o ho
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2⟩

theorem witness_success_card_le {n q : ℕ} (f : (Fin n → Fin q) → Fin n) :
    Finset.card (successFinset n q f) ≤ n * q * (q - 1) + q := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := successFinset n q f) (fun o => o.2.1 = o.2.2)
  calc
    Finset.card (successFinset n q f)
        = Finset.card ((successFinset n q f).filter fun o => o.2.1 = o.2.2) +
            Finset.card ((successFinset n q f).filter fun o => ¬ o.2.1 = o.2.2) :=
          hsplit.symm
    _ ≤ q + (n * q * (q - 1)) :=
          Nat.add_le_add (card_const_success_le f) (off_success_card_le f)
    _ = n * q * (q - 1) + q := by rw [Nat.add_comm]

lemma residual_count (n q : ℕ) (hn : 1 ≤ n) :
    n * q * (q - 1) + q + q * (n - 1) = n * q * q := by
  have hsub : n * q * (q - 1) = n * q * q - n * q := by
    simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (n * q) q 1
  have hle : n * q ≤ n * q * q := by
    cases q with
    | zero => simp
    | succ q =>
        rw [Nat.mul_succ (n * (q + 1)) q]
        exact Nat.le_add_left (n * (q + 1)) ((n * (q + 1)) * q)
  have hq : q + q * (n - 1) = n * q := by
    calc
      q + q * (n - 1) = q * 1 + q * (n - 1) := by rw [Nat.mul_one]
      _ = q * (1 + (n - 1)) := by rw [← Nat.mul_add]
      _ = q * n := by rw [Nat.add_sub_of_le hn]
      _ = n * q := by rw [Nat.mul_comm]
  calc
    n * q * (q - 1) + q + q * (n - 1)
        = n * q * (q - 1) + (q + q * (n - 1)) := by rw [Nat.add_assoc]
    _ = (n * q * q - n * q) + n * q := by rw [hsub, hq]
    _ = n * q * q := Nat.sub_add_cancel hle

lemma off_diagHit_disjoint (n q : ℕ) (hn0 : 0 < n) :
    Disjoint (offOutcomes n q) (diagHit n q hn0) := by
  refine Finset.disjoint_left.mpr ?_
  intro o ho hd
  exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hd).2.1

theorem success_optimal {n q : ℕ} (hn : 3 ≤ n) :
    successFinset n q (fullAccessWitness (pos_of_three_le hn)) =
      offOutcomes n q ∪ diagHit n q (pos_of_three_le hn) := by
  ext o
  constructor
  · intro ho
    obtain ⟨μ, bv, sv⟩ := o
    have hf : fullAccessWitness (pos_of_three_le hn) (relaxedString μ bv sv) = μ :=
      (Finset.mem_filter.mp ho).2
    by_cases h : bv = sv
    · subst h
      have hw := fullAccessWitness_const (pos_of_three_le hn) hn μ bv
      have hμ : μ = ⟨0, pos_of_three_le hn⟩ := hf.symm.trans hw
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, hμ⟩⟩))
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro ho
    rcases Finset.mem_union.mp ho with hoff | hdiag
    · obtain ⟨μ, bv, sv⟩ := o
      have hne : bv ≠ sv := (Finset.mem_filter.mp hoff).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fullAccessWitness_off (pos_of_three_le hn) hn μ hne⟩
    · obtain ⟨μ, bv, sv⟩ := o
      have heq : bv = sv := (Finset.mem_filter.mp hdiag).2.1
      have hμ : μ = ⟨0, pos_of_three_le hn⟩ := (Finset.mem_filter.mp hdiag).2.2
      subst heq
      subst hμ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          fullAccessWitness_const (pos_of_three_le hn) hn ⟨0, pos_of_three_le hn⟩ bv⟩

theorem optimal_success_card {n q : ℕ} (hn : 3 ≤ n) :
    Finset.card (successFinset n q (fullAccessWitness (pos_of_three_le hn))) =
      n * q * (q - 1) + q := by
  rw [success_optimal hn, Finset.card_union_of_disjoint (off_diagHit_disjoint n q _), card_off,
    card_diagHit]

theorem witness_failure_lowerBound {n q : ℕ} (hn : 3 ≤ n)
    (f : (Fin n → Fin q) → Fin n) :
    Finset.card (successFinset n q f) + q * (n - 1) ≤ n * q * q := by
  calc
    Finset.card (successFinset n q f) + q * (n - 1)
        ≤ n * q * (q - 1) + q + q * (n - 1) :=
          Nat.add_le_add_right (witness_success_card_le f) _
    _ = n * q * q := residual_count n q (one_le_of_three_le hn)

theorem optimal_failure_exact {n q : ℕ} (hn : 3 ≤ n) :
    Finset.card (successFinset n q (fullAccessWitness (pos_of_three_le hn))) + q * (n - 1) =
      n * q * q := by
  rw [optimal_success_card hn, residual_count n q (one_le_of_three_le hn)]

/-- Boolean answer, hidden-type independence on value collisions, and the exact witness residual. -/
theorem output_semantics_gap {n q : ℕ} (hn : 3 ≤ n) (f : (Fin n → Fin q) → Fin n) :
    (∀ μ : Fin n, ∀ bv sv : Fin q, hasEqualPair (relaxedString μ bv sv)) ∧
      (∀ μ μ' : Fin n, ∀ a : Fin q, relaxedString μ a a = relaxedString μ' a a) ∧
        Finset.card (successFinset n q f) + q * (n - 1) ≤ n * q * q ∧
          Finset.card (successFinset n q (fullAccessWitness (pos_of_three_le hn))) +
              q * (n - 1) = n * q * q := by
  refine ⟨?_, ?_, witness_failure_lowerBound hn f, optimal_failure_exact hn⟩
  · intro μ bv sv
    exact hasEqualPair_relaxed hn μ bv sv
  · intro μ μ' a
    exact relaxedString_const_indep μ μ' a

theorem elementDistinctness_n3_q2 (f : (Fin 3 → Fin 2) → Fin 3) :
    Finset.card (successFinset 3 2 f) ≤ 8 ∧
      Finset.card (successFinset 3 2 (fullAccessWitness (pos_of_three_le (by decide : 3 ≤ 3)))) =
        8 ∧
        (∀ μ : Fin 3, ∀ bv sv : Fin 2, hasEqualPair (relaxedString μ bv sv)) ∧
          Finset.card (Finset.univ : Finset (Outcome 3 2)) = 12 := by
  have hn : 3 ≤ 3 := by decide
  have h8 : 3 * 2 * (2 - 1) + 2 = 8 := by decide
  have h12 : 3 * 2 * 2 = 12 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h8 ▸ witness_success_card_le (n := 3) (q := 2) f
  · exact h8 ▸ optimal_success_card (n := 3) (q := 2) hn
  · intro μ bv sv
    exact hasEqualPair_relaxed hn μ bv sv
  · exact h12 ▸ card_outcome 3 2

end QuantumAlgorithmResearch.BooleanSemiringMatmul
