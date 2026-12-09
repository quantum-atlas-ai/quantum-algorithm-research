module

public import Init

/-!

# Exit finding versus path output under matching-label access

Primary source: arXiv:2609.26712v1, Definitions 3.7 and 3.9 and the output side of
Theorem 4.3. A color word is a root-admissible nonbacktracking color string.
An exit output is one label. A path output is an ordered label list certified by
colored adjacency answers `(source, color, target)`, the matching-label form of
the welded-tree oracle answer.

This module proves three facts on that finite model:

* there are exactly `2^n` color words of each length `n`;
* for every `n ≥ 2`, those words share one entrance label and one exit label,
  but no label list is a recorded path for two different words;
* every recorded path of `k + 1` labels consumes at least `k` matching-label
  answers, while the empty transcript still accepts the shared exit label.

The count `2^n` is the paper's branching (two root colors, then two legal
extensions). It is not the query lower bound of Theorem 4.3. Ordinary tree edges
are charged here as adjacency answers; the paper's verifier checks those edges
without weld-database queries after labels are decoded. Clipping, the random
weld ensemble, and the exponent in (95)–(96) are not proved.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.WeldedTreePath

@[expose] public section

/-- The three edge colors of arXiv:2609.26712v1, Definition 3.7. -/
inductive Color
  | red
  | blue
  | green
  deriving DecidableEq, Repr

/-- Blue is excluded on the first step out of either root. -/
def Color.excluded : Color := Color.blue

/-- A colored adjacency answer, the matching-label oracle record. -/
structure Step where
  src : Nat
  color : Color
  dst : Nat
  deriving DecidableEq, Repr

/-- A finite transcript of matching-label answers. -/
abbrev Database := List Step

/-- Entrance label given to every algorithm in the witness family. -/
def entranceLabel : Nat := 0

/-- Exit label shared by every member of the witness family. -/
def exitLabel : Nat := 1

/-- The entrance and the exit are distinct labels. -/
theorem entrance_ne_exit : entranceLabel ≠ exitLabel := by
  decide

/-- Numeric code of a color, used only to inject color words into labels. -/
def colorCode : Color → Nat
  | .red => 0
  | .blue => 1
  | .green => 2

/-- Base-3 encoding of a color list, shifted so the empty list is the unique zero. -/
def encode : List Color → Nat
  | [] => 0
  | c :: cs => 1 + colorCode c + 3 * encode cs

/-- Distinct color lists receive distinct codes. -/
theorem encode_injective {a b : List Color} (h : encode a = encode b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ =>
      simp [encode] at h
      have : False := by omega
      exact this.elim
  | cons c cs ih =>
    cases b with
    | nil =>
      simp [encode] at h
    | cons d ds =>
      simp [encode] at h
      cases c <;> cases d <;> simp [colorCode] at h
      · exact congrArg (List.cons Color.red) (ih (by omega))
      · have : False := by omega
        exact this.elim
      · have : False := by omega
        exact this.elim
      · have : False := by omega
        exact this.elim
      · exact congrArg (List.cons Color.blue) (ih (by omega))
      · have : False := by omega
        exact this.elim
      · have : False := by omega
        exact this.elim
      · have : False := by omega
        exact this.elim
      · exact congrArg (List.cons Color.green) (ih (by omega))

/-- A continuation forbids an immediate repeat of `prev`. -/
def Continues (prev : Color) : List Color → Prop
  | [] => True
  | c :: cs => c ≠ prev ∧ Continues c cs

/-- A color word in the sense of Definition 3.7: empty, or a non-blue first color and no repeat. -/
def IsColorWord : List Color → Prop
  | [] => True
  | c :: cs => c ≠ Color.blue ∧ Continues c cs

/-- The two colors different from `prev`, in a fixed order. -/
def twoExt (prev : Color) : Color × Color :=
  match prev with
  | .red => (.blue, .green)
  | .blue => (.red, .green)
  | .green => (.red, .blue)

/-- The first extension differs from `prev`. -/
theorem twoExt_ne_left (prev : Color) : (twoExt prev).1 ≠ prev := by
  cases prev <;> decide

/-- The second extension differs from `prev`. -/
theorem twoExt_ne_right (prev : Color) : (twoExt prev).2 ≠ prev := by
  cases prev <;> decide

/-- The two extensions are distinct. -/
theorem twoExt_left_ne_right (prev : Color) : (twoExt prev).1 ≠ (twoExt prev).2 := by
  cases prev <;> decide

/-- Every color other than `prev` is one of the two extensions. -/
theorem eq_twoExt {prev c : Color} (h : c ≠ prev) :
    c = (twoExt prev).1 ∨ c = (twoExt prev).2 := by
  cases prev <;> cases c <;> simp_all [twoExt]

/-- Continuations of length `fuel` after a fixed previous color. -/
def tailsFrom : Nat → Color → List (List Color)
  | 0, _ => [[]]
  | fuel + 1, prev =>
    let e := twoExt prev
    (tailsFrom fuel e.1).map (fun t => e.1 :: t) ++
      (tailsFrom fuel e.2).map (fun t => e.2 :: t)

/-- Membership in `tailsFrom` is exactly length and the continuation predicate. -/
theorem mem_tailsFrom_iff (fuel : Nat) (prev : Color) (t : List Color) :
    t ∈ tailsFrom fuel prev ↔ t.length = fuel ∧ Continues prev t := by
  induction fuel generalizing prev t with
  | zero =>
    cases t with
    | nil => simp [tailsFrom, Continues]
    | cons _ _ => simp [tailsFrom, Continues, List.length_cons]
  | succ fuel ih =>
    cases t with
    | nil =>
      constructor
      · intro hmem
        simp [tailsFrom, List.mem_append, List.mem_map] at hmem
      · intro h
        simp [List.length_nil] at h
    | cons c cs =>
      constructor
      · intro hmem
        simp only [tailsFrom, List.mem_append, List.mem_map] at hmem
        rcases hmem with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
        · rcases (ih (twoExt prev).1 u).mp hu with ⟨hlen, hcont⟩
          injection heq with hc hcs
          subst hc
          subst hcs
          exact ⟨by simp [hlen], twoExt_ne_left prev, hcont⟩
        · rcases (ih (twoExt prev).2 u).mp hu with ⟨hlen, hcont⟩
          injection heq with hc hcs
          subst hc
          subst hcs
          exact ⟨by simp [hlen], twoExt_ne_right prev, hcont⟩
      · rintro ⟨hlen, hne, hcont⟩
        simp only [tailsFrom, List.mem_append, List.mem_map]
        cases eq_twoExt hne with
        | inl he =>
          refine Or.inl ⟨cs, (ih (twoExt prev).1 cs).mpr ⟨?_, ?_⟩, ?_⟩
          · simp at hlen
            omega
          · simpa [he] using hcont
          · simp [he]
        | inr he =>
          refine Or.inr ⟨cs, (ih (twoExt prev).2 cs).mpr ⟨?_, ?_⟩, ?_⟩
          · simp at hlen
            omega
          · simpa [he] using hcont
          · simp [he]

/-- All color words of length `n`, enumerated without duplicates. -/
def colorWords : Nat → List (List Color)
  | 0 => [[]]
  | n + 1 =>
    (tailsFrom n Color.red).map (fun t => Color.red :: t) ++
      (tailsFrom n Color.green).map (fun t => Color.green :: t)

/-- A list lies in `colorWords n` exactly when it is a color word of length `n`. -/
theorem mem_colorWords_iff (n : Nat) (w : List Color) :
    w ∈ colorWords n ↔ w.length = n ∧ IsColorWord w := by
  cases n with
  | zero =>
    cases w with
    | nil => simp [colorWords, IsColorWord]
    | cons _ _ => simp [colorWords, IsColorWord, List.length_cons]
  | succ n =>
    cases w with
    | nil =>
      constructor
      · intro hmem
        simp [colorWords, List.mem_append, List.mem_map] at hmem
      · intro h
        simp [List.length_nil] at h
    | cons c cs =>
      constructor
      · intro hmem
        simp only [colorWords, List.mem_append, List.mem_map] at hmem
        rcases hmem with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
        · rcases (mem_tailsFrom_iff n Color.red t).mp ht with ⟨hlen, hcont⟩
          injection heq with hc hcs
          subst hc
          subst hcs
          exact ⟨by simp [hlen], by decide, hcont⟩
        · rcases (mem_tailsFrom_iff n Color.green t).mp ht with ⟨hlen, hcont⟩
          injection heq with hc hcs
          subst hc
          subst hcs
          exact ⟨by simp [hlen], by decide, hcont⟩
      · rintro ⟨hlen, hblue, hcont⟩
        simp only [colorWords, List.mem_append, List.mem_map]
        cases c with
        | red =>
          refine Or.inl ⟨cs, (mem_tailsFrom_iff n Color.red cs).mpr ⟨?_, hcont⟩, rfl⟩
          simp at hlen
          omega
        | green =>
          refine Or.inr ⟨cs, (mem_tailsFrom_iff n Color.green cs).mpr ⟨?_, hcont⟩, rfl⟩
          simp at hlen
          omega
        | blue =>
          exact absurd rfl hblue

/-- `tailsFrom` has size `2^fuel`. -/
theorem tailsFrom_length (fuel : Nat) (prev : Color) :
    (tailsFrom fuel prev).length = 2 ^ fuel := by
  induction fuel generalizing prev with
  | zero => simp [tailsFrom]
  | succ fuel ih =>
    simp only [tailsFrom, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ, Nat.mul_two]

/-- Cons onto a fixed head preserves nodup lists. -/
theorem nodup_map_cons (c : Color) {l : List (List Color)} (hl : l.Nodup) :
    ((l.map fun t => c :: t)).Nodup := by
  exact List.Pairwise.map (fun t => c :: t)
    (fun a b (hne : a ≠ b) (heq : c :: a = c :: b) => hne (by injection heq)) hl

/-- The continuation lists are duplicate-free. -/
theorem tailsFrom_nodup (fuel : Nat) (prev : Color) : (tailsFrom fuel prev).Nodup := by
  induction fuel generalizing prev with
  | zero => simp [tailsFrom]
  | succ fuel ih =>
    simp only [tailsFrom]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_cons (twoExt prev).1 (ih (twoExt prev).1)
    · exact nodup_map_cons (twoExt prev).2 (ih (twoExt prev).2)
    · intro a ha b hb hab
      rcases List.mem_map.mp ha with ⟨u, -, hu⟩
      rcases List.mem_map.mp hb with ⟨v, -, hv⟩
      have hsame : (twoExt prev).1 :: u = (twoExt prev).2 :: v := by
        rw [hu, hab, ← hv]
      injection hsame with hhead
      exact twoExt_left_ne_right prev hhead

/-- There are exactly `2^n` enumerated color words of length `n`, with no duplicates. -/
theorem colorWords_card (n : Nat) :
    (colorWords n).length = 2 ^ n ∧ (colorWords n).Nodup := by
  cases n with
  | zero =>
    simp [colorWords]
  | succ n =>
    refine ⟨?_, ?_⟩
    · simp only [colorWords, List.length_append, List.length_map, tailsFrom_length]
      rw [Nat.pow_succ, Nat.mul_two]
    · simp only [colorWords]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact nodup_map_cons Color.red (tailsFrom_nodup n Color.red)
      · exact nodup_map_cons Color.green (tailsFrom_nodup n Color.green)
      · intro a ha b hb hab
        rcases List.mem_map.mp ha with ⟨u, -, hu⟩
        rcases List.mem_map.mp hb with ⟨v, -, hv⟩
        have hsame : Color.red :: u = Color.green :: v := by
          rw [hu, hab, ← hv]
        injection hsame with hhead
        exact Color.noConfusion hhead

/-- Label of vertex `i` on the path of `w`. Index 0 is the entrance and the last index is the exit. -/
def vertexLabel (w : List Color) (i : Nat) : Nat :=
  if i = 0 then entranceLabel
  else if i = w.length then exitLabel
  else if i = 1 then 4 + 2 * encode w
  else 2 * i + 1

/-- The entrance sits at index 0. -/
theorem vertexLabel_zero (w : List Color) : vertexLabel w 0 = entranceLabel := by
  simp [vertexLabel]

/-- The far endpoint of a nonempty word is the shared exit. -/
theorem vertexLabel_last (w : List Color) (hw : w ≠ []) : vertexLabel w w.length = exitLabel := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => simp [vertexLabel, List.length_cons]

/-- The first internal vertex carries the code of the whole color word. -/
theorem vertexLabel_one (w : List Color) (hn : 2 ≤ w.length) :
    vertexLabel w 1 = 4 + 2 * encode w := by
  have h0 : (1 : Nat) ≠ 0 := by decide
  have hL : (1 : Nat) ≠ w.length := by omega
  simp [vertexLabel, h0, hL]

/-- A positive index on a long enough word is not labelled by the entrance. -/
theorem vertexLabel_ne_zero {w : List Color} {i : Nat}
    (_hn : 2 ≤ w.length) (_hi : i ≤ w.length) (h0 : i ≠ 0) :
    vertexLabel w i ≠ entranceLabel := by
  rw [vertexLabel]
  rw [ite_eq_right h0]
  by_cases hL : i = w.length
  · rw [ite_eq_left hL, exitLabel, entranceLabel]
    decide
  · rw [ite_eq_right hL]
    by_cases h1 : i = 1
    · rw [ite_eq_left h1, entranceLabel]
      omega
    · rw [ite_eq_right h1, entranceLabel]
      omega

/-- An index other than the final one is not labelled by the exit. -/
theorem vertexLabel_ne_exit {w : List Color} {i : Nat}
    (_hn : 2 ≤ w.length) (_hi : i ≤ w.length) (hL : i ≠ w.length) :
    vertexLabel w i ≠ exitLabel := by
  rw [vertexLabel]
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, entranceLabel, exitLabel]
    decide
  · rw [ite_eq_right h0, ite_eq_right hL]
    by_cases h1 : i = 1
    · rw [ite_eq_left h1, exitLabel]
      omega
    · rw [ite_eq_right h1, exitLabel]
      have _ : 2 ≤ i := by omega
      omega

/-- Equal vertex labels on one word force equal indices. -/
theorem vertexLabel_inj {w : List Color} {i j : Nat}
    (hn : 2 ≤ w.length) (hi : i ≤ w.length) (hj : j ≤ w.length)
    (h : vertexLabel w i = vertexLabel w j) : i = j := by
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      rfl
    · rw [vertexLabel_zero] at h
      exact absurd h.symm (vertexLabel_ne_zero hn hj hj0)
  · by_cases hj0 : j = 0
    · subst hj0
      rw [vertexLabel_zero] at h
      exact absurd h (vertexLabel_ne_zero hn hi hi0)
    · by_cases hiL : i = w.length
      · have hw : w ≠ [] := by
          intro hempty
          simp [hempty] at hiL
          exact hi0 hiL
        subst hiL
        by_cases hjL : j = w.length
        · subst hjL
          rfl
        · rw [vertexLabel_last w hw] at h
          exact absurd h.symm (vertexLabel_ne_exit hn hj hjL)
      · by_cases hjL : j = w.length
        · have hw : w ≠ [] := by
            intro hempty
            simp [hempty] at hjL
            exact hj0 hjL
          subst hjL
          rw [vertexLabel_last w hw] at h
          exact absurd h (vertexLabel_ne_exit hn hi hiL)
        · rw [vertexLabel, vertexLabel, ite_eq_right hi0, ite_eq_right hj0, ite_eq_right hiL, ite_eq_right hjL] at h
          by_cases hi1 : i = 1
          · subst hi1
            by_cases hj1 : j = 1
            · subst hj1
              rfl
            · rw [ite_eq_left rfl, ite_eq_right hj1] at h
              omega
          · by_cases hj1 : j = 1
            · rw [ite_eq_right hi1, ite_eq_left hj1] at h
              omega
            · rw [ite_eq_right hi1, ite_eq_right hj1] at h
              omega

/-- The ordered vertex labels of the entrance-to-exit walk, including both ends. -/
def labelSeq (w : List Color) : List Nat :=
  (List.range (w.length + 1)).map (fun i => vertexLabel w i)

/-- `labelSeq` has one more entry than the color word. -/
theorem labelSeq_length (w : List Color) : (labelSeq w).length = w.length + 1 := by
  simp [labelSeq, List.length_map, List.length_range]

/-- Reading `labelSeq` returns `vertexLabel`. -/
theorem labelSeq_getElem (w : List Color) (i : Nat) (hi : i < (labelSeq w).length) :
    (labelSeq w)[i] = vertexLabel w i := by
  simp [labelSeq, List.getElem_map, List.getElem_range]

/-- Lists whose distinct indices hold distinct entries are duplicate-free. -/
theorem nodup_of_getElem_ne {α : Type} {l : List α}
    (h : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i] ≠ l[j]) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons]
    constructor
    · intro ha
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, he⟩
      have hne := h 0 (k + 1) (by simp) (by simp; omega) (by omega)
      simp [List.getElem_cons] at hne
      exact hne he.symm
    · apply ih
      intro i j hi hj hne heq
      have hlt1 : i + 1 < (a :: t).length := by
        simp
        omega
      have hlt2 : j + 1 < (a :: t).length := by
        simp
        omega
      have hleft : (a :: t)[i + 1]'hlt1 = t[i] := by
        rw [List.getElem_cons]
        simp
      have hright : (a :: t)[j + 1]'hlt2 = t[j] := by
        rw [List.getElem_cons]
        simp
      apply h (i + 1) (j + 1) hlt1 hlt2 (by omega)
      rw [hleft, hright, heq]

/-- On a word of length at least 2, the label list has no repeated vertex. -/
theorem labelSeq_nodup (w : List Color) (hn : 2 ≤ w.length) : (labelSeq w).Nodup := by
  have hlen := labelSeq_length w
  refine nodup_of_getElem_ne ?_
  intro i j hi hj hne
  rw [labelSeq_getElem, labelSeq_getElem]
  intro h
  exact hne (vertexLabel_inj hn (by omega) (by omega) h)

/-- The last label of a nonempty word is the shared exit. -/
theorem labelSeq_getLast (w : List Color) (hw : w ≠ []) :
    (labelSeq w).getLast? = some exitLabel := by
  simp only [labelSeq, List.getLast?_map]
  have hr : (List.range (w.length + 1)).getLast? = some w.length := by
    rw [List.range_succ]
    simp [List.getLast?_append, List.getLast?_singleton]
  rw [hr]
  simp [Option.map_some, vertexLabel_last w hw]

/-- Shifting a function along `List.range` peels the first summand. -/
theorem map_range_shift (f : Nat → Nat) (i k : Nat) :
    ((List.range (k + 1)).map fun j => f (i + j)) =
      f i :: ((List.range k).map fun j => f (i + 1 + j)) := by
  apply List.ext_getElem
  · simp [List.length_map, List.length_range, List.length_cons]
  · intro j hj1 hj2
    cases j with
    | zero =>
      simp [List.getElem_map, List.getElem_range, List.getElem_cons]
    | succ j =>
      simp [List.getElem_map, List.getElem_range]
      congr 1
      omega

/-- The matching-label database of one color word: one colored step per edge. -/
def dbOf (w : List Color) : Database :=
  List.ofFn fun i : Fin w.length =>
    ⟨vertexLabel w i.1, w.get i, vertexLabel w (i.1 + 1)⟩

/-- Each witness database stores exactly one record per edge of the color word. -/
theorem dbOf_length (w : List Color) : (dbOf w).length = w.length :=
  List.length_ofFn

/-- A walk certified by successive matching-label answers. -/
inductive RecordedWalk : Database → Nat → List Nat → Prop where
  | nil {db s} : RecordedWalk db s [s]
  | cons {db s c t rest} :
      (⟨s, c, t⟩ : Step) ∈ db →
      RecordedWalk db t rest →
      RecordedWalk db s (s :: rest)

/-- The first label of a recorded walk is its start vertex. -/
theorem recordedWalk_head {db : Database} {a : Nat} {labs : List Nat}
    (h : RecordedWalk db a labs) : labs.head? = some a := by
  cases h <;> simp

/-- A recorded walk is a nonempty label list. -/
theorem recordedWalk_ne_nil {db : Database} {a : Nat} {labs : List Nat}
    (h : RecordedWalk db a labs) : labs ≠ [] := by
  cases h <;> simp

/-- The canonical suffix of `labelSeq`, starting at index `i`, is recorded in `dbOf`. -/
theorem recorded_from_fuel (w : List Color) (k i : Nat) (hk : i + k = w.length) :
    RecordedWalk (dbOf w) (vertexLabel w i)
      ((List.range (k + 1)).map fun j => vertexLabel w (i + j)) := by
  induction k generalizing i with
  | zero =>
    have hi : i = w.length := by omega
    subst hi
    simp [List.range_succ]
    exact RecordedWalk.nil
  | succ k ih =>
    have hiLt : i < w.length := by omega
    have hmem :
        (⟨vertexLabel w i, w.get ⟨i, hiLt⟩, vertexLabel w (i + 1)⟩ : Step) ∈ dbOf w :=
      List.mem_ofFn.mpr ⟨⟨i, hiLt⟩, rfl⟩
    rw [map_range_shift (vertexLabel w) i (k + 1)]
    exact RecordedWalk.cons hmem (by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (i + 1) (by omega))

/-- Exit success ignores every matching-label record and only names the exit. -/
def acceptsExit (out : Nat) : Prop :=
  out = exitLabel

/-- Path success requires a simple recorded walk from the entrance to the exit. -/
def acceptsPath (db : Database) (labs : List Nat) : Prop :=
  RecordedWalk db entranceLabel labs ∧ labs.getLast? = some exitLabel ∧ labs.Nodup

/-- The label list of a word of length at least 2 is a recorded path in its database. -/
theorem labelSeq_acceptsPath (w : List Color) (hn : 2 ≤ w.length) :
    acceptsPath (dbOf w) (labelSeq w) := by
  refine ⟨?_, ?_, labelSeq_nodup w hn⟩
  · have h := recorded_from_fuel w w.length 0 (by omega)
    rw [vertexLabel_zero] at h
    simpa [labelSeq, Nat.zero_add] using h
  · exact labelSeq_getLast w (by
      intro hempty
      simp [hempty] at hn)

/-- The only edge out of the entrance in a long witness ends at the coded internal vertex. -/
theorem step_from_entrance {w : List Color} {c : Color} {dst : Nat}
    (hn : 2 ≤ w.length) (h : (⟨entranceLabel, c, dst⟩ : Step) ∈ dbOf w) :
    dst = 4 + 2 * encode w := by
  rcases List.mem_ofFn.mp h with ⟨i, hi⟩
  have hsrc : vertexLabel w i.1 = entranceLabel := congrArg Step.src hi
  have i0 : i.1 = 0 := by
    by_cases hzero : i.1 = 0
    · exact hzero
    · exact absurd hsrc (vertexLabel_ne_zero hn (Nat.le_of_lt i.isLt) hzero)
  have hdst : vertexLabel w (i.1 + 1) = dst := congrArg Step.dst hi
  simpa [i0, vertexLabel_one w hn] using hdst.symm

/-- A recorded step out of the entrance determines the second label. -/
theorem path_second_of_cons {w : List Color} {c : Color} {dst : Nat} {rest : List Nat}
    (hn : 2 ≤ w.length)
    (hmem : (⟨entranceLabel, c, dst⟩ : Step) ∈ dbOf w)
    (htail : RecordedWalk (dbOf w) dst rest) :
    ∃ tail, entranceLabel :: rest = entranceLabel :: (4 + 2 * encode w) :: tail := by
  have hcode := step_from_entrance hn hmem
  have hhead := recordedWalk_head htail
  cases rest with
  | nil => simp at hhead
  | cons y ys =>
    simp at hhead
    subst hhead
    subst hcode
    exact ⟨ys, rfl⟩

/-- Any accepting path on a long witness begins with the entrance and that word's code vertex. -/
theorem acceptsPath_second {w : List Color} {labs : List Nat}
    (hn : 2 ≤ w.length) (h : acceptsPath (dbOf w) labs) :
    ∃ rest, labs = entranceLabel :: (4 + 2 * encode w) :: rest := by
  rcases h with ⟨hw, hend, _⟩
  cases hw with
  | nil =>
    simp [List.getLast?_singleton] at hend
    exact False.elim (entrance_ne_exit hend)
  | cons hmem htail =>
    exact path_second_of_cons hn hmem htail

/-- No label list is a recorded path for two different long color words. -/
theorem no_shared_path {w₁ w₂ : List Color}
    (h₁ : 2 ≤ w₁.length) (h₂ : 2 ≤ w₂.length) (hne : w₁ ≠ w₂) (labs : List Nat) :
    ¬ (acceptsPath (dbOf w₁) labs ∧ acceptsPath (dbOf w₂) labs) := by
  intro ⟨p₁, p₂⟩
  obtain ⟨r₁, hr₁⟩ := acceptsPath_second h₁ p₁
  obtain ⟨r₂, hr₂⟩ := acceptsPath_second h₂ p₂
  have heq : entranceLabel :: (4 + 2 * encode w₁) :: r₁ =
      entranceLabel :: (4 + 2 * encode w₂) :: r₂ := hr₁.symm.trans hr₂
  injection heq with _ htail
  injection htail with hmid _
  have henc : encode w₁ = encode w₂ := by omega
  exact hne (encode_injective henc)

/-- Deleting one unused step preserves the tail of a recorded walk. -/
theorem recordedWalk_erase_cons {db : Database} {s : Nat} {c : Color} {t : Nat}
    {rest : List Nat} {banned : Step}
    (hmem : (⟨s, c, t⟩ : Step) ∈ db)
    (_htail : RecordedWalk db t rest)
    (ih : banned.src ∉ rest → RecordedWalk (db.erase banned) t rest)
    (hsrc : banned.src ∉ s :: rest) :
    RecordedWalk (db.erase banned) s (s :: rest) := by
  have hs : s ≠ banned.src := by
    intro heq
    exact hsrc (by simp [heq])
  have hstep : (⟨s, c, t⟩ : Step) ≠ banned := by
    intro heq
    exact hs (congrArg Step.src heq)
  have hmem' : (⟨s, c, t⟩ : Step) ∈ db.erase banned :=
    (List.mem_erase_of_ne hstep).2 hmem
  have hsrc' : banned.src ∉ rest := by
    intro hr
    exact hsrc (List.mem_cons_of_mem s hr)
  exact RecordedWalk.cons hmem' (ih hsrc')

/-- Deleting an unused step preserves a recorded walk. -/
theorem recordedWalk_erase {db : Database} {start : Nat} {labs : List Nat} {banned : Step}
    (h : RecordedWalk db start labs) (hsrc : banned.src ∉ labs) :
    RecordedWalk (db.erase banned) start labs := by
  induction h with
  | nil =>
    exact RecordedWalk.nil
  | cons hmem htail ih =>
    exact recordedWalk_erase_cons hmem htail ih hsrc

/-- A simple recorded path needs at least one matching-label answer per edge. -/
theorem recordedWalk_length_le {db : Database} {a : Nat} {labs : List Nat}
    (h : RecordedWalk db a labs) (hn : labs.Nodup) :
    labs.length - 1 ≤ db.length := by
  induction labs generalizing db a with
  | nil =>
    cases h
  | cons head tail ih =>
    cases h with
    | nil =>
      simp
    | cons hmem htail =>
      rename_i c t
      have hnd := List.nodup_cons.mp hn
      have htail' : RecordedWalk (db.erase ⟨head, c, t⟩) t tail :=
        recordedWalk_erase htail (by simpa using hnd.1)
      have ihv : tail.length - 1 ≤ (db.erase ⟨head, c, t⟩).length := ih htail' hnd.2
      have herase : (db.erase ⟨head, c, t⟩).length = db.length - 1 :=
        List.length_erase_of_mem hmem
      have hpos : 0 < tail.length := List.length_pos_iff.mpr (recordedWalk_ne_nil htail)
      have hdb : 0 < db.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
      have hsub : tail.length - 1 ≤ db.length - 1 := by simpa [herase] using ihv
      have hstep : tail.length ≤ db.length := by
        have hL : tail.length - 1 + 1 ≤ db.length - 1 + 1 := Nat.add_le_add_right hsub 1
        rw [Nat.sub_add_cancel (Nat.one_le_of_lt hpos),
            Nat.sub_add_cancel (Nat.one_le_of_lt hdb)] at hL
        exact hL
      have hlen : (head :: tail).length - 1 = tail.length := by simp [List.length_cons]
      rw [hlen]
      exact hstep

/-- Path acceptance forces the reconstruction stage to store at least `labs.length - 1` answers. -/
theorem reconstruction_lower_bound {db : Database} {labs : List Nat}
    (h : acceptsPath db labs) : labs.length - 1 ≤ db.length := by
  rcases h with ⟨hw, _, hnd⟩
  exact recordedWalk_length_le hw hnd

/-- The empty transcript accepts no entrance-to-exit path. -/
theorem empty_transcript_accepts_no_path (labs : List Nat) : ¬ acceptsPath [] labs := by
  intro h
  have hlen := reconstruction_lower_bound h
  rcases h with ⟨hw, hend, _⟩
  cases hw with
  | nil =>
    simp [entranceLabel, exitLabel, List.getLast?] at hend
  | cons hmem _ =>
    simp at hmem

/-- The shared exit is accepted with no matching-label transcript at all. -/
theorem exit_accepted_with_empty_transcript : acceptsExit exitLabel := rfl

/-- Witness family: `2^n` color words, one shared exit, incompatible recorded paths, and an `n`-record reconstruction. -/
theorem witness_family (n : Nat) (hn : 2 ≤ n) :
    (colorWords n).length = 2 ^ n ∧
    (colorWords n).Nodup ∧
    (∀ w ∈ colorWords n, acceptsExit exitLabel) ∧
    (∀ w ∈ colorWords n,
      (dbOf w).length = n ∧ acceptsPath (dbOf w) (labelSeq w)) ∧
    (∀ w₁ ∈ colorWords n, ∀ w₂ ∈ colorWords n, w₁ ≠ w₂ →
      ∀ labs, ¬ (acceptsPath (dbOf w₁) labs ∧ acceptsPath (dbOf w₂) labs)) ∧
    (∀ db labs, acceptsPath db labs → labs.length - 1 ≤ db.length) ∧
    (∀ labs, ¬ acceptsPath [] labs) := by
  refine ⟨(colorWords_card n).1, (colorWords_card n).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact exit_accepted_with_empty_transcript
  · intro w hw
    have hlen : w.length = n := ((mem_colorWords_iff n w).mp hw).1
    refine ⟨?_, ?_⟩
    · simpa [hlen] using dbOf_length w
    · exact labelSeq_acceptsPath w (by omega)
  · intro w₁ hw₁ w₂ hw₂ hne labs
    have h1 : 2 ≤ w₁.length := by
      have := ((mem_colorWords_iff n w₁).mp hw₁).1
      omega
    have h2 : 2 ≤ w₂.length := by
      have := ((mem_colorWords_iff n w₂).mp hw₂).1
      omega
    exact no_shared_path h1 h2 hne labs
  · intro db labs h
    exact reconstruction_lower_bound h
  · intro labs
    exact empty_transcript_accepts_no_path labs

/-- On each family member the canonical path meets the reconstruction bound with equality. -/
theorem witness_reconstruction_tight (n : Nat) (hn : 2 ≤ n) (w : List Color)
    (hw : w ∈ colorWords n) :
    (labelSeq w).length - 1 = n ∧ (dbOf w).length = n ∧
      acceptsPath (dbOf w) (labelSeq w) ∧ acceptsExit exitLabel := by
  have hlen : w.length = n := ((mem_colorWords_iff n w).mp hw).1
  refine ⟨?_, ?_, labelSeq_acceptsPath w (by omega), exit_accepted_with_empty_transcript⟩
  · simp [labelSeq_length, hlen]
  · simpa [hlen] using dbOf_length w

end

end QuantumAlgorithmResearch.WeldedTreePath
