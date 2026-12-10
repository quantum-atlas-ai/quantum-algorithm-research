module

public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.SolovayKitaevCount
import Mathlib.Data.List.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Exact bounded classical search for the acted-on rotation block -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation

open Matrix
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2

private abbrev Sqrt2Coeff := ℚ × ℚ
private abbrev ExactEntry := Sqrt2Coeff × Sqrt2Coeff
private abbrev ExactMatrix := Fin 2 → Fin 2 → ExactEntry

private noncomputable def realValue (z : Sqrt2Coeff) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 2

private def qadd (a b : Sqrt2Coeff) : Sqrt2Coeff := (a.1 + b.1, a.2 + b.2)
private def qneg (a : Sqrt2Coeff) : Sqrt2Coeff := (-a.1, -a.2)
private def qmul (a b : Sqrt2Coeff) : Sqrt2Coeff :=
  (a.1 * b.1 + 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private theorem qadd_value (a b : Sqrt2Coeff) :
    realValue (qadd a b) = realValue a + realValue b := by
  simp [realValue, qadd]; ring

private theorem qneg_value (a : Sqrt2Coeff) :
    realValue (qneg a) = -realValue a := by
  simp [realValue, qneg]; ring

private theorem qmul_value (a b : Sqrt2Coeff) :
    realValue (qmul a b) = realValue a * realValue b := by
  dsimp [realValue, qmul]
  push_cast
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -((a.2 : ℝ) * (b.2 : ℝ)) * h

private def qnonneg (z : Sqrt2Coeff) : Bool :=
  if 0 ≤ z.2 then decide (0 ≤ z.1 ∨ z.1 ^ 2 ≤ 2 * z.2 ^ 2)
  else decide (0 ≤ z.1 ∧ 2 * z.2 ^ 2 ≤ z.1 ^ 2)

private theorem qnonneg_correct (z : Sqrt2Coeff) :
    qnonneg z = true ↔ 0 ≤ realValue z := by
  rcases z with ⟨a, b⟩
  let y : ℝ := (b : ℝ) * Real.sqrt 2
  have hs : y ^ 2 = 2 * (b : ℝ) ^ 2 := by
    rw [show y = (b : ℝ) * Real.sqrt 2 from rfl, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  change (if 0 ≤ b then decide (0 ≤ a ∨ a ^ 2 ≤ 2 * b ^ 2)
      else decide (0 ≤ a ∧ 2 * b ^ 2 ≤ a ^ 2)) = true ↔ 0 ≤ (a : ℝ) + y
  by_cases hb : 0 ≤ b
  · have hbr : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hy : 0 ≤ y := mul_nonneg hbr (Real.sqrt_nonneg _)
    simp only [ite_eq_left hb, decide_eq_true_eq]
    by_cases ha : 0 ≤ a
    · have har : 0 ≤ (a : ℝ) := by exact_mod_cast ha
      simp [ha, add_nonneg har hy]
    · have har : 0 ≤ -(a : ℝ) := by exact_mod_cast (neg_nonneg.mpr (le_of_not_ge ha))
      have htest : (a ^ 2 ≤ 2 * b ^ 2) ↔ (- (a : ℝ)) ^ 2 ≤ y ^ 2 := by
        rw [hs, neg_sq]
        norm_cast
      simp only [ha, false_or, htest, sq_le_sq₀ har hy]
      constructor <;> intro h <;> linarith
  · have hbr : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
    have hy : 0 ≤ -y := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hbr (Real.sqrt_nonneg _))
    simp only [ite_eq_right hb, decide_eq_true_eq]
    constructor
    · rintro ⟨ha, h⟩
      have har : 0 ≤ (a : ℝ) := by exact_mod_cast ha
      have h' : (-y) ^ 2 ≤ (a : ℝ) ^ 2 := by
        rw [neg_sq, hs]
        exact_mod_cast h
      have := (sq_le_sq₀ hy har).mp h'
      linarith
    · intro h
      have har : 0 ≤ (a : ℝ) := by linarith
      have h' := (sq_le_sq₀ hy har).mpr (show -y ≤ (a : ℝ) by linarith)
      rw [neg_sq, hs] at h'
      exact ⟨by exact_mod_cast har, by exact_mod_cast h'⟩

private noncomputable def evalEntry (z : ExactEntry) : ℂ := ⟨realValue z.1, realValue z.2⟩
private def eadd (a b : ExactEntry) : ExactEntry := (qadd a.1 b.1, qadd a.2 b.2)
private def estar (z : ExactEntry) : ExactEntry := (z.1, qneg z.2)
private def emul (a b : ExactEntry) : ExactEntry :=
  (qadd (qmul a.1 b.1) (qneg (qmul a.2 b.2)), qadd (qmul a.1 b.2) (qmul a.2 b.1))

private theorem eval_eadd (a b : ExactEntry) :
    evalEntry (eadd a b) = evalEntry a + evalEntry b := by
  apply Complex.ext <;> simp [evalEntry, eadd, qadd_value]

private theorem eval_estar (a : ExactEntry) : evalEntry (estar a) = star (evalEntry a) := by
  apply Complex.ext <;> simp [evalEntry, estar, qneg_value]

private theorem eval_emul (a b : ExactEntry) :
    evalEntry (emul a b) = evalEntry a * evalEntry b := by
  apply Complex.ext <;> simp [evalEntry, emul, qadd_value, qmul_value, qneg_value,
    Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

private noncomputable def realiz (A : ExactMatrix) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => evalEntry (A i j)
private def mstar (A : ExactMatrix) : ExactMatrix := fun i j => estar (A j i)
private def mmul (A B : ExactMatrix) (i j : Fin 2) : ExactEntry :=
  eadd (emul (A i 0) (B 0 j)) (emul (A i 1) (B 1 j))

private theorem realiz_star (A : ExactMatrix) : realiz (mstar A) = (realiz A)ᴴ := by
  ext i j
  exact eval_estar _

private theorem realiz_mul (A B : ExactMatrix) : realiz (mmul A B) = realiz A * realiz B := by
  ext i j
  simp only [realiz,mmul,Matrix.mul_apply,Fin.sum_univ_two,eval_eadd,eval_emul]

private def e0 : ExactEntry := ((0, 0), (0, 0))
private def e1 : ExactEntry := ((1, 0), (0, 0))
private def ehalf : ExactEntry := ((0, 1 / 2), (0, 0))
private def ex : ExactMatrix := !![e0, e1; e1, e0]
private def eid : ExactMatrix := !![e1, e0; e0, e1]
private def eh : ExactMatrix := !![ehalf, ehalf; ehalf, ((0, -(1 / 2)), (0, 0))]
private def et : ExactMatrix := !![e1, e0; e0, ((0, 1 / 2), (0, 1 / 2))]

/-- Pauli X in the Public single-wire word basis. -/
@[expose] noncomputable def searchPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem realiz_x : realiz ex = searchPauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [realiz, ex, e0, e1, evalEntry, realValue, searchPauliX]

private theorem realiz_id : realiz eid = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [realiz, eid, e0, e1, evalEntry, realValue, Matrix.one_apply, Fin.ext_iff]

private theorem realiz_h : realiz eh = hGateM := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [realiz, eh, ehalf, evalEntry, realValue, hGateM, Matrix.smul_apply,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, ← sqrt_two_div_two] <;> ring

private theorem realiz_t : realiz et = tGateM := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [realiz, et, e0, e1, evalEntry, realValue, tGateM, tPhase_eq,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, ← sqrt_two_div_two] <;> ring

private def preciseLetter (g : Fin 3) : ExactMatrix := ![eh, et, mstar et] g

private theorem realiz_letter (g : Fin 3) : realiz (preciseLetter g) = ctGen g := by
  fin_cases g
  · exact realiz_h
  · exact realiz_t
  · change realiz (mstar et) = tGateM ^ 7
    rw [realiz_star, realiz_t, ← Matrix.star_eq_conjTranspose]
    simpa [ctEval_cons, ctInvWord_cons, ctInvWord, ctInvLetter, ctGen] using
      (star_ctEval [1])

private def preciseWord : List (Fin 3) → ExactMatrix
  | [] => eid
  | g :: rest => mmul (preciseLetter g) (preciseWord rest)

private theorem realiz_preciseWord (w : List (Fin 3)) : realiz (preciseWord w) = ctEval w := by
  induction w with
  | nil => exact realiz_id
  | cons g w ih => simp only [preciseWord, realiz_mul, realiz_letter, ih, ctEval_cons]

private def exactActive (w : List (Fin 3)) : ExactMatrix :=
  let V := preciseWord w
  mmul (mmul (mmul V ex) (mstar V)) ex

/-- The active block of the native paired rotation, in the single-wire basis
used by Public Clifford–T words. -/
@[expose] noncomputable def searchActiveBlock (w : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ctEval w * searchPauliX * (ctEval w)ᴴ * searchPauliX

private theorem realiz_active (w : List (Fin 3)) : realiz (exactActive w) = searchActiveBlock w := by
  simp only [exactActive, searchActiveBlock, realiz_mul, realiz_star, realiz_x, realiz_preciseWord]

/-- Use only rational arithmetic to compare the active block against the
legacy rotation. The sign of the sine is supplied explicitly. -/
def rotationCertificate (c s d ε : ℚ) (w : List (Fin 3)) : Bool :=
  let A := exactActive w
  let dot := qadd (qmul (c, 0) (A 0 0).1) (qmul (s, 0) (A 1 0).1)
  qnonneg (qadd (qmul (2, 0) dot) (d * (ε ^ 2 - 2), 0))

private structure Entries where
  a00 : ExactEntry
  a01 : ExactEntry
  a10 : ExactEntry
  a11 : ExactEntry

private def Entries.view (A : Entries) : ExactMatrix := !![A.a00,A.a01; A.a10,A.a11]

private def Entries.read (A : ExactMatrix) : Entries := ⟨A 0 0,A 0 1,A 1 0,A 1 1⟩

private def Entries.star (A : Entries) : Entries :=
  ⟨estar A.a00,estar A.a10,estar A.a01,estar A.a11⟩

private def Entries.mul (A B : Entries) : Entries :=
  ⟨eadd (emul A.a00 B.a00) (emul A.a01 B.a10),
    eadd (emul A.a00 B.a01) (emul A.a01 B.a11),
    eadd (emul A.a10 B.a00) (emul A.a11 B.a10),
    eadd (emul A.a10 B.a01) (emul A.a11 B.a11)⟩

private theorem Entries.view_read (A : ExactMatrix) : (Entries.read A).view = A := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem Entries.view_mul (A B : Entries) : (A.mul B).view = mmul A.view B.view := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem Entries.view_star (A : Entries) : A.star.view = mstar A.view := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private def wordEntries : List (Fin 3) → Entries
  | [] => Entries.read eid
  | g :: rest => (Entries.read (preciseLetter g)).mul (wordEntries rest)

private theorem wordEntries_view (w : List (Fin 3)) : (wordEntries w).view = preciseWord w := by
  induction w with
  | nil => exact Entries.view_read eid
  | cons g rest ih =>
    simp only [wordEntries,Entries.view_mul,Entries.view_read,ih,preciseWord]

private def activeEntries (w : List (Fin 3)) : Entries :=
  let V := wordEntries w
  let X := Entries.read ex
  ((V.mul X).mul V.star).mul X

private theorem activeEntries_view (w : List (Fin 3)) : (activeEntries w).view = exactActive w := by
  simp only [activeEntries,Entries.view_mul,Entries.view_star,Entries.view_read,wordEntries_view,exactActive]

/-- Evaluate each matrix product once on its four stored entries. -/
def rotationCertificateEntries (c s d ε : ℚ) (w : List (Fin 3)) : Bool :=
  let A := activeEntries w
  let dot := qadd (qmul (c, 0) A.a00.1) (qmul (s, 0) A.a10.1)
  qnonneg (qadd (qmul (2, 0) dot) (d * (ε ^ 2 - 2), 0))

@[csimp] theorem rotationCertificate_eq_entries : rotationCertificate = rotationCertificateEntries := by
  funext c s d ε w
  unfold rotationCertificate rotationCertificateEntries
  rw [← activeEntries_view w]
  rfl

/-- The Boolean computation represents the overlap comparison exactly,
including equality at the rational tolerance. -/
theorem rotationCertificate_iff_overlap (c s d ε : ℚ) (w : List (Fin 3)) :
    rotationCertificate c s d ε w = true ↔
      (d : ℝ) * (2 - (ε : ℝ) ^ 2) ≤
        2 * ((c : ℝ) * (searchActiveBlock w 0 0).re + (s : ℝ) * (searchActiveBlock w 1 0).re) := by
  unfold rotationCertificate
  rw [qnonneg_correct]
  simp only [qadd_value, qmul_value]
  have hentry (i j : Fin 2) : realValue ((exactActive w) i j).1 = (searchActiveBlock w i j).re := by
    rw [← realiz_active]
    rfl
  simp only [hentry]
  norm_num [realValue]; constructor <;> intro h <;> linarith

/-- A positive rescaling of the unreduced fields leaves the exact
acceptance test unchanged. Operand aliases can share the same template. -/
theorem rotationCertificate_scale (scale c s d ε : ℚ) (hscale : 0 < scale) (w : List (Fin 3)) :
    rotationCertificate (scale * c) (scale * s) (scale * d) ε w = rotationCertificate c s d ε w := by
  apply Bool.eq_iff_iff.mpr
  rw [rotationCertificate_iff_overlap, rotationCertificate_iff_overlap]
  push_cast
  let a := (searchActiveBlock w 0 0).re
  let b := (searchActiveBlock w 1 0).re
  let e := 2 - (ε : ℝ)^2
  have hl : ((scale : ℝ) * (d : ℝ)) * e = (scale : ℝ) * ((d : ℝ) * e) := by ring
  have hr : 2 * (((scale : ℝ) * (c : ℝ)) * a + ((scale : ℝ) * (s : ℝ)) * b) =
      (scale : ℝ) * (2 * ((c : ℝ) * a + (s : ℝ) * b)) := by ring
  change ((scale : ℝ) * (d : ℝ)) * e ≤
    2 * (((scale : ℝ) * (c : ℝ)) * a + ((scale : ℝ) * (s : ℝ)) * b) ↔
    (d : ℝ) * e ≤ 2 * ((c : ℝ) * a + (s : ℝ) * b)
  have hreal : (0 : ℝ) < scale := by exact_mod_cast hscale
  rw [hl, hr, mul_le_mul_iff_of_pos_left hreal]

private def wordsOfLength : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | k + 1 =>
    let suffixes := wordsOfLength k
    (List.finRange 3).flatMap fun g => suffixes.map (List.cons g)

private theorem mem_wordsOfLength (w : List (Fin 3)) (k : ℕ) :
    w ∈ wordsOfLength k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [wordsOfLength]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons a w => simp [wordsOfLength, List.mem_flatMap, List.mem_map, ih]

/-- Enumerate words up to the depth limit in increasing length and
lexicographic order and return the first whose exact test succeeds. -/
def findCertifiedRotation (c s d ε : ℚ) (bound : ℕ) : Option (List (Fin 3)) :=
  ((List.range (bound + 1)).flatMap wordsOfLength).find? (rotationCertificate c s d ε)

/-- Positively rescaled numerical fields yield the identical first
certified template at every bound, including failure at a shallow bound. -/
theorem findCertifiedRotation_scale (scale c s d ε : ℚ) (hscale : 0 < scale) (depth : ℕ) :
    findCertifiedRotation (scale * c) (scale * s) (scale * d) ε depth =
      findCertifiedRotation c s d ε depth := by
  unfold findCertifiedRotation
  exact List.find?_congr fun word _ => rotationCertificate_scale scale c s d ε hscale word

/-- Every returned word passes the exact test and fits the length limit. -/
theorem findCertifiedRotation_some (c s d ε : ℚ) (bound : ℕ) (w : List (Fin 3))
    (h : findCertifiedRotation c s d ε bound = some w) :
    rotationCertificate c s d ε w = true ∧ w.length ≤ bound := by
  have hm := List.mem_of_find?_eq_some h
  obtain ⟨k, hk, hw⟩ := List.mem_flatMap.mp hm
  have hlen := (mem_wordsOfLength w k).mp hw
  have hlt := List.mem_range.mp hk
  exact ⟨List.find?_some h, by omega⟩

/-- Failure establishes that every word in the depth limit fails the test. -/
theorem findCertifiedRotation_none_iff (c s d ε : ℚ) (bound : ℕ) :
    findCertifiedRotation c s d ε bound = none ↔
      ∀ w : List (Fin 3), w.length ≤ bound → rotationCertificate c s d ε w = false := by
  have hm (w : List (Fin 3)) :
      w ∈ (List.range (bound + 1)).flatMap wordsOfLength ↔ w.length ≤ bound := by
    constructor
    · intro h
      obtain ⟨k, hk, hw⟩ := List.mem_flatMap.mp h
      have hlen := (mem_wordsOfLength w k).mp hw
      have hlt := List.mem_range.mp hk
      omega
    · intro h
      exact List.mem_flatMap.mpr ⟨w.length, List.mem_range.mpr (by omega),
        (mem_wordsOfLength w w.length).mpr rfl⟩
  simp only [findCertifiedRotation, List.find?_eq_none, hm, Bool.not_eq_true]

private def certificateTests {α : Type*} (accepts : α → Bool) : List α → ℕ
  | [] => 0
  | a :: as => if accepts a then 1 else 1 + certificateTests accepts as

private theorem certificateTests_le_length {α : Type*} (accepts : α → Bool) (xs : List α) :
    certificateTests accepts xs ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : accepts a <;> simp [certificateTests, h]
    omega

private theorem certificateTests_of_none {α : Type*} (accepts : α → Bool) (xs : List α)
    (h : xs.find? accepts = none) :
    certificateTests accepts xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases ha : accepts a
    · have ht : as.find? accepts = none := by simpa [List.find?, ha] using h
      simp [certificateTests, ha, ih ht, Nat.add_comm]
    · simp [List.find?, ha] at h

private theorem wordList_length (k : ℕ) : (wordsOfLength k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfin : List.finRange 3 = [0, 1, 2] := by decide
    simp only [wordsOfLength, hfin, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, ih, pow_succ]
    omega

private theorem candidates_twice (depth : ℕ) :
    2 * ((List.range (depth + 1)).flatMap wordsOfLength).length + 1 = 3 ^ (depth + 1) := by
  induction depth with
  | zero => decide
  | succ depth ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, wordList_length, pow_succ]
    omega

/-- Count exact certificate tests in the existing first-hit order.
This measures predicate calls, leaving enumeration and bit arithmetic
costs to the implementation running the search. -/
def nativeRotationCertificateTests (c s d ε : ℚ) (depth : ℕ) : ℕ :=
  certificateTests (rotationCertificate c s d ε) ((List.range (depth + 1)).flatMap wordsOfLength)

private def countedCertificateFind {α : Type*} (accepts : α → Bool) :
    List α → Option α × ℕ
  | [] => (none, 0)
  | a :: as =>
    if accepts a then (some a, 1)
    else
      let found := countedCertificateFind accepts as
      (found.1, 1 + found.2)

private theorem countedCertificateFind_spec {α : Type*} (accepts : α → Bool) (xs : List α) :
    countedCertificateFind accepts xs = (xs.find? accepts, certificateTests accepts xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : accepts x <;> simp [countedCertificateFind, List.find?, certificateTests, h, ih]

/-- Run the exact first-hit search once, returning both its answer and its predicate-call count. -/
def certifiedRotationReceipt (c s d ε : ℚ) (depth : ℕ) : Option (List (Fin 3)) × ℕ :=
  countedCertificateFind (rotationCertificate c s d ε) ((List.range (depth + 1)).flatMap wordsOfLength)

/-- The counted run has the original first result and exactly the original number of tests. -/
theorem certifiedRotationReceipt_spec (c s d ε : ℚ) (depth : ℕ) :
    certifiedRotationReceipt c s d ε depth =
      (findCertifiedRotation c s d ε depth, nativeRotationCertificateTests c s d ε depth) :=
  countedCertificateFind_spec _ _

/-- Rescaling all three numerical fields by the same positive rational leaves both
the selected word and its exact predicate-call count unchanged. -/
theorem certifiedRotationReceipt_scale (scale c s d ε : ℚ) (hscale : 0 < scale) (depth : ℕ) :
    certifiedRotationReceipt (scale * c) (scale * s) (scale * d) ε depth =
      certifiedRotationReceipt c s d ε depth := by
  have h : rotationCertificate (scale * c) (scale * s) (scale * d) ε =
      rotationCertificate c s d ε :=
    funext (rotationCertificate_scale scale c s d ε hscale)
  simp only [certifiedRotationReceipt, h]

/-- The number of exact tests is bounded by the full finite search.
A failed search uses every candidate, making this bound exact on failure. -/
theorem nativeRotationCertificateTests_bound (c s d ε : ℚ) (depth : ℕ) :
    2 * nativeRotationCertificateTests c s d ε depth + 1 ≤ 3 ^ (depth + 1) ∧
      (findCertifiedRotation c s d ε depth = none →
        2 * nativeRotationCertificateTests c s d ε depth + 1 = 3 ^ (depth + 1)) := by
  have h := certificateTests_le_length (rotationCertificate c s d ε)
    ((List.range (depth + 1)).flatMap wordsOfLength)
  rw [← candidates_twice depth]
  refine ⟨by unfold nativeRotationCertificateTests; omega, ?_⟩
  intro hnone
  have hlen := certificateTests_of_none (rotationCertificate c s d ε)
    ((List.range (depth + 1)).flatMap wordsOfLength) hnone
  unfold nativeRotationCertificateTests
  rw [hlen]

/-- The candidate list of the bounded search: every word of length at most `depth`, by depth. -/
private def candidates (depth : ℕ) : List (List (Fin 3)) :=
  (List.range (depth + 1)).flatMap wordsOfLength

private theorem nativeRotationCertificateTests_eq (c s d ε : ℚ) (depth : ℕ) :
    nativeRotationCertificateTests c s d ε depth =
      certificateTests (rotationCertificate c s d ε) (candidates depth) := rfl

/-- The candidates grow by one depth at a time. -/
private theorem candidates_succ (depth : ℕ) :
    candidates (depth + 1) = candidates depth ++ wordsOfLength (depth + 1) := by
  unfold candidates
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The words of depth at most `depth` number `(3 ^ (depth + 1) - 1) / 2`. -/
private theorem candidates_twice_len (depth : ℕ) :
    2 * (candidates depth).length + 1 = 3 ^ (depth + 1) := candidates_twice depth

/-- The candidate list of a larger bound extends the one of a smaller depth. -/
private theorem candidates_append (depth bound : ℕ) (hdb : depth + 1 ≤ bound + 1) :
    candidates bound = candidates depth ++
      (List.range' (depth + 1) (bound + 1 - (depth + 1))).flatMap wordsOfLength := by
  have hr : List.range (bound + 1) =
      List.range' 0 (depth + 1) ++ List.range' (0 + (depth + 1)) (bound + 1 - (depth + 1)) := by
    rw [List.range_eq_range', List.range'_append_1]
    congr 1
    omega
  show (List.range (bound + 1)).flatMap wordsOfLength = _
  rw [hr, List.flatMap_append]
  simp only [List.range_eq_range', candidates, zero_add]

/-- No word of depth `depth` lies beyond that depth. -/
private theorem not_mem_candidates_tail (depth bound : ℕ) (w : List (Fin 3))
    (hw : w.length = depth) :
    w ∉ (List.range' (depth + 1) (bound + 1 - (depth + 1))).flatMap wordsOfLength := by
  intro hmem
  obtain ⟨k, hk, hwk⟩ := List.mem_flatMap.mp hmem
  obtain ⟨i, hi, hki⟩ := List.mem_range'.mp hk
  have hlen : w.length = k := (mem_wordsOfLength w k).mp hwk
  omega

/-- A hit in the second segment leaves the first segment without a hit. -/
private theorem find?_eq_none_of_append {α : Type*} (accepts : α → Bool) (a : α) (xs ys : List α)
    (h : (xs ++ ys).find? accepts = some a) (ha : ∀ x ∈ xs, x ≠ a) : xs.find? accepts = none := by
  cases hx : xs.find? accepts with
  | none => rfl
  | some b =>
      rw [List.find?_append, hx, Option.some_or] at h
      have hba : b = a := by simpa using h
      exact absurd hba (ha b (List.mem_of_find?_eq_some hx))

/-- A hit inside the first segment stops the count exactly as the segment alone does. -/
private theorem certificateTests_append_of_find? {α : Type*} (accepts : α → Bool) (a : α) :
    ∀ (xs ys : List α), xs.find? accepts = some a →
      certificateTests accepts (xs ++ ys) = certificateTests accepts xs := by
  intro xs
  induction xs with
  | nil => intro ys h; simp at h
  | cons b bs ih =>
      intro ys h
      cases hb : accepts b with
      | true =>
          rw [List.find?_cons, hb] at h
          have hba : b = a := by simpa using h
          subst hba
          rw [List.cons_append]
          simp [certificateTests, hb]
      | false =>
          rw [List.find?_cons, hb] at h
          have h' : bs.find? accepts = some a := by
            simpa using h
          simp only [List.cons_append, certificateTests, hb, Bool.false_eq_true, ite_false]
          rw [ih ys h']

/-- Without a hit in the first segment, every candidate of it costs one test. -/
private theorem certificateTests_append_of_none {α : Type*} (accepts : α → Bool) :
    ∀ (xs ys : List α), xs.find? accepts = none →
      certificateTests accepts (xs ++ ys) = xs.length + certificateTests accepts ys := by
  intro xs
  induction xs with
  | nil => intro ys _; simp
  | cons b bs ih =>
      intro ys h
      cases hb : accepts b with
      | true => rw [List.find?_cons, hb] at h; simp at h
      | false =>
          have h' : bs.find? accepts = none := by
            rw [List.find?_cons, hb] at h
            simpa using h
          simp only [List.cons_append, certificateTests, hb, Bool.false_eq_true, ite_false,
            List.length_cons, ih ys h']
          omega

/-- A list with a hit costs at least one test. -/
private theorem certificateTests_pos_of_find? {α : Type*} (accepts : α → Bool) (a : α) :
    ∀ xs : List α, xs.find? accepts = some a → 1 ≤ certificateTests accepts xs := by
  intro xs h
  cases xs with
  | nil => exact absurd h (by simp)
  | cons b bs =>
      simp only [certificateTests]
      split <;> omega

/-- A successful search tests every shorter word first.  If the first accepted word has length
`ℓ`, the search performs at least `(3 ^ ℓ - 1) / 2 + 1` exact certificate tests, whatever the
depth bound; doubled, this is `3 ^ ℓ + 1`.  Combined with `ctEval_certified_length_lower_bound`
this makes the exponential cost of the sprint compiler on the probability `1 / 3` a theorem
about the actual predicate-call count. -/
theorem nativeRotationCertificateTests_of_some (c s d ε : ℚ) (bound : ℕ) (w : List (Fin 3))
    (h : findCertifiedRotation c s d ε bound = some w) :
    3 ^ w.length + 1 ≤ 2 * nativeRotationCertificateTests c s d ε bound := by
  obtain ⟨hacc, hlen⟩ := findCertifiedRotation_some c s d ε bound w h
  -- the count at `bound` is the count at `w.length`, since no longer word is reached
  have hsplit : candidates bound = candidates w.length ++
      (List.range' (w.length + 1) (bound + 1 - (w.length + 1))).flatMap wordsOfLength :=
    candidates_append w.length bound (by omega)
  have htail : w ∉ (List.range' (w.length + 1) (bound + 1 - (w.length + 1))).flatMap
      wordsOfLength := not_mem_candidates_tail w.length bound w rfl
  have hfind : (candidates w.length).find? (rotationCertificate c s d ε) = some w := by
    have h0 : (candidates bound).find? (rotationCertificate c s d ε) = some w := h
    rw [hsplit, List.find?_append] at h0
    cases hx : (candidates w.length).find? (rotationCertificate c s d ε) with
    | none =>
        rw [hx, Option.none_or] at h0
        exact absurd (List.mem_of_find?_eq_some h0) htail
    | some b =>
        rw [hx, Option.some_or] at h0
        have hbw : b = w := by simpa using h0
        rw [hbw]
  have hcount : nativeRotationCertificateTests c s d ε bound =
      nativeRotationCertificateTests c s d ε w.length := by
    rw [nativeRotationCertificateTests_eq, nativeRotationCertificateTests_eq, hsplit,
      certificateTests_append_of_find? (rotationCertificate c s d ε) w _ _ hfind]
  rw [hcount]
  cases hw : w.length with
  | zero =>
      have hw0 : w = ([] : List (Fin 3)) := List.eq_nil_of_length_eq_zero hw
      have h0 : rotationCertificate c s d ε ([] : List (Fin 3)) = true := by
        rw [← hw0]; exact hacc
      have h1 : certificateTests (rotationCertificate c s d ε) (candidates 0) = 1 := by
        simp [candidates, wordsOfLength, certificateTests, h0]
      rw [nativeRotationCertificateTests_eq, h1]
      norm_num
  | succ k =>
      rw [hw] at hfind
      have hsucc : candidates (k + 1) = candidates k ++ wordsOfLength (k + 1) := candidates_succ k
      have hnone : (candidates k).find? (rotationCertificate c s d ε) = none := by
        refine find?_eq_none_of_append _ w _ (wordsOfLength (k + 1)) ?_ ?_
        · rw [← hsucc]; exact hfind
        · intro x hx
          obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx
          have hxlen : x.length = j := (mem_wordsOfLength x j).mp hxj
          have hjlt : j < k + 1 := List.mem_range.mp hj
          intro hxa
          rw [hxa] at hxlen
          rw [hw] at hxlen
          omega
      have hfindw : (wordsOfLength (k + 1)).find? (rotationCertificate c s d ε) = some w := by
        rw [hsucc, List.find?_append, hnone, Option.none_or] at hfind
        exact hfind
      rw [nativeRotationCertificateTests_eq, hsucc,
        certificateTests_append_of_none _ _ (wordsOfLength (k + 1)) hnone]
      have hpos := certificateTests_pos_of_find? (rotationCertificate c s d ε) w _ hfindw
      have hlen2 := candidates_twice_len k
      omega

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
private theorem threeFourFive_no_hit_at_four :
    (candidates 4).find? (rotationCertificate 3 4 5 (1 / 7)) = none := by
  have shorter :
      (candidates 3).find? (rotationCertificateEntries 3 4 5 (1 / 7)) = none := by
    decide +kernel
  have exactLength :
      (wordsOfLength 4).find? (rotationCertificateEntries 3 4 5 (1 / 7)) = none := by
    decide +kernel
  rw [rotationCertificate_eq_entries, show candidates 4 = _ from candidates_succ 3,
    List.find?_append, shorter, exactLength, Option.none_or]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
/-- Exact search outcomes at the two consecutive depths for the
three-four-five rotation with error tolerance one seventh. -/
theorem findCertifiedRotation_threeFourFive :
    findCertifiedRotation 3 4 5 (1 / 7) 4 = none ∧
      findCertifiedRotation 3 4 5 (1 / 7) 5 = some [0, 1, 1, 0, 2] := by
  change (candidates 4).find? _ = none ∧ (candidates 5).find? _ = _
  refine ⟨threeFourFive_no_hit_at_four, ?_⟩
  rw [show candidates 5 = _ from candidates_succ 4, List.find?_append,
    threeFourFive_no_hit_at_four, Option.none_or, rotationCertificate_eq_entries]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
/-- The three-four-five fixture uses 121 tests at depth four and exactly
160 when depth five allows the first accepted certificate. -/
theorem nativeRotationCertificateTests_threeFourFive :
    nativeRotationCertificateTests 3 4 5 (1 / 7) 4 = 121 ∧
      nativeRotationCertificateTests 3 4 5 (1 / 7) 5 = 160 := by
  have exactLength :
      certificateTests (rotationCertificateEntries 3 4 5 (1 / 7)) (wordsOfLength 5) = 39 := by
    decide +kernel
  rw [nativeRotationCertificateTests_eq, nativeRotationCertificateTests_eq,
    certificateTests_of_none _ _ threeFourFive_no_hit_at_four,
    show candidates 5 = candidates 4 ++ wordsOfLength 5 from candidates_succ 4,
    certificateTests_append_of_none _ _ _ threeFourFive_no_hit_at_four,
    rotationCertificate_eq_entries, exactLength]
  decide +kernel

end QuantumAlgorithmResearch.LCHSNormalizedPreparation
