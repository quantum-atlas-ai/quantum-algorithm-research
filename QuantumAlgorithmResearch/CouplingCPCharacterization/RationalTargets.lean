import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalGram
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCountsRoot
import Mathlib.Data.Nat.Size
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdaptiveCP.BranchTrace
/-! # Actual signed dyadic targets of the dense shared-basis component

The computed rational data supply quotient/isqrt radicands and signs.
The returned structure stores actual padded positive-P columns and the
same r/h formula as the existing valid-input Python generator. This is
not its raw law validator or rounded Householder completion. Acceptance
checks C and positive precision, not P legality; source normalization
claims separately bind P to the original legal source. The empty Nat
extension is not identified with the Python program's rejected domain.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators

def roundedEntry {m : ℕ} (Q : Compression m) (p : ℚ) (h : ℕ)
    (i : Fin m) (j : Fin Q.indices.length) : ℚ :=
  (Dyadic.signedCount (decide (Q.lower i j < 0))
    (Dyadic.rootCount (2^h) (normalizedRadicand Q p i j)) : ℚ) / ((2^h : ℕ) : ℚ)

theorem roundedEntry_error {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (h : ℕ) (i : Fin m) (j : Fin Q.indices.length) :
    |(roundedEntry Q p h i j : ℝ) - normalizedRow Q p i j| < 1 / ((2^h : ℕ) : ℝ) := by
  have hr : 0 ≤ normalizedRadicand Q p i j :=
    div_nonneg (mul_nonneg (sq_nonneg _) (hd j)) (le_of_lt hp)
  have hs : Dyadic.signedRoot (decide (Q.lower i j < 0)) (normalizedRadicand Q p i j) =
      normalizedRow Q p i j := by
    rw [normalizedRow_signed_sqrt Q hd p hp]
    by_cases hl : 0 ≤ Q.lower i j
    · simp [Dyadic.signedRoot,not_lt.mpr hl,hl]
    · simp [Dyadic.signedRoot,lt_of_not_ge hl,hl]
  have he := Dyadic.signedCount_error (2^h) (normalizedRadicand Q p i j) hr (decide (Q.lower i j < 0))
  rw [hs] at he
  have hh : (0 : ℝ) < ((2^h : ℕ) : ℝ) := by positivity
  simp only [roundedEntry,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  calc
    _ = |(Dyadic.signedCount (decide (Q.lower i j < 0))
        (Dyadic.rootCount (2^h) (normalizedRadicand Q p i j)) : ℝ) -
        ((2^h : ℕ) : ℝ) * normalizedRow Q p i j| / ((2^h : ℕ) : ℝ) := by
      have hdiv (z w : ℝ) : |z / ((2^h : ℕ) : ℝ) - w| =
          |z - ((2^h : ℕ) : ℝ) * w| / ((2^h : ℕ) : ℝ) := by
        have hid : z / ((2^h : ℕ) : ℝ) - w =
            (z - ((2^h : ℕ) : ℝ) * w) / ((2^h : ℕ) : ℝ) := by field_simp
        rw [hid,abs_div,abs_of_pos hh]
      exact hdiv _ _
    _ < _ := div_lt_div_of_pos_right he hh
def roundedVector {m : ℕ} (Q : Compression m) (p : ℚ) (h D : ℕ) (i : Fin m) : List ℚ :=
  List.ofFn (fun j : Fin D => if hj : j.val < Q.indices.length then
    roundedEntry Q p h i ⟨j.val,hj⟩ else 0)

noncomputable def idealVector {m : ℕ} (Q : Compression m) (p : ℚ) (D : ℕ) (i : Fin m) : Fin D → ℝ :=
  fun j => if hj : j.val < Q.indices.length then normalizedRow Q p i ⟨j.val,hj⟩ else 0

theorem roundedVector_length {m : ℕ} (Q : Compression m) (p : ℚ) (h D : ℕ) (i : Fin m) :
    (roundedVector Q p h D i).length = D := by simp [roundedVector]

theorem roundedVector_error {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (h D : ℕ) (i : Fin m) (j : Fin D) :
    |((roundedVector Q p h D i).get ⟨j.val,by simp [roundedVector]⟩ : ℝ) -
      idealVector Q p D i j| < 1 / ((2^h : ℕ) : ℝ) := by
  simp only [roundedVector,List.get_ofFn,Fin.val_cast,idealVector]
  split_ifs with hj
  · exact roundedEntry_error Q hd p hp h i ⟨j.val,hj⟩
  · simp only [Rat.cast_zero,sub_self,abs_zero]
    positivity

def targetRegisterBits (n count : ℕ) : ℕ := Nat.size (max n count - 1)

def targetGuardBits (n r k : ℕ) : ℕ :=
  k + 2*n*Nat.size (20*2^r-1) + Nat.size (4096*n^2*(2^r)^2) + 8

structure RoundedTargets (n : ℕ) where
  compression : Compression (n*n)
  registerBits : ℕ
  classicalBits : ℕ
  columns : Vector (Vector (Option (List ℚ)) n) n

def makeTargets {n : ℕ} (Q : Compression (n*n)) (P : Fin n → Fin n → ℚ) (k : ℕ) : RoundedTargets n :=
  let r := targetRegisterBits n Q.indices.length
  let h := targetGuardBits n r k
  let columns := Vector.ofFn (fun x : Fin n => Vector.ofFn (fun a : Fin n =>
    if 0 < P a x then some (roundedVector Q (P a x) h (2^r) (finProdFinEquiv (a,x))) else none))
  ⟨Q,r,h,columns⟩

def compileTargets (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) : Option (RoundedTargets n) :=
  if k = 0 then none else (sourceCompression n C).map (fun Q => makeTargets Q P k)

theorem targetRegisterBits_dimension (n count : ℕ) :
    n ≤ 2^targetRegisterBits n count ∧ count ≤ 2^targetRegisterBits n count := by
  have h := Nat.lt_size_self (max n count - 1)
  unfold targetRegisterBits
  have hl := Nat.le_max_left n count
  have hr := Nat.le_max_right n count
  omega

theorem makeTargets_column {n : ℕ} (Q : Compression (n*n)) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (a x : Fin n) :
    (((makeTargets Q P k).columns).get x).get a = if 0 < P a x then
      some (roundedVector Q (P a x) (makeTargets Q P k).classicalBits
        (2^(makeTargets Q P k).registerBits) (finProdFinEquiv (a,x))) else none := by
  simp [makeTargets,Vector.get]

theorem compileTargets_data (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) :
    0 < k ∧ ∃ Q, sourceCompression n C = some Q ∧ T = makeTargets Q P k := by
  simp only [compileTargets] at hT
  split_ifs at hT with hk
  cases hQ : sourceCompression n C with
  | none => simp [hQ] at hT
  | some Q =>
    simp only [hQ,Option.map_some,Option.some.injEq] at hT
    exact ⟨Nat.pos_of_ne_zero hk,Q,rfl,hT.symm⟩
theorem idealVector_inner {m : ℕ} (Q : Compression m) (p q : ℚ) (D : ℕ)
    (hD : Q.indices.length ≤ D) (i l : Fin m) :
    ∑ j, idealVector Q p D i j * idealVector Q q D l j =
      ∑ j, normalizedRow Q p i j * normalizedRow Q q l j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hD
  rw [Fin.sum_univ_add]
  have hl (j : Fin Q.indices.length) :
      idealVector Q p (Q.indices.length+t) i (Fin.castAdd t j) *
      idealVector Q q (Q.indices.length+t) l (Fin.castAdd t j) =
        normalizedRow Q p i j * normalizedRow Q q l j := by simp [idealVector]
  have hr (j : Fin t) :
      idealVector Q p (Q.indices.length+t) i (Fin.natAdd Q.indices.length j) *
      idealVector Q q (Q.indices.length+t) l (Fin.natAdd Q.indices.length j) = 0 := by
    simp [idealVector]
  simp only [hl,hr,Finset.sum_const_zero,add_zero]

theorem roundedEntry_boundedEncoding {m : ℕ} (Q : Compression m) (p : ℚ) (h : ℕ)
    (i : Fin m) (j : Fin Q.indices.length) (hr : 0 ≤ normalizedRadicand Q p i j)
    (hr1 : normalizedRadicand Q p i j ≤ 1) :
    ∃ z : ℤ, z.natAbs ≤ 2^h ∧ roundedEntry Q p h i j = (z : ℚ) / ((2^h : ℕ) : ℚ) := by
  refine ⟨_,?_,rfl⟩
  rw [Dyadic.signedCount_natAbs]
  exact Dyadic.rootCount_le_half (2^h) _ hr hr1

theorem compileTargets_endpoint (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) :
    0 < k ∧ sourceCompression n C = some T.compression ∧
    T.registerBits = targetRegisterBits n T.compression.indices.length ∧
    T.classicalBits = targetGuardBits n T.registerBits k ∧
    n ≤ 2^T.registerBits ∧ T.compression.indices.length ≤ 2^T.registerBits ∧
    ∀ a x : Fin n, ((T.columns.get x).get a) = if 0 < P a x then
      some (roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)))
      else none := by
  obtain ⟨hk,Q,hQ,rfl⟩ := compileTargets_data n C P k T hT
  exact ⟨hk,hQ,rfl,rfl,(targetRegisterBits_dimension n Q.indices.length).1,
    (targetRegisterBits_dimension n Q.indices.length).2,makeTargets_column Q P k⟩

theorem compileTargets_error (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) :
    let v := roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
    (T.columns.get x).get a = some v ∧ v.length = 2^T.registerBits ∧
      ∀ j : Fin (2^T.registerBits), |(v.get ⟨j.val,by simp [v,roundedVector]⟩ : ℝ) -
        idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| <
          1 / ((2^T.classicalBits : ℕ) : ℝ) := by
  obtain ⟨_,hQ,_,_,_,_,hcol⟩ := compileTargets_endpoint n C P k T hT
  obtain ⟨_,hd,_⟩ := sourceCompression_sound n C T.compression hQ
  refine ⟨by rw [hcol,if_pos ha],roundedVector_length _ _ _ _ _,?_⟩
  exact roundedVector_error T.compression (fun j => le_of_lt (hd j)) (P a x) ha
    T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))

theorem compileTargets_cp_iff {n : ℕ} (S : General.CouplingSource (Fin n))
    (π : General.StationaryLaw S) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) (k : ℕ) :
    (∃ T, compileTargets n C P k = some T) ↔ 0 < k ∧ CompletelyPositive (General.weightedMap S π) := by
  rw [← sourceCompression_cp_iff S π C hC]
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨hk,Q,hQ,_⟩ := compileTargets_data n C P k T hT
    exact ⟨hk,Q,hQ⟩
  · rintro ⟨hk,Q,hQ⟩
    exact ⟨makeTargets Q P k,by simp [compileTargets,Nat.ne_of_gt hk,hQ]⟩

theorem compileTargets_ideal_orthonormal {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a b x : Fin n) (ha : 0 < P a x) (hb : 0 < P b x) :
    ∑ j, idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j *
      idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x)) j =
      if a = b then 1 else 0 := by
  obtain ⟨_,hQ,_,_,_,hD,_⟩ := compileTargets_endpoint n C P k T hT
  rw [idealVector_inner _ _ _ _ hD]
  exact sourceCompression_orthonormal S C P hC hP T.compression hQ a b x ha hb

theorem roundedVector_boundedEncoding {m : ℕ} (Q : Compression m) (p : ℚ) (h D : ℕ) (i : Fin m)
    (hr : ∀ j, 0 ≤ normalizedRadicand Q p i j ∧ normalizedRadicand Q p i j ≤ 1) (j : Fin D) :
    ∃ z : ℤ, z.natAbs ≤ 2^h ∧
      (roundedVector Q p h D i).get ⟨j.val,by simp [roundedVector]⟩ = (z : ℚ) / ((2^h : ℕ) : ℚ) := by
  simp only [roundedVector,List.get_ofFn,Fin.val_cast]
  split_ifs with hj
  · exact roundedEntry_boundedEncoding Q p h i ⟨j.val,hj⟩ (hr _).1 (hr _).2
  · exact ⟨0,by simp,by simp⟩

theorem compileTargets_encoding {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (j : Fin (2^T.registerBits)) :
    let v := roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ z : ℤ, z.natAbs ≤ 2^T.classicalBits ∧ v.get ⟨j.val,by simp [v,roundedVector]⟩ =
      (z : ℚ) / ((2^T.classicalBits : ℕ) : ℚ) := by
  obtain ⟨_,hQ,_,_,_,_,_⟩ := compileTargets_endpoint n C P k T hT
  exact roundedVector_boundedEncoding T.compression (P a x) T.classicalBits
    (2^T.registerBits) (finProdFinEquiv (a,x))
    (sourceCompression_radicand S C P hC hP T.compression hQ a x ha) j
theorem targetGuardBits_covers (n count k : ℕ) (hc : count ≤ n^2) :
    count ≤ 2^(targetGuardBits n (targetRegisterBits n count) k) := by
  let r := targetRegisterBits n count
  have hp : 1 ≤ (2^r : ℕ) := Nat.one_le_pow r 2 (by decide)
  have hf : 1 ≤ 4096*(2^r)^2 := by nlinarith
  have hb : count ≤ 4096*n^2*(2^r)^2 := by
    have hm := Nat.mul_le_mul_left (n^2) hf
    nlinarith
  have hs := Nat.size_le_size hb
  have he : Nat.size count ≤ targetGuardBits n r k := by unfold targetGuardBits; omega
  exact le_of_lt ((Nat.lt_size_self count).trans_le (Nat.pow_le_pow_right (by decide) he))

theorem roundedVector_nonzero {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (h D : ℕ) (i : Fin m) (hD : Q.indices.length ≤ D)
    (hc : 0 < Q.indices.length) (hh : Q.indices.length ≤ 2^h)
    (hunit : (∑ j, normalizedRow Q p i j ^ 2) = 1) :
    ∃ z ∈ roundedVector Q p h D i, z ≠ 0 := by
  by_contra hz
  have hq (j : Fin Q.indices.length) : roundedEntry Q p h i j = 0 := by
    by_contra hne
    apply hz
    refine ⟨roundedEntry Q p h i j,?_,hne⟩
    simp only [roundedVector,List.mem_ofFn]
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hD⟩,?_⟩
    simp [j.isLt]
  let δ : ℝ := 1 / ((2^h : ℕ) : ℝ)
  have hδ : δ ≤ 1 := by
    have ht : (1 : ℝ) ≤ ((2^h : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow h 2 (by decide)
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr ht
  have he (j : Fin Q.indices.length) : normalizedRow Q p i j ^ 2 < δ := by
    have ha := roundedEntry_error Q hd p hp h i j
    rw [hq j] at ha
    have hab : |normalizedRow Q p i j| < δ := by simpa [δ] using ha
    have hw : normalizedRow Q p i j ^ 2 ≤ |normalizedRow Q p i j| := by
      nlinarith [abs_nonneg (normalizedRow Q p i j),sq_abs (normalizedRow Q p i j)]
    exact hw.trans_lt hab
  have hsum := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin Q.indices.length))) =>
    le_of_lt (he j)) ⟨⟨0,hc⟩,Finset.mem_univ _,he _⟩
  have hhR : (Q.indices.length : ℝ) ≤ ((2^h : ℕ) : ℝ) := by exact_mod_cast hh
  have hfee : (Q.indices.length : ℝ)*δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr hhR
  simp only [hunit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  linarith

theorem compileTargets_nonzero {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) :
    ∃ z ∈ roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)), z ≠ 0 := by
  obtain ⟨_,hQ,hr,hh,_,hD,_⟩ := compileTargets_endpoint n C P k T hT
  obtain ⟨hcount,hd,_⟩ := sourceCompression_sound n C T.compression hQ
  have hscale : T.compression.indices.length ≤ 2^T.classicalBits := by
    rw [hh,hr]
    exact targetGuardBits_covers n T.compression.indices.length k (by simpa [pow_two] using hcount)
  apply roundedVector_nonzero T.compression (fun j => le_of_lt (hd j)) (P a x) ha
    T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)) hD
    (sourceCompression_nonempty S C hC T.compression hQ x) hscale
  simpa [pow_two] using sourceCompression_orthonormal S C P hC hP T.compression hQ a a x ha ha
end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
