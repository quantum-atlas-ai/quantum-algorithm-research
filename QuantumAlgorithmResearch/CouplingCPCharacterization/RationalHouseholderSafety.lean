import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalTargets
set_option backward.isDefEq.respectTransparency false
/-! # The actual shared-basis Householder branches have safe denominators

The selected target precision gives a squared norm at least one half.
The exact rational dot chooses c+w or c-w, storing the branch and vectors
as data. The source consumer reads the computed target table, rather than
accepting a target or a safety certificate. No unit/orthogonality property
of the current column c is assumed. This is denominator safety, not a
claim that reflections map nonunit c exactly to w, nor rounded-update or
completion error. The later ideal comparison must preserve the actual
branch rather than assume its sign equals an ideal dot's sign.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators

theorem roundedEntry_abs_le_one {m : ℕ} (Q : Compression m) (p : ℚ) (h : ℕ)
    (i : Fin m) (j : Fin Q.indices.length) (hr : 0 ≤ normalizedRadicand Q p i j)
    (hr1 : normalizedRadicand Q p i j ≤ 1) : |(roundedEntry Q p h i j : ℝ)| ≤ 1 := by
  have hs (b : Bool) (v : ℕ) : |(Dyadic.signedCount b v : ℝ)| = (v : ℝ) := by
    cases b <;> simp [Dyadic.signedCount]
  have hb : (Dyadic.rootCount (2^h) (normalizedRadicand Q p i j) : ℝ) ≤ ((2^h : ℕ) : ℝ) := by
    exact_mod_cast Dyadic.rootCount_le_half (2^h) _ hr hr1
  have hpw : (0 : ℝ) < ((2^h : ℕ) : ℝ) := by positivity
  simp only [roundedEntry,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_div,hs,abs_of_pos hpw]
  exact (div_le_one hpw).mpr hb

theorem normalizedRow_abs_le_one {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (i : Fin m) (j : Fin Q.indices.length)
    (hr1 : normalizedRadicand Q p i j ≤ 1) : |normalizedRow Q p i j| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [sq_abs,normalizedRow_sq Q hd p hp]
  exact_mod_cast hr1

def roundedCoordinates {m : ℕ} (Q : Compression m) (p : ℚ) (h D : ℕ) (i : Fin m) : Fin D → ℚ :=
  fun j => (roundedVector Q p h D i).get ⟨j.val,by simp [roundedVector]⟩

theorem roundedCoordinates_bounds {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (h D : ℕ) (i : Fin m)
    (hr : ∀ j, 0 ≤ normalizedRadicand Q p i j ∧ normalizedRadicand Q p i j ≤ 1) (j : Fin D) :
    |(roundedCoordinates Q p h D i j : ℝ)| ≤ 1 ∧ |idealVector Q p D i j| ≤ 1 := by
  simp only [roundedCoordinates,roundedVector,List.get_ofFn,Fin.val_cast,idealVector]
  split_ifs with hj
  · exact ⟨roundedEntry_abs_le_one Q p h i ⟨j.val,hj⟩ (hr _).1 (hr _).2,
      normalizedRow_abs_le_one Q hd p hp i ⟨j.val,hj⟩ (hr _).2⟩
  · simp

theorem targetGuardBits_fourDimension (n r k : ℕ) (hn : 0 < n) :
    4*(2^r) ≤ 2^(targetGuardBits n r k) := by
  let D := 2^r
  have hp : 0 < D := by dsimp [D]; positivity
  have hf : 1 ≤ 4096*n^2*D := by
    have hh : 0 < 4096*n^2*D := by positivity
    omega
  have hb : D ≤ 4096*n^2*D^2 := by
    have hm := Nat.mul_le_mul_right D hf
    nlinarith
  have hs := Nat.size_le_size hb
  have he : Nat.size D + 2 ≤ targetGuardBits n r k := by unfold targetGuardBits; change _ ≤ _ + Nat.size (4096*n^2*D^2) + 8; omega
  have hpow : (2 : ℕ)^(Nat.size D+2) ≤ 2^(targetGuardBits n r k) :=
    Nat.pow_le_pow_right (by decide) he
  have hself := Nat.lt_size_self D
  simp only [Nat.pow_add,show (2 : ℕ)^2 = 4 from rfl] at hpow
  change 4*D ≤ _
  nlinarith

theorem sum_sq_rounding_lower {D scale : ℕ} (q w : Fin D → ℝ) (hscale : 4*D ≤ scale)
    (hs : 0 < scale) (hq : ∀ j, |q j| ≤ 1) (hw : ∀ j, |w j| ≤ 1)
    (he : ∀ j, |q j-w j| < 1/(scale : ℝ)) (hunit : (∑ j, w j ^ 2) = 1) :
    (1/2 : ℝ) ≤ ∑ j, q j ^ 2 := by
  have hδ : (0 : ℝ) ≤ 1/(scale : ℝ) := by positivity
  have hp (j : Fin D) : w j ^ 2 - q j ^ 2 ≤ 2/(scale : ℝ) := by
    calc
      _ = (w j-q j)*(w j+q j) := by ring
      _ ≤ |(w j-q j)*(w j+q j)| := le_abs_self _
      _ = |w j-q j| * |w j+q j| := abs_mul _ _
      _ ≤ (1/(scale : ℝ))*2 := mul_le_mul
        (le_of_lt (by simpa [abs_sub_comm] using he j))
        (by linarith [abs_add_le (w j) (q j),hw j,hq j]) (abs_nonneg _) hδ
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin D))) => hp j)
  simp only [Finset.sum_sub_distrib,hunit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hscaleR : (4 : ℝ)*D ≤ scale := by exact_mod_cast hscale
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  have hb : (D : ℝ)*(2/(scale : ℝ)) ≤ 1/2 := by
    rw [show (D : ℝ)*(2/(scale : ℝ)) = (2*(D : ℝ))/(scale : ℝ) by ring]
    apply (div_le_iff₀ hsR).mpr
    nlinarith

  linarith
theorem compileTargets_normSq {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) :
    (1/2 : ℚ) ≤ ∑ j, roundedCoordinates T.compression (P a x) T.classicalBits
      (2^T.registerBits) (finProdFinEquiv (a,x)) j ^ 2 := by
  obtain ⟨_,hQ,_,hh,_,_,_⟩ := compileTargets_endpoint n C P k T hT
  obtain ⟨_,hd,_⟩ := sourceCompression_sound n C T.compression hQ
  have hbounds := roundedCoordinates_bounds T.compression (fun j => le_of_lt (hd j)) (P a x) ha
    T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
    (sourceCompression_radicand S C P hC hP T.compression hQ a x ha)
  have hn : 0 < n := by have hlt := a.isLt; omega
  have hscale : 4*(2^T.registerBits) ≤ 2^T.classicalBits := by
    rw [hh]
    exact targetGuardBits_fourDimension n T.registerBits k hn
  have hunit : (∑ j, idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j ^ 2) = 1 := by
    simpa [pow_two] using compileTargets_ideal_orthonormal S C P hC hP k T hT a a x ha ha
  have h := sum_sq_rounding_lower
    (fun j => (roundedCoordinates T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)) j : ℝ))
    (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))) hscale
    (by positivity) (fun j => (hbounds j).1) (fun j => (hbounds j).2)
    (roundedVector_error T.compression (fun j => le_of_lt (hd j)) (P a x) ha
      T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))) hunit
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

structure DirectionStep (D : ℕ) where
  plus : Bool
  first : Vector ℚ D
  second : Option (Vector ℚ D)

def directionStep {D : ℕ} (c w : Fin D → ℚ) : DirectionStep D :=
  let plus := decide (0 ≤ ∑ j, c j * w j)
  let first := Vector.ofFn (fun j => if plus then c j + w j else c j - w j)
  ⟨plus,first,if plus then some (Vector.ofFn w) else none⟩

theorem directionStep_normSq {D : ℕ} (c w : Fin D → ℚ) :
    (∑ j, ((directionStep c w).first.get j) ^ 2) =
      (∑ j, c j ^ 2) + (∑ j, w j ^ 2) + 2*|∑ j, c j*w j| := by
  have hg (j : Fin D) : (directionStep c w).first.get j =
      if 0 ≤ ∑ j, c j*w j then c j+w j else c j-w j := by
    simp [directionStep,Vector.get]
  simp_rw [hg]
  by_cases hd : 0 ≤ ∑ j, c j*w j
  · simp only [if_pos hd,abs_of_nonneg hd]
    have he (j : Fin D) : (c j+w j)^2 = c j^2+w j^2+2*(c j*w j) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  · simp only [if_neg hd,abs_of_nonpos (le_of_not_ge hd)]
    have he (j : Fin D) : (c j-w j)^2 = c j^2+w j^2-2*(c j*w j) := by ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    ring

theorem directionStep_safety {D : ℕ} (c w : Fin D → ℚ) (hw : (1/2 : ℚ) ≤ ∑ j, w j ^ 2) :
    ((1/2 : ℚ) ≤ ∑ j, ((directionStep c w).first.get j)^2) ∧
    (∀ v, (directionStep c w).second = some v → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) := by
  constructor
  · rw [directionStep_normSq]
    have hc : 0 ≤ ∑ j, c j^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hd : 0 ≤ |∑ j, c j*w j| := abs_nonneg _
    linarith
  · intro v hv
    simp only [directionStep] at hv
    split_ifs at hv
    cases hv
    simpa [Vector.get] using hw

theorem compileTargets_direction_safety {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (c : Fin (2^T.registerBits) → ℚ) :
    let d := directionStep c (roundedCoordinates T.compression (P a x) T.classicalBits
      (2^T.registerBits) (finProdFinEquiv (a,x)))
    ((1/2 : ℚ) ≤ ∑ j, (d.first.get j)^2) ∧
    (∀ v, d.second = some v → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) :=
  directionStep_safety c _ (compileTargets_normSq S C P hC hP k T hT a x ha)
theorem vector_nonzero_of_sumSq {D : ℕ} (v : Vector ℚ D) (hv : 0 < ∑ j, (v.get j)^2) :
    ∃ z ∈ v.toList, z ≠ 0 := by
  by_contra hz
  have hzero (j : Fin D) : v.get j = 0 := by
    by_contra hne
    apply hz
    refine ⟨v.get j,?_,hne⟩
    apply Vector.mem_toList_iff.mpr
    convert Vector.getElem_mem (xs := v) j.isLt using 1
  simp [hzero] at hv

theorem directionStep_legal {D : ℕ} (c w : Fin D → ℚ) (hw : (1/2 : ℚ) ≤ ∑ j, w j^2) :
    (directionStep c w).first.toList.length = D ∧
    (∃ z ∈ (directionStep c w).first.toList, z ≠ 0) ∧
    (∀ v, (directionStep c w).second = some v → v.toList.length = D ∧ ∃ z ∈ v.toList, z ≠ 0) := by
  obtain ⟨hf,hs⟩ := directionStep_safety c w hw
  refine ⟨by simp,vector_nonzero_of_sumSq _ (by linarith),?_⟩
  intro v hv
  refine ⟨by simp,vector_nonzero_of_sumSq v ?_⟩
  have h := hs v hv
  linarith

def sourceDirection {n : ℕ} (T : RoundedTargets n) (a x : Fin n)
    (c : Fin (2^T.registerBits) → ℚ) : Option (DirectionStep (2^T.registerBits)) :=
  ((T.columns.get x).get a).map (fun v => directionStep c (fun j => v.getD j.val 0))

theorem sourceDirection_eq (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (c : Fin (2^T.registerBits) → ℚ) :
    sourceDirection T a x c = some (directionStep c (roundedCoordinates T.compression (P a x)
      T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)))) := by
  obtain ⟨_,_,_,_,_,_,hcol⟩ := compileTargets_endpoint n C P k T hT
  have he : (fun j : Fin (2^T.registerBits) =>
      (roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))).getD j.val 0) =
      roundedCoordinates T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)) := by
    funext j
    simp [roundedCoordinates,roundedVector,List.getD_eq_getElem?_getD]
  rw [sourceDirection,hcol,if_pos ha,Option.map_some,he]

theorem sourceDirection_endpoint {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (c : Fin (2^T.registerBits) → ℚ) :
    ∃ d, sourceDirection T a x c = some d ∧
      ((1/2 : ℚ) ≤ ∑ j, (d.first.get j)^2) ∧
      d.first.toList.length = 2^T.registerBits ∧ (∃ z ∈ d.first.toList, z ≠ 0) ∧
      (∀ v, d.second = some v → ((1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
        v.toList.length = 2^T.registerBits ∧ ∃ z ∈ v.toList, z ≠ 0) := by
  let w := roundedCoordinates T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
  have hw : (1/2 : ℚ) ≤ ∑ j, w j^2 := compileTargets_normSq S C P hC hP k T hT a x ha
  obtain ⟨hf,hs⟩ := directionStep_safety c w hw
  obtain ⟨hl,hn,hr⟩ := directionStep_legal c w hw
  refine ⟨directionStep c w,sourceDirection_eq n C P k T hT a x ha c,hf,hl,hn,?_⟩
  intro v hv
  exact ⟨hs v hv,(hr v hv).1,(hr v hv).2⟩
theorem directionStep_data {D : ℕ} (c w : Fin D → ℚ) :
    (directionStep c w).plus = decide (0 ≤ ∑ j, c j*w j) ∧
    (∀ j, (directionStep c w).first.get j =
      if (directionStep c w).plus then c j+w j else c j-w j) ∧
    (directionStep c w).second = if (directionStep c w).plus then some (Vector.ofFn w) else none := by
  refine ⟨rfl,?_,rfl⟩
  intro j
  simp [directionStep,Vector.get]

theorem sourceDirection_skipped (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : ¬0 < P a x) (c : Fin (2^T.registerBits) → ℚ) :
    sourceDirection T a x c = none := by
  obtain ⟨_,_,_,_,_,_,hcol⟩ := compileTargets_endpoint n C P k T hT
  rw [sourceDirection,hcol,if_neg ha,Option.map_none]
end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
