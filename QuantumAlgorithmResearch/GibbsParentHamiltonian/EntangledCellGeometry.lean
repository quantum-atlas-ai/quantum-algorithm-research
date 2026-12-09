module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic

@[expose] public section

/-! # Exact geometry used by the two-qubit positive Schur proof

The centralizer lemma includes nonzero nilpotent matrices. The three-cycle
obstruction is the final algebraic contradiction after the analytic spectral
reduction. These statements do not by themselves claim a physical gap theorem. -/

open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
namespace EntangledCellGeometry

/-- Every matrix commuting with a nonzero traceless two-by-two complex matrix
lies in its two-dimensional polynomial algebra. -/
theorem traceless_two_centralizer
    (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : Matrix.trace Y = 0) (hy : Y ≠ 0) (hc : X * Y = Y * X) :
    ∃ a c : ℂ, X = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c • Y := by
  have htrace : Y 0 0 + Y 1 1 = 0 := by simpa only [Matrix.trace_fin_two] using ht
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  by_cases hz01 : Y 0 1 = 0
  · by_cases hz10 : Y 1 0 = 0
    · have hdelta : Y 0 0 - Y 1 1 ≠ 0 := by
        intro hz
        have hy00 : Y 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * htrace + (1 / 2 : ℂ) * hz
        have hy11 : Y 1 1 = 0 := by linear_combination htrace - hy00
        apply hy
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hz01, hz10, hy00, hy11]
      have hx01 : X 0 1 = 0 := by
        have hp : X 0 1 * (Y 0 0 - Y 1 1) = 0 := by
          simp only [hz01, mul_zero, zero_mul, zero_add, add_zero] at h01
          linear_combination -h01
        exact (mul_eq_zero.mp hp).resolve_right hdelta
      have hx10 : X 1 0 = 0 := by
        have hp : X 1 0 * (Y 0 0 - Y 1 1) = 0 := by
          simp only [hz10, mul_zero, zero_mul, zero_add, add_zero] at h10
          linear_combination h10
        exact (mul_eq_zero.mp hp).resolve_right hdelta
      refine ⟨X 0 0 - (X 0 0 - X 1 1) / (Y 0 0 - Y 1 1) * Y 0 0,
        (X 0 0 - X 1 1) / (Y 0 0 - Y 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp [hz01, hx01]
      · simp [hz10, hx10]
      · simp
        field_simp
        ring
    · refine ⟨X 0 0 - X 1 0 / Y 1 0 * Y 0 0, X 1 0 / Y 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp
        field_simp
        linear_combination h00
      · simp [hz10]
      · simp
        field_simp
        linear_combination h10
  · refine ⟨X 0 0 - X 0 1 / Y 0 1 * Y 0 0, X 0 1 / Y 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp [hz01]
    · simp
      field_simp
      linear_combination -h00
    · simp
      field_simp
      linear_combination -h01

/-- Three strictly positive off-diagonal entries cannot all come from a
negative nonnegative-scaled real rank-one outer product. -/
theorem negative_rankOne_three_cycle {d x y z : ℝ} (hd : 0 ≤ d)
    (hxy : 0 < -d * x * y) (hyz : 0 < -d * y * z) (hzx : 0 < -d * z * x) :
    False := by
  have hp := mul_pos (mul_pos hxy hyz) hzx
  have he : (-d * x * y) * (-d * y * z) * (-d * z * x) =
      -(d ^ 3) * (x * y * z) ^ 2 := by ring
  rw [he] at hp
  have hn : -(d ^ 3) * (x * y * z) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hd 3)) (sq_nonneg _)
  exact (not_lt_of_ge hn) hp

/-- This is the spectral-shape contradiction in dimension three. -/
theorem positive_three_not_scalar_sub_rankOne
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hp : ∀ i j, 0 < M i j)
    (a d : ℝ) (hd : 0 ≤ d) (w : Fin 3 → ℝ) :
    ¬ (∀ i j, M i j = (if i = j then a else 0) - d * w i * w j) := by
  intro h
  have h01 := hp 0 1
  have h12 := hp 1 2
  have h20 := hp 2 0
  rw [h 0 1] at h01
  rw [h 1 2] at h12
  rw [h 2 0] at h20
  apply negative_rankOne_three_cycle hd (x := w 0) (y := w 1) (z := w 2)
  · simpa only [show (0 : Fin 3) ≠ 1 by decide, if_false, zero_sub, neg_mul] using h01
  · simpa only [show (1 : Fin 3) ≠ 2 by decide, if_false, zero_sub, neg_mul] using h12
  · simpa only [show (2 : Fin 3) ≠ 0 by decide, if_false, zero_sub, neg_mul] using h20

theorem positive_three_square (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hp : ∀ i j, 0 < M i j) : ∀ i j, 0 < (M * M) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ => mul_pos (hp i k) (hp k j)) Finset.univ_nonempty

/-- Apply the contradiction to M²: the Schur coefficient matrix need not
be positive semidefinite, only strictly positive entry by entry. -/
theorem positive_square_not_scalar_sub_rankOne
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hp : ∀ i j, 0 < M i j)
    (a d : ℝ) (hd : 0 ≤ d) (w : Fin 3 → ℝ) :
    ¬ (∀ i j, (M * M) i j = (if i = j then a else 0) - d * w i * w j) :=
  positive_three_not_scalar_sub_rankOne (M * M) (positive_three_square M hp) a d hd w


/-- The real diagonal coefficient matrix of the Schmidt anchor. -/
def schmidtDiag (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then if i = 0 then (s : ℂ) else (t : ℂ) else 0

def schmidtOff01 : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

def schmidtOff10 : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 1 ∧ j = 0 then 1 else 0

def schmidtComplement (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then if i = 0 then (t : ℂ) else -(s : ℂ) else 0

/-- On the orthogonal complement of a unit Schmidt anchor this is
P_perp(T M* T). It is antilinear in M. -/
noncomputable def schmidtProjectedAdjoint (s t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let T := schmidtDiag s t
  let N := T * M.conjTranspose * T
  N - Matrix.trace (T * N) • T

theorem schmidtProjectedAdjoint_off01 (s t : ℝ) :
    schmidtProjectedAdjoint s t schmidtOff01 = ((s * t : ℝ) : ℂ) • schmidtOff10 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schmidtProjectedAdjoint, schmidtDiag, schmidtOff01, schmidtOff10,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply]
  ring

theorem schmidtProjectedAdjoint_off10 (s t : ℝ) :
    schmidtProjectedAdjoint s t schmidtOff10 = ((s * t : ℝ) : ℂ) • schmidtOff01 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schmidtProjectedAdjoint, schmidtDiag, schmidtOff01, schmidtOff10,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply]

theorem schmidtProjectedAdjoint_complement (s t : ℝ) (hn : s ^ 2 + t ^ 2 = 1) :
    schmidtProjectedAdjoint s t (schmidtComplement s t) =
      ((2 * s ^ 2 * t ^ 2 : ℝ) : ℂ) • schmidtComplement s t := by
  have hc : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j
  · simp [schmidtProjectedAdjoint, schmidtDiag, schmidtComplement,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply]
    linear_combination -(s : ℂ) ^ 2 * (t : ℂ) * hc
  · simp [schmidtProjectedAdjoint, schmidtDiag, schmidtComplement,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply]
  · simp [schmidtProjectedAdjoint, schmidtDiag, schmidtComplement,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply]
  · simp [schmidtProjectedAdjoint, schmidtDiag, schmidtComplement,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply]
    linear_combination (s : ℂ) * (t : ℂ) ^ 2 * hc

/-- The coefficient matrix of the antilinear map in the three Schmidt
complement basis vectors. -/
def schmidtAntilinearCoefficients (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, s * t, 0; s * t, 0, 0; 0, 0, 2 * s ^ 2 * t ^ 2]

theorem schmidtAntilinear_gram (s t : ℝ) :
    (schmidtAntilinearCoefficients s t).transpose * schmidtAntilinearCoefficients s t =
      Matrix.diagonal ![(s * t) ^ 2, (s * t) ^ 2, (2 * s ^ 2 * t ^ 2) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [schmidtAntilinearCoefficients, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.diagonal_apply] <;> ring

theorem schmidt_singular_parameters {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hn : s ^ 2 + t ^ 2 = 1) :
    0 < 2 * s ^ 2 * t ^ 2 ∧ 2 * s ^ 2 * t ^ 2 ≤ s * t := by
  have hst := mul_pos hs ht
  have htwice : 2 * (s * t) ≤ 1 := by nlinarith [sq_nonneg (s - t)]
  have hm := mul_le_mul_of_nonneg_right htwice hst.le
  constructor
  · positivity
  · nlinarith

#print axioms schmidtProjectedAdjoint_complement
#print axioms schmidtAntilinear_gram


/-- Complex phases also disappear from the three-cycle obstruction. -/
theorem complex_negative_rankOne_three_cycle
    {d a b c : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z : ℂ)
    (hxy : (a : ℂ) = -(d : ℂ) * x * starRingEnd ℂ y)
    (hyz : (b : ℂ) = -(d : ℂ) * y * starRingEnd ℂ z)
    (hzx : (c : ℂ) = -(d : ℂ) * z * starRingEnd ℂ x) : False := by
  have he : ((a * b * c : ℝ) : ℂ) =
      ((-(d ^ 3) * Complex.normSq (x * y * z) : ℝ) : ℂ) := by
    push_cast
    rw [hxy, hyz, hzx, Complex.normSq_eq_conj_mul_self]
    simp only [map_mul]
    ring
  have hr : a * b * c = -(d ^ 3) * Complex.normSq (x * y * z) :=
    Complex.ofReal_injective he
  have hp := mul_pos (mul_pos ha hb) hc
  have hn : -(d ^ 3) * Complex.normSq (x * y * z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hd 3))
      (Complex.normSq_nonneg _)
  rw [hr] at hp
  exact (not_lt_of_ge hn) hp

/-- The real weighted Gram whose entries are strictly positive. -/
noncomputable def schurWeightedGram
    (q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ k, q i k * q j k * Complex.normSq (v k)

theorem schurWeightedGram_pos
    (q : Matrix (Fin 3) (Fin 3) ℝ) (hq : ∀ i j, 0 < q i j)
    (v : Fin 3 → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∀ i j, 0 < schurWeightedGram q v i j := by
  intro i j
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro k _
  exact mul_pos (mul_pos (hq i k) (hq j k)) (Complex.normSq_pos.mpr (hv k))

/-- A proposed filtered common-null vector forces a symmetric diagonal
scaling of the Schur coefficient matrix. This lemma isolates that algebra. -/
theorem symmetric_schur_scaling
    (q : Matrix (Fin 3) (Fin 3) ℂ) (hq : ∀ i j, q i j ≠ 0)
    (hqs : ∀ i j, q i j = q j i)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : ∀ i j, S i j = S j i)
    (v c : Fin 3 → ℂ) (hv : ∀ i, v i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hrow : ∀ i j, q i j * v j = c i * S i j) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ i j, S i j = v i * q i j * v j / C := by
  have hsne (i j : Fin 3) : S i j ≠ 0 := by
    intro hz
    have hh := hrow i j
    rw [hz, mul_zero] at hh
    exact mul_ne_zero (hq i j) (hv j) hh
  have hconst (i j : Fin 3) : c i * v i = c j * v j := by
    apply mul_right_cancel₀ (hsne i j)
    calc
      c i * v i * S i j = v i * (c i * S i j) := by ring
      _ = v i * (q i j * v j) := by rw [← hrow]
      _ = v j * (q j i * v i) := by rw [hqs]; ring
      _ = v j * (c j * S j i) := by rw [hrow]
      _ = c j * v j * S i j := by rw [← hS]; ring
  refine ⟨c 0 * v 0, mul_ne_zero (hc 0) (hv 0), ?_⟩
  intro i j
  apply (eq_div_iff (mul_ne_zero (hc 0) (hv 0))).2
  rw [← hconst i 0]
  calc
    S i j * (c i * v i) = v i * (c i * S i j) := by ring
    _ = v i * (q i j * v j) := by rw [← hrow]
    _ = v i * q i j * v j := by ring

/-- Exact Gram identity for the diagonally scaled positive Schur matrix.
No assumption of positive semidefiniteness of q occurs. -/
theorem scaledSchur_gram
    (q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ) (C : ℂ)
    (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ i j, S i j = v i * (q i j : ℂ) * v j / C) (i j : Fin 3) :
    (S * S.conjTranspose) i j =
      (v i * starRingEnd ℂ (v j) / (Complex.normSq C : ℂ)) *
        (schurWeightedGram q v i j : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hS,
    schurWeightedGram, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (v i * (q i k : ℂ) * v k / C) *
      starRingEnd ℂ (v j * (q j k : ℂ) * v k / C) =
    (v i * starRingEnd ℂ (v j) / (Complex.normSq C : ℂ)) *
      ((q i k * q j k * Complex.normSq (v k) : ℝ) : ℂ)
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self]
  ring


/-- The diagonally scaled strictly positive Schur matrix cannot have a Gram
equal to a scalar matrix minus a nonnegative complex rank-one term. -/
theorem scaledSchur_gram_not_rankOne
    (q : Matrix (Fin 3) (Fin 3) ℝ) (hq : ∀ i j, 0 < q i j)
    (v : Fin 3 → ℂ) (hv : ∀ i, v i ≠ 0) (C : ℂ) (hC : C ≠ 0)
    (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ i j, S i j = v i * (q i j : ℂ) * v j / C)
    (a d : ℝ) (hd : 0 ≤ d) (z : Fin 3 → ℂ)
    (hgram : ∀ i j, (S * S.conjTranspose) i j =
      (if i = j then (a : ℂ) else 0) - (d : ℂ) * z i * starRingEnd ℂ (z j)) :
    False := by
  have hcn : 0 < Complex.normSq C := Complex.normSq_pos.mpr hC
  let p : Fin 3 → Fin 3 → ℝ :=
    fun i j => schurWeightedGram q v i j / Complex.normSq C
  have hp (i j : Fin 3) : 0 < p i j :=
    div_pos (schurWeightedGram_pos q hq v hv i j) hcn
  have he (i j : Fin 3) (hij : i ≠ j) :
      (p i j : ℂ) =
        -(d : ℂ) * (z i / v i) * starRingEnd ℂ (z j / v j) := by
    have hg := hgram i j
    rw [scaledSchur_gram q v C S hS i j] at hg
    simp only [hij, if_false, zero_sub] at hg
    have hvj : starRingEnd ℂ (v j) ≠ 0 := by simpa using hv j
    apply mul_left_cancel₀ (mul_ne_zero (hv i) hvj)
    calc
      (v i * starRingEnd ℂ (v j)) * (p i j : ℂ) =
          (v i * starRingEnd ℂ (v j) / (Complex.normSq C : ℂ)) *
            (schurWeightedGram q v i j : ℂ) := by
        dsimp only [p]
        push_cast
        ring
      _ = -(d : ℂ) * z i * starRingEnd ℂ (z j) := by
        simpa only [neg_mul] using hg
      _ = (v i * starRingEnd ℂ (v j)) *
          (-(d : ℂ) * (z i / v i) * starRingEnd ℂ (z j / v j)) := by
        rw [map_div₀]
        field_simp [hv i, hvj]
  exact complex_negative_rankOne_three_cycle hd (hp 0 1) (hp 1 2) (hp 2 0)
    (z 0 / v 0) (z 1 / v 1) (z 2 / v 2)
    (he 0 1 (by decide)) (he 1 2 (by decide)) (he 2 0 (by decide))

/-- A direct consumer of the symmetry and three-cycle lemmas. The actual
Schmidt antilinear matrix has this scalar-minus-rank-one Gram shape after
unitary congruence; a proposed extra common null direction would supply
the impossible row equations. -/
theorem symmetric_schur_rows_impossible
    (q : Matrix (Fin 3) (Fin 3) ℝ) (hq : ∀ i j, 0 < q i j)
    (hqs : ∀ i j, q i j = q j i)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : ∀ i j, S i j = S j i)
    (v c : Fin 3 → ℂ) (hv : ∀ i, v i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hrow : ∀ i j, (q i j : ℂ) * v j = c i * S i j)
    (a d : ℝ) (hd : 0 ≤ d) (z : Fin 3 → ℂ)
    (hgram : ∀ i j, (S * S.conjTranspose) i j =
      (if i = j then (a : ℂ) else 0) - (d : ℂ) * z i * starRingEnd ℂ (z j)) :
    False := by
  obtain ⟨C, hC, hscale⟩ := symmetric_schur_scaling
    (fun i j => (q i j : ℂ)) (fun i j => by
      change (q i j : ℂ) ≠ 0
      exact_mod_cast (hq i j).ne')
    (fun i j => by
      change (q i j : ℂ) = (q j i : ℂ)
      rw [hqs]) S hS v c hv hc hrow
  exact scaledSchur_gram_not_rankOne q hq v hv C hC S hscale a d hd z hgram


theorem schur_row_factors_nonzero
    (q S : Matrix (Fin 3) (Fin 3) ℂ) (hq : ∀ i j, q i j ≠ 0)
    (v c : Fin 3 → ℂ) (hv : v ≠ 0)
    (hrow : ∀ i j, q i j * v j = c i * S i j) :
    ∀ i, c i ≠ 0 := by
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨j, hj⟩ := hex
  intro i hi
  have hh := hrow i j
  rw [hi, zero_mul] at hh
  exact mul_ne_zero (hq i j) hj hh

theorem schur_row_coordinates_nonzero
    (q S : Matrix (Fin 3) (Fin 3) ℂ)
    (hcolumns : ∀ j, ∃ i, S i j ≠ 0)
    (v c : Fin 3 → ℂ) (hc : ∀ i, c i ≠ 0)
    (hrow : ∀ i j, q i j * v j = c i * S i j) :
    ∀ j, v j ≠ 0 := by
  intro j hj
  obtain ⟨i, hi⟩ := hcolumns j
  have hh := hrow i j
  rw [hj, mul_zero] at hh
  exact mul_ne_zero (hc i) hi hh.symm

/-- A nonzero proposed common-null coordinate vector is impossible even
when some coordinates were initially allowed to vanish. Nonzero columns
of the Schmidt matrix force their nonvanishing from the row equations. -/
theorem schmidt_schur_commonNull_impossible
    (q : Matrix (Fin 3) (Fin 3) ℝ) (hq : ∀ i j, 0 < q i j)
    (hqs : ∀ i j, q i j = q j i)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : ∀ i j, S i j = S j i)
    (hcolumns : ∀ j, ∃ i, S i j ≠ 0)
    (v c : Fin 3 → ℂ) (hv : v ≠ 0)
    (hrow : ∀ i j, (q i j : ℂ) * v j = c i * S i j)
    (a d : ℝ) (hd : 0 ≤ d) (z : Fin 3 → ℂ)
    (hgram : ∀ i j, (S * S.conjTranspose) i j =
      (if i = j then (a : ℂ) else 0) - (d : ℂ) * z i * starRingEnd ℂ (z j)) :
    False := by
  have hqn : ∀ i j, (q i j : ℂ) ≠ 0 := by
    intro i j
    exact_mod_cast (hq i j).ne'
  have hcn := schur_row_factors_nonzero (fun i j => (q i j : ℂ)) S hqn v c hv hrow
  have hvn := schur_row_coordinates_nonzero (fun i j => (q i j : ℂ)) S hcolumns v c hcn hrow
  exact symmetric_schur_rows_impossible q hq hqs S hS v c hvn hcn hrow a d hd z hgram

#print axioms schmidt_schur_commonNull_impossible

#print axioms symmetric_schur_rows_impossible

#print axioms complex_negative_rankOne_three_cycle
#print axioms symmetric_schur_scaling
#print axioms scaledSchur_gram

#print axioms traceless_two_centralizer
#print axioms positive_square_not_scalar_sub_rankOne

end EntangledCellGeometry
end QuantumAlgorithmResearch.GibbsParentHamiltonian
