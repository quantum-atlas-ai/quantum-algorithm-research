import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Triangle Gram Constraints, Schur–Weyl Identity, and Exact `K₃` Spectral Bound

This module formalizes the three-vertex unit-Bloch Gram constraints and the
exact three-qubit triangle (`K₃`) Hamiltonian operator algebra highlighted in
the research draft:

1. **Three-vertex unit-Bloch Gram determinant (`triangleGramDet`)**:
   - For any three unit Bloch vectors `u, v, w : Fin 3 → ℝ`, the `3 × 3` Gram
     determinant `1 + 2 t₀₁ t₁₂ t₀₂ - t₀₁² - t₁₂² - t₀₂²` equals `(det3 u v w)² ≥ 0`.
   - At the edge-array fixture `(-1, 1, 1)`, `triangleGramDet (-1) 1 1 = -4 < 0`,
     certifying that `(-1, 1, 1)` cannot arise from any three common unit vectors.
   - Furthermore, `-(3 / 2) ≤ t₀₁ + t₁₂ + t₀₂`, ruling out `(-1, -1, -1)`.
2. **General `n`-qubit two-qubit operator embedding and swap representation**:
   - `qmcEdgeTerm = (1 / 2) • (1 - twoQubitSwap)`.
   - For any `u ≠ v` in a finite vertex type `V`, `embedTwoQubit u v qmcEdgeTerm`
     equals `(1 / 2) • (1 - qubitPermMatrix (Equiv.swap u v))`, is Hermitian, and
     is an idempotent projector on `(V → Fin 2)`.
3. **Three-qubit Schur–Weyl antisymmetrizer and exact `K₃` spectral bound**:
   - Because `Fin 2` has cardinality `2 < 3`, for every `x : Fin 3 → Fin 2` at
     least two coordinates coincide, so on `Fin 3 → Fin 2` the three-qubit
     antisymmetrizer vanishes:
     `1 + P_{(012)} + P_{(021)} = P_{(01)} + P_{(12)} + P_{(02)}`.
   - Consequently, `triangleHamiltonian` satisfies the exact operator identity
     `triangleHamiltonian * triangleHamiltonian = (3 / 2 : ℂ) • triangleHamiltonian`
     and `Matrix.trace triangleHamiltonian = 6`.
   - For every normalized three-qubit state `ψ : QState (Fin 3 → Fin 2)`,
     `0 ≤ (Matrix.trace (triangleHamiltonian * outerProduct ψ)).re ≤ 3 / 2 < 48 / 25`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound

open scoped BigOperators
open scoped ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy

noncomputable section

/-! ## Three-vertex unit-Bloch Gram determinant and inner-product bounds -/

/-- Determinant of three vectors in `ℝ³`. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Determinant of the `3 × 3` unit-diagonal Gram matrix with off-diagonal
inner products `t01, t12, t02`. -/
def triangleGramDet (t01 t12 t02 : ℝ) : ℝ :=
  1 + 2 * t01 * t12 * t02 - t01 ^ 2 - t12 ^ 2 - t02 ^ 2

/-- The edge-array fixture `(-1, 1, 1)` has Gram determinant `-4`. -/
theorem triangleGramDet_fixture_neg_four :
    triangleGramDet (-1) 1 1 = -4 := by
  norm_num [triangleGramDet]

/-- For any three unit Bloch vectors `u, v, w ∈ S²`, their Gram determinant
equals the squared `3 × 3` determinant `(det3 u v w)²`. -/
theorem triangleGramDet_eq_det3_sq (u v w : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1) (hw : ∑ k, (w k) ^ 2 = 1) :
    triangleGramDet (blochInner u v) (blochInner v w) (blochInner u w) =
      (det3 u v w) ^ 2 := by
  have hpoly :
      (∑ k : Fin 3, (u k) ^ 2) * (∑ k : Fin 3, (v k) ^ 2) * (∑ k : Fin 3, (w k) ^ 2) +
        2 * blochInner u v * blochInner v w * blochInner u w -
        (∑ k : Fin 3, (u k) ^ 2) * (blochInner v w) ^ 2 -
        (∑ k : Fin 3, (v k) ^ 2) * (blochInner u w) ^ 2 -
        (∑ k : Fin 3, (w k) ^ 2) * (blochInner u v) ^ 2 =
      (det3 u v w) ^ 2 := by
    simp only [blochInner, det3, Fin.sum_univ_three]
    ring
  rw [hu, hv, hw] at hpoly
  unfold triangleGramDet
  linarith [hpoly]

/-- Every triple of unit Bloch vectors in `ℝ³` has nonnegative Gram determinant. -/
theorem triangleGramDet_nonneg (u v w : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1) (hw : ∑ k, (w k) ^ 2 = 1) :
    0 ≤ triangleGramDet (blochInner u v) (blochInner v w) (blochInner u w) := by
  rw [triangleGramDet_eq_det3_sq u v w hu hv hw]
  exact sq_nonneg (det3 u v w)

/-- No three common unit Bloch vectors can realize edge inner products `(-1, 1, 1)`. -/
theorem triangle_no_common_unit_vectors_neg_one_one_one (u v w : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1) (hw : ∑ k, (w k) ^ 2 = 1) :
    ¬ (blochInner u v = -1 ∧ blochInner v w = 1 ∧ blochInner u w = 1) := by
  rintro ⟨h01, h12, h02⟩
  have h := triangleGramDet_nonneg u v w hu hv hw
  rw [h01, h12, h02, triangleGramDet_fixture_neg_four] at h
  norm_num at h

/-- For any three unit Bloch vectors `u, v, w ∈ S²`, the sum of their three
pairwise inner products is at least `-3 / 2`. -/
theorem triangle_blochInner_sum_ge_neg_three_halves (u v w : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1) (hw : ∑ k, (w k) ^ 2 = 1) :
    -(3 / 2 : ℝ) ≤ blochInner u v + blochInner v w + blochInner u w := by
  have hsq : 0 ≤ ∑ k : Fin 3, (u k + v k + w k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hid : (∑ k : Fin 3, (u k + v k + w k) ^ 2) =
      (∑ k : Fin 3, (u k) ^ 2) + (∑ k : Fin 3, (v k) ^ 2) + (∑ k : Fin 3, (w k) ^ 2) +
        2 * (blochInner u v + blochInner v w + blochInner u w) := by
    simp only [blochInner, Fin.sum_univ_three]
    ring
  rw [hu, hv, hw] at hid
  linarith

/-- No three common unit Bloch vectors can be mutually antiparallel `(-1, -1, -1)`. -/
theorem triangle_no_all_antiparallel_unit_vectors (u v w : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1) (hw : ∑ k, (w k) ^ 2 = 1) :
    ¬ (blochInner u v = -1 ∧ blochInner v w = -1 ∧ blochInner u w = -1) := by
  rintro ⟨h01, h12, h02⟩
  have h := triangle_blochInner_sum_ge_neg_three_halves u v w hu hv hw
  linarith

/-! ## Two-qubit swap representation and `n`-qubit operator embedding -/

/-- Two-qubit SWAP matrix on `Fin 2 × Fin 2`. -/
def twoQubitSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The statement-normalized Quantum Max-Cut edge term `qmcEdgeTerm` equals `(I - SWAP) / 2`. -/
theorem qmcEdgeTerm_eq_half_one_sub_swap :
    qmcEdgeTerm = (1 / 2 : ℂ) • (1 - twoQubitSwap) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [qmcEdgeTerm, twoQubitSwap, TensorGate, Matrix.kronecker_apply,
      pauliX, pauliY, pauliZ, Matrix.one_apply, Complex.ext_iff]

/-- Embedding a two-qubit operator `A` onto vertices `(u, v)` of an `n`-qubit
system `V → Fin 2`, acting as the identity on all other vertices `w ∉ {u, v}`. -/
def embedTwoQubit {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y =>
    if ∀ w : V, w ≠ u → w ≠ v → x w = y w then
      A (x u, x v) (y u, y v)
    else 0

/-- Permutation matrix on the `n`-qubit basis `V → Fin 2` induced by a vertex
permutation `π : Equiv.Perm V`. -/
def qubitPermMatrix {V : Type*} [DecidableEq V] [Fintype V]
    (π : Equiv.Perm V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => if x ∘ π = y then 1 else 0

theorem qubitPermMatrix_one {V : Type*} [DecidableEq V] [Fintype V] :
    qubitPermMatrix (1 : Equiv.Perm V) = 1 := by
  ext x y
  change (if x = y then (1 : ℂ) else 0) = (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) x y
  rw [Matrix.one_apply]

theorem qubitPermMatrix_mul {V : Type*} [DecidableEq V] [Fintype V]
    (π σ : Equiv.Perm V) :
    qubitPermMatrix π * qubitPermMatrix σ = qubitPermMatrix (π * σ) := by
  ext x z
  simp only [qubitPermMatrix, Matrix.mul_apply, boole_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

theorem qubitPermMatrix_swap_sq {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) :
    qubitPermMatrix (Equiv.swap u v) * qubitPermMatrix (Equiv.swap u v) = 1 := by
  rw [qubitPermMatrix_mul, Equiv.swap_mul_self, qubitPermMatrix_one]

theorem qubitPermMatrix_swap_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) :
    (qubitPermMatrix (Equiv.swap u v)).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, qubitPermMatrix]
  have hiff : (y ∘ Equiv.swap u v = x) ↔ (x ∘ Equiv.swap u v = y) := by
    constructor <;> intro h <;> funext w
    · have hw := congrFun h (Equiv.swap u v w)
      simpa [Function.comp_apply] using hw.symm
    · have hw := congrFun h (Equiv.swap u v w)
      simpa [Function.comp_apply] using hw.symm
  by_cases h : x ∘ Equiv.swap u v = y
  · rw [if_pos h, if_pos (hiff.mpr h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mp h), star_zero]

theorem embedTwoQubit_sub {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v (A - B) = embedTwoQubit u v A - embedTwoQubit u v B := by
  ext x y
  simp only [embedTwoQubit, Matrix.sub_apply]
  split_ifs <;> simp

theorem embedTwoQubit_smul {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v (c • A) = c • embedTwoQubit u v A := by
  ext x y
  simp only [embedTwoQubit, Matrix.smul_apply]
  split_ifs <;> simp

theorem embedTwoQubit_one {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) :
    embedTwoQubit u v 1 = 1 := by
  ext x y
  simp only [embedTwoQubit, Matrix.one_apply, Prod.mk.injEq]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    split_ifs with hrest hpair
    · exfalso
      apply hxy
      funext w
      by_cases hwu : w = u
      · subst hwu; exact hpair.1
      · by_cases hwv : w = v
        · subst hwv; exact hpair.2
        · exact hrest w hwu hwv
    · rfl
    · rfl

theorem embedTwoQubit_twoQubitSwap {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) :
    embedTwoQubit u v twoQubitSwap = qubitPermMatrix (Equiv.swap u v) := by
  ext x y
  unfold embedTwoQubit twoQubitSwap qubitPermMatrix
  have hiff : (x ∘ Equiv.swap u v = y) ↔
      (∀ w : V, w ≠ u → w ≠ v → x w = y w) ∧ (x u = y v ∧ x v = y u) := by
    constructor
    · intro h
      refine ⟨fun w hwu hwv => ?_, ?_, ?_⟩
      · have hw := congrFun h w
        simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv] using hw
      · have hv := congrFun h v
        simpa [Function.comp_apply, Equiv.swap_apply_right] using hv
      · have hu := congrFun h u
        simpa [Function.comp_apply, Equiv.swap_apply_left] using hu
    · rintro ⟨hrest, huv1, huv2⟩
      funext w
      by_cases hwu : w = u
      · subst hwu
        simpa [Function.comp_apply, Equiv.swap_apply_left] using huv2
      · by_cases hwv : w = v
        · subst hwv
          simpa [Function.comp_apply, Equiv.swap_apply_right] using huv1
        · simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv] using
            hrest w hwu hwv
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · rw [if_pos hrest]
    by_cases hpair : x u = y v ∧ x v = y u
    · rw [if_pos hpair, if_pos (hiff.mpr ⟨hrest, hpair⟩)]
    · rw [if_neg hpair, if_neg ( fun h => hpair (hiff.mp h).2 )]
  · rw [if_neg hrest, if_neg ( fun h => hrest (hiff.mp h).1 )]

/-- For any distinct vertices `u ≠ v`, the embedded Quantum Max-Cut edge term
equals `(1 - P_{swap u v}) / 2`. -/
theorem embedTwoQubit_qmcEdgeTerm {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) :
    embedTwoQubit u v qmcEdgeTerm =
      (1 / 2 : ℂ) • (1 - qubitPermMatrix (Equiv.swap u v)) := by
  rw [qmcEdgeTerm_eq_half_one_sub_swap, embedTwoQubit_smul, embedTwoQubit_sub,
    embedTwoQubit_one, embedTwoQubit_twoQubitSwap u v huv]

theorem embedTwoQubit_qmcEdgeTerm_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) :
    (embedTwoQubit u v qmcEdgeTerm).IsHermitian := by
  rw [embedTwoQubit_qmcEdgeTerm u v huv]
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, star_mul', star_sub, Matrix.one_apply]
  have hS := congrFun (congrFun (qubitPermMatrix_swap_isHermitian u v) x) y
  simp only [Matrix.conjTranspose_apply] at hS
  rw [hS]
  by_cases hxy : x = y
  · subst hxy; norm_num
  · rw [if_neg (Ne.symm hxy), if_neg hxy]; norm_num

theorem embedTwoQubit_qmcEdgeTerm_idem {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) :
    embedTwoQubit u v qmcEdgeTerm * embedTwoQubit u v qmcEdgeTerm =
      embedTwoQubit u v qmcEdgeTerm := by
  rw [embedTwoQubit_qmcEdgeTerm u v huv]
  set S := qubitPermMatrix (Equiv.swap u v)
  have hS2 : S * S = 1 := qubitPermMatrix_swap_sq u v
  ext x y
  have hmul : ((1 - S) * (1 - S)) x y = ((2 : ℂ) • (1 - S)) x y := by
    have h1 : (1 - S) * (1 - S) = 1 - S - S + S * S := by
      ext a b
      simp only [sub_mul, mul_sub, mul_one, one_mul, Matrix.sub_apply, Matrix.add_apply]
      ring
    rw [h1, hS2]
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hmul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Three-qubit Schur–Weyl antisymmetrizer and exact `K₃` operator algebra -/

abbrev swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
abbrev swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
abbrev cycle012 : Equiv.Perm (Fin 3) := swap01 * swap12
abbrev cycle021 : Equiv.Perm (Fin 3) := swap12 * swap01

/-- Sum of the three transposition permutation matrices on `Fin 3 → Fin 2`. -/
def triangleTranspositionSum : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  qubitPermMatrix swap01 + qubitPermMatrix swap12 + qubitPermMatrix swap02

/-- Full three-qubit triangle (`K₃`) Quantum Max-Cut Hamiltonian in the statement normalization (`/4`)
singlet-projector normalization. -/
def triangleHamiltonian : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  embedTwoQubit (0 : Fin 3) 1 qmcEdgeTerm +
    embedTwoQubit (1 : Fin 3) 2 qmcEdgeTerm +
    embedTwoQubit (0 : Fin 3) 2 qmcEdgeTerm

theorem triangleHamiltonian_eq_three_sub_transpositionSum :
    triangleHamiltonian =
      (1 / 2 : ℂ) • ((3 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) -
        triangleTranspositionSum) := by
  unfold triangleHamiltonian triangleTranspositionSum
  rw [embedTwoQubit_qmcEdgeTerm 0 1 (by decide),
    embedTwoQubit_qmcEdgeTerm 1 2 (by decide),
    embedTwoQubit_qmcEdgeTerm 0 2 (by decide)]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Three-qubit Schur–Weyl / Pigeonhole identity: because `Fin 2` has only two
values, every `x : Fin 3 → Fin 2` has at least two equal coordinates, so the
even permutation sum equals the odd transposition sum on `Fin 3 → Fin 2`. -/
theorem threeQubit_even_perm_sum_eq_odd_perm_sum :
    (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) +
      qubitPermMatrix cycle012 + qubitPermMatrix cycle021 =
      triangleTranspositionSum := by
  ext x y
  unfold triangleTranspositionSum
  rw [ ← qubitPermMatrix_one ]
  simp only [Matrix.add_apply, qubitPermMatrix]
  have hpigeon : x 0 = x 1 ∨ x 1 = x 2 ∨ x 0 = x 2 := by
    generalize x 0 = a, x 1 = b, x 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  rcases hpigeon with h01 | h12 | h02
  · have hs : x ∘ swap01 = x := by
      funext i
      fin_cases i <;> first | exact h01.symm | exact h01 | rfl
    have hc1 : x ∘ cycle012 = x ∘ swap12 := by
      change (x ∘ swap01) ∘ swap12 = x ∘ swap12
      rw [hs]
    have hc2 : x ∘ cycle021 = x ∘ swap02 := by
      have hmul : cycle021 = swap01 * swap02 := by decide
      rw [hmul]
      change (x ∘ swap01) ∘ swap02 = x ∘ swap02
      rw [hs]
    have h1 : x ∘ (1 : Equiv.Perm (Fin 3)) = x := rfl
    rw [h1, hs, hc1, hc2]
  · have hs : x ∘ swap12 = x := by
      funext i
      fin_cases i <;> first | exact h12.symm | exact h12 | rfl
    have hc1 : x ∘ cycle012 = x ∘ swap02 := by
      have hmul : cycle012 = swap12 * swap02 := by decide
      rw [hmul]
      change (x ∘ swap12) ∘ swap02 = x ∘ swap02
      rw [hs]
    have hc2 : x ∘ cycle021 = x ∘ swap01 := by
      change (x ∘ swap12) ∘ swap01 = x ∘ swap01
      rw [hs]
    have h1 : x ∘ (1 : Equiv.Perm (Fin 3)) = x := rfl
    rw [h1, hs, hc1, hc2]
    ring
  · have hs : x ∘ swap02 = x := by
      funext i
      fin_cases i <;> first | exact h02.symm | exact h02 | rfl
    have hc1 : x ∘ cycle012 = x ∘ swap01 := by
      have hmul : cycle012 = swap02 * swap01 := by decide
      rw [hmul]
      change (x ∘ swap02) ∘ swap01 = x ∘ swap01
      rw [hs]
    have hc2 : x ∘ cycle021 = x ∘ swap12 := by
      have hmul : cycle021 = swap02 * swap12 := by decide
      rw [hmul]
      change (x ∘ swap02) ∘ swap12 = x ∘ swap12
      rw [hs]
    have h1 : x ∘ (1 : Equiv.Perm (Fin 3)) = x := rfl
    rw [h1, hs, hc1, hc2]
    ring

/-- The sum of the three transpositions on `Fin 3 → Fin 2` satisfies `T² = 3 T`. -/
theorem triangleTranspositionSum_sq :
    triangleTranspositionSum * triangleTranspositionSum =
      (3 : ℂ) • triangleTranspositionSum := by
  have h01_01 : swap01 * swap01 = 1 := by decide
  have h12_12 : swap12 * swap12 = 1 := by decide
  have h02_02 : swap02 * swap02 = 1 := by decide
  have h01_12 : swap01 * swap12 = cycle012 := rfl
  have h12_02 : swap12 * swap02 = cycle012 := by decide
  have h02_01 : swap02 * swap01 = cycle012 := by decide
  have h12_01 : swap12 * swap01 = cycle021 := rfl
  have h02_12 : swap02 * swap12 = cycle021 := by decide
  have h01_02 : swap01 * swap02 = cycle021 := by decide
  have hexpand : triangleTranspositionSum * triangleTranspositionSum =
      (3 : ℂ) • ((1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) +
        qubitPermMatrix cycle012 + qubitPermMatrix cycle021) := by
    unfold triangleTranspositionSum
    simp only [add_mul, mul_add, qubitPermMatrix_mul,
      h01_01, h12_12, h02_02, h01_12, h12_02, h02_01, h12_01, h02_12, h01_02,
      qubitPermMatrix_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexpand, threeQubit_even_perm_sum_eq_odd_perm_sum]

/-- Exact operator polynomial identity for the three-qubit triangle Hamiltonian:
`triangleHamiltonian * triangleHamiltonian = (3 / 2 : ℂ) • triangleHamiltonian`. -/
theorem triangleHamiltonian_sq :
    triangleHamiltonian * triangleHamiltonian =
      (3 / 2 : ℂ) • triangleHamiltonian := by
  rw [triangleHamiltonian_eq_three_sub_transpositionSum]
  set T := triangleTranspositionSum
  have hT2 : T * T = (3 : ℂ) • T := triangleTranspositionSum_sq
  have hsub : ((3 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) - T) *
      ((3 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) - T) =
      (9 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) -
        (6 : ℂ) • T + T * T := by
    ext x y
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
       smul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  ext x y
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [hsub, hT2]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem triangleHamiltonian_isHermitian :
    triangleHamiltonian.IsHermitian := by
  unfold triangleHamiltonian
  exact ((embedTwoQubit_qmcEdgeTerm_isHermitian 0 1 (by decide)).add
    (embedTwoQubit_qmcEdgeTerm_isHermitian 1 2 (by decide))).add
    (embedTwoQubit_qmcEdgeTerm_isHermitian 0 2 (by decide))

/-- Equivalence between `Fin 3 → Fin 2` and `(Fin 2 × Fin 2) × Fin 2` for explicit
trace evaluation on 3 qubits. -/
def threeQubitEquiv : (Fin 3 → Fin 2) ≃ (Fin 2 × Fin 2) × Fin 2 where
  toFun x := ((x 0, x 1), x 2)
  invFun p i := if i = 0 then p.1.1 else if i = 1 then p.1.2 else p.2
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, c⟩
    rfl

@[simp]
theorem embedTwoQubit_diag {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x : V → Fin 2) :
    embedTwoQubit u v A x x = A (x u, x v) (x u, x v) := by
  simp [embedTwoQubit]

@[simp]
theorem qmcEdgeTerm_diag (a b : Fin 2) :
    qmcEdgeTerm (a, b) (a, b) = if a = b then 0 else 1 / 2 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [qmcEdgeTerm, TensorGate, Matrix.kronecker_apply,
      pauliX, pauliY, pauliZ, Matrix.one_apply]

/-- Exact trace of the three-qubit triangle Hamiltonian: `Tr(H_{K₃}) = 6`. -/
theorem triangleHamiltonian_trace :
    Matrix.trace triangleHamiltonian = 6 := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  change (∑ x : Fin 3 → Fin 2, triangleHamiltonian x x) = 6
  rw [← threeQubitEquiv.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, threeQubitEquiv, Equiv.coe_fn_symm_mk,
    triangleHamiltonian, Matrix.add_apply, embedTwoQubit_diag, qmcEdgeTerm_diag,
    h10, h20, h21, if_true, if_false]
  norm_num

/-- Sum-of-squares decomposition of `(3 / 2) I - triangleHamiltonian`:
let `B = (3 / 2) I - triangleHamiltonian`; then `Bᴴ * B = (3 / 2) • B`. -/
theorem triangleSpectralGap_Gram :
    let B : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
      (3 / 2 : ℂ) • 1 - triangleHamiltonian
    B.conjTranspose * B = (3 / 2 : ℂ) • B := by
  intro B
  have hH : triangleHamiltonian.conjTranspose = triangleHamiltonian :=
    triangleHamiltonian_isHermitian
  have hB : B.conjTranspose = B := by
    dsimp [B]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH]
    norm_num
  rw [hB]
  dsimp [B]
  have hsq := triangleHamiltonian_sq
  have hexp : ((3 / 2 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) -
        triangleHamiltonian) *
      ((3 / 2 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) -
        triangleHamiltonian) =
      (9 / 4 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) -
        (3 : ℂ) • triangleHamiltonian +
        triangleHamiltonian * triangleHamiltonian := by
    ext x y
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
      smul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hsq]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem trace_conjTranspose_mul_self_outerProduct_re_nonneg
    {I : Type*} [Fintype I]
    (M : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    0 ≤ (Matrix.trace ((M.conjTranspose * M) * outerProduct ψ)).re := by
  have h : (Matrix.trace ((M.conjTranspose * M) * outerProduct ψ)).re =
      ∑ i : I, ‖(M.mulVec ψ) i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      outerProduct_apply, Matrix.mulVec, dotProduct]
    have hswap :
        (∑ i : I, ∑ k : I, (∑ j : I, star (M j i) * M j k) * (ψ k * (starRingEnd ℂ) (ψ i))) =
        ∑ j : I, (∑ k : I, M j k * ψ k) * (starRingEnd ℂ) (∑ i : I, M j i * ψ i) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      have h1 :
          (∑ i : I, ∑ k : I, ∑ j : I, star (M j i) * M j k * (ψ k * (starRingEnd ℂ) (ψ i))) =
          ∑ i : I, ∑ j : I, ∑ k : I, star (M j i) * M j k * (ψ k * (starRingEnd ℂ) (ψ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      change star (M j i) * M j k * (ψ k * star (ψ i)) =
        M j k * ψ k * (star (M j i) * star (ψ i))
      ring
    rw [hswap, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    set z : ℂ := ∑ k : I, M j k * ψ k
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  rw [h]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Exact spectral bounds for the three-qubit triangle (`K₃`) Hamiltonian:
every normalized three-qubit state `ψ : QState (Fin 3 → Fin 2)` satisfies
`0 ≤ Re Tr(triangleHamiltonian * outerProduct ψ) ≤ 3 / 2`. -/
theorem triangleHamiltonian_energy_bounds
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3 → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    0 ≤ (Matrix.trace (triangleHamiltonian * outerProduct ψ)).re ∧
      (Matrix.trace (triangleHamiltonian * outerProduct ψ)).re ≤ 3 / 2 := by
  have htr : (Matrix.trace (outerProduct ψ)).re = 1 := by
    rw [(outerProduct_density hψ).2, Complex.one_re]
  have hlow_gram : (2 / 3 : ℂ) • (triangleHamiltonian.conjTranspose * triangleHamiltonian) =
      triangleHamiltonian := by
    rw [triangleHamiltonian_isHermitian.eq, triangleHamiltonian_sq, smul_smul]
    norm_num
  have hlow : 0 ≤ (Matrix.trace (triangleHamiltonian * outerProduct ψ)).re := by
    rw [← hlow_gram, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hre :
        ((2 / 3 : ℂ) * (triangleHamiltonian.conjTranspose * triangleHamiltonian *
          outerProduct ψ).trace).re =
        (2 / 3 : ℝ) * (triangleHamiltonian.conjTranspose * triangleHamiltonian *
          outerProduct ψ).trace.re := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_nonneg (by norm_num)
      (trace_conjTranspose_mul_self_outerProduct_re_nonneg triangleHamiltonian ψ)
  let B : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    (3 / 2 : ℂ) • 1 - triangleHamiltonian
  have hB_gram : B.conjTranspose * B = (3 / 2 : ℂ) • B := triangleSpectralGap_Gram
  have hup_gram : (2 / 3 : ℂ) • (B.conjTranspose * B) = B := by
    rw [hB_gram, smul_smul]
    norm_num
  have hB_nonneg : 0 ≤ (Matrix.trace (B * outerProduct ψ)).re := by
    rw [← hup_gram, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hre :
        ((2 / 3 : ℂ) * (B.conjTranspose * B * outerProduct ψ).trace).re =
        (2 / 3 : ℝ) * (B.conjTranspose * B * outerProduct ψ).trace.re := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_nonneg (by norm_num)
      (trace_conjTranspose_mul_self_outerProduct_re_nonneg B ψ)
  have hB_expand : (Matrix.trace (B * outerProduct ψ)).re =
      (3 / 2 : ℝ) - (Matrix.trace (triangleHamiltonian * outerProduct ψ)).re := by
    dsimp [B]
    rw [sub_mul, Matrix.trace_sub, Matrix.smul_mul, one_mul, Matrix.trace_smul,
      Complex.sub_re]
    have hsmul : (((3 / 2 : ℂ) • Matrix.trace (outerProduct ψ)).re) = 3 / 2 := by
      rw [(outerProduct_density hψ).2]
      norm_num
    rw [hsmul]
  refine ⟨hlow, ?_⟩
  linarith

/-- Any normalized three-qubit state has `K₃` energy strictly less than the
non-matching three-edge antiparallel sum `3 * (16 / 25) = 48 / 25`. -/
theorem triangleHamiltonian_energy_lt_three_antiparallel
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3 → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (Matrix.trace (triangleHamiltonian * outerProduct ψ)).re < 48 / 25 := by
  have h := (triangleHamiltonian_energy_bounds ψ hψ).2
  linarith

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
