import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalBlockEndpoint
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Cross-state rational Gram identities and shared-register Hilbert inner-product endpoint

This module connects the single-state compiled rational completion blocks on the shared
register (`SharedRationalBlockEndpoint`) across pairs of states `(x, y : Fin n)` to recover
the normalized coupling Gram inner products:

1. `sourceCompression_cross_gram` and `compileTargets_ideal_cross_gram`:
   For any pair of transitions `(a, x)` and `(b, y)`, the inner product of the compressed
   ideal rows `normalizedRow` and padded `idealVector` equals
   `S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))`.
2. `abs_entry_le_one_of_transpose_mul_self`, `sum_mul_sub_mul_le_of_scaled_entry_bounds`,
   and `compileCheckedBlock_cross_gram_approx`:
   The inner product of the exact rational Householder products `emittedProduct` for
   compiled blocks `x` and `y` approximates the normalized coupling Gram entry within
   `(checked_x.bound : ℝ) + (checked_y.bound : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2)`.
3. `sharedRegister_outerFlag_injective`, `sharedFlagControlledReflectionSeq_inner_endpoint`,
   and `sharedCompiledBlocks_gram_endpoint`:
   On the shared physical register with `sharedOuterFlag s r q = true`, the quantum Hilbert
   inner product `Inner ψ_x ψ_y` between the multi-reflection states for `x` and `y` has
   zero imaginary part and real part within `1 / (2 : ℝ) ^ (k + 2)` of
   `S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RationalGram

set_option autoImplicit false
set_option maxHeartbeats 3000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Cross-State `normalizedRow` and `idealVector` Gram Identities -/

/-- For any compressed LDL factorization `sourceCompression n C = some Q` and any pair of
indices `(a, x)` and `(b, y)`, the inner product of `normalizedRow` equals the normalized
rational source entry `(C a b x y : ℝ) / (Real.sqrt (P a x : ℝ) * Real.sqrt (P b y : ℝ))`. -/
theorem sourceCompression_cross_gram {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (Q : Compression (n * n)) (hQ : sourceCompression n C = some Q)
    (a b x y : Fin n) :
    (∑ j : Fin Q.indices.length,
      normalizedRow Q (P a x) (finProdFinEquiv (a, x)) j *
        normalizedRow Q (P b y) (finProdFinEquiv (b, y)) j) =
      (C a b x y : ℝ) / (Real.sqrt (P a x : ℝ) * Real.sqrt (P b y : ℝ)) := by
  obtain ⟨_, hd, hG⟩ := sourceCompression_sound n C Q hQ
  have hdot :
      (∑ j : Fin Q.indices.length,
        gram Q (finProdFinEquiv (a, x)) j * gram Q (finProdFinEquiv (b, y)) j) =
        (C a b x y : ℝ) := by
    have he := congrArg (fun A => A (finProdFinEquiv (a, x)) (finProdFinEquiv (b, y))) hG
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix, sourceMatrix_entry] using he
  simp_rw [normalizedRow_entry Q (fun j => le_of_lt (hd j)), div_mul_div_comm]
  rw [← Finset.sum_div, hdot]

/-- Cross-state Gram identity for the padded `idealVector` columns of a compiled
`RoundedTargets n` table `T`. -/
theorem compileTargets_ideal_cross_gram {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a b x y : Fin n) :
    (∑ j : Fin (2 ^ T.registerBits),
      idealVector T.compression (P a x) (2 ^ T.registerBits) (finProdFinEquiv (a, x)) j *
        idealVector T.compression (P b y) (2 ^ T.registerBits) (finProdFinEquiv (b, y)) j) =
      S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y)) := by
  obtain ⟨_, hQ, _, _, _, hD, _⟩ := compileTargets_endpoint n C P k T hT
  rw [idealVector_inner _ _ _ _ hD,
    sourceCompression_cross_gram C P T.compression hQ a b x y,
    hC a b x y, hP a x, hP b y]

/-- Every coordinate of `idealVector` for a positive-probability transition `(a, x)`
has absolute value at most `1`. -/
theorem compileTargets_idealVector_abs_le_one {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (j : Fin (2 ^ T.registerBits)) :
    |idealVector T.compression (P a x) (2 ^ T.registerBits) (finProdFinEquiv (a, x)) j| ≤ 1 := by
  obtain ⟨_, hQ, _, _, _, _, _⟩ := compileTargets_endpoint n C P k T hT
  obtain ⟨_, hd, _⟩ := sourceCompression_sound n C T.compression hQ
  exact (roundedCoordinates_bounds T.compression (fun i => le_of_lt (hd i)) (P a x) ha
    T.classicalBits (2 ^ T.registerBits) (finProdFinEquiv (a, x))
    (sourceCompression_radicand S C P hC hP T.compression hQ a x ha) j).2

/-! ## Part 2: Cross-State `emittedProduct` Inner-Product Approximation -/

/-- Every entry of a real matrix `M` with orthonormal columns (`Mᵀ * M = 1`) has
absolute value at most `1`. -/
theorem abs_entry_le_one_of_transpose_mul_self {m d : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (hM : Mᵀ * M = 1)
    (j : Fin m) (a : Fin d) :
    |M j a| ≤ 1 := by
  have hcol : (∑ i : Fin m, (M i a) ^ 2) = 1 := by
    have h := congrArg (fun A => A a a) hM
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, pow_two] using h
  have hj : (M j a) ^ 2 ≤ ∑ i : Fin m, (M i a) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (M i a)) (Finset.mem_univ j)
  rw [hcol] at hj
  have habs : |M j a| ^ 2 ≤ 1 := by simpa using hj
  nlinarith [abs_nonneg (M j a)]

/-- Inner-product perturbation bound for `2 ^ r`-dimensional vectors given `2 ^ r`-scaled
entrywise error bounds `B₁, B₂` and unit coordinate bounds on `u` and `v'`. -/
theorem sum_mul_sub_mul_le_of_scaled_entry_bounds {r : ℕ}
    (u v u' v' : Fin (2 ^ r) → ℝ) (B₁ B₂ : ℝ)
    (hu : ∀ j, |u j| ≤ 1) (hv' : ∀ j, |v' j| ≤ 1)
    (h₁ : ∀ j, ((2 ^ r : ℕ) : ℝ) * |u j - v j| ≤ B₁)
    (h₂ : ∀ j, ((2 ^ r : ℕ) : ℝ) * |u' j - v' j| ≤ B₂) :
    |(∑ j : Fin (2 ^ r), u j * u' j) - (∑ j : Fin (2 ^ r), v j * v' j)| ≤ B₁ + B₂ := by
  let D : ℝ := ((2 ^ r : ℕ) : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hterm (j : Fin (2 ^ r)) :
      D * |u j * u' j - v j * v' j| ≤ B₁ + B₂ := by
    have hsplit : u j * u' j - v j * v' j =
        (u j - v j) * v' j + u j * (u' j - v' j) := by ring
    have habs : |u j * u' j - v j * v' j| ≤ |u j - v j| + |u' j - v' j| := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hleft : |u j - v j| * |v' j| ≤ |u j - v j| * 1 :=
        mul_le_mul_of_nonneg_left (hv' j) (abs_nonneg _)
      have hright : |u j| * |u' j - v' j| ≤ 1 * |u' j - v' j| :=
        mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left habs hD.le
    linarith [h₁ j, h₂ j]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2 ^ r)))) => hterm j)
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsum_abs : (∑ j : Fin (2 ^ r), |u j * u' j - v j * v' j|) ≤ B₁ + B₂ :=
    le_of_mul_le_mul_left hsum hD
  calc |(∑ j : Fin (2 ^ r), u j * u' j) - (∑ j : Fin (2 ^ r), v j * v' j)|
      = |∑ j : Fin (2 ^ r), (u j * u' j - v j * v' j)| := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin (2 ^ r), |u j * u' j - v j * v' j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ B₁ + B₂ := hsum_abs

/-- For any two checked completion blocks `checked_x` and `checked_y` produced by
`compileCheckedBlock T k`, the inner product of their `emittedProduct` columns at
`aD` (`aD.val = a.val`) and `bD` (`bD.val = b.val`) approximates the normalized
coupling Gram entry within `(checked_x.bound : ℝ) + (checked_y.bound : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2)`. -/
theorem compileCheckedBlock_cross_gram_approx {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x y a b : Fin n) (ha : 0 < P a x) (hb : 0 < P b y)
    (aD bD : Fin (2 ^ T.registerBits)) (haD : aD.val = a.val) (hbD : bD.val = b.val)
    (checked_x checked_y : CheckedCompletion (2 ^ T.registerBits))
    (hx : compileCheckedBlock T k x = some checked_x)
    (hy : compileCheckedBlock T k y = some checked_y) :
    let r := T.registerBits
    |(∑ j : Fin (2 ^ r),
        emittedProduct checked_x.block.directions (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j aD *
          emittedProduct checked_y.block.directions (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j bD) -
      S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
      (checked_x.bound : ℝ) + (checked_y.bound : ℝ) ∧
    (checked_x.bound : ℝ) + (checked_y.bound : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2) := by
  dsimp only
  obtain ⟨cx, hcx, _, _, _, _, hbx_le, _, _, horth_x, hcol_x⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT x
  obtain ⟨cy, hcy, _, _, _, _, hby_le, _, _, _, hcol_y⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT y
  have heq_x : checked_x = cx := Option.some.inj (hx.symm.trans hcx)
  have heq_y : checked_y = cy := Option.some.inj (hy.symm.trans hcy)
  subst heq_x
  subst heq_y
  constructor
  · rw [← compileTargets_ideal_cross_gram S C P hC hP k T hT a b x y]
    exact sum_mul_sub_mul_le_of_scaled_entry_bounds
      (fun j => emittedProduct checked_x.block.directions 1 j aD)
      (fun j => idealVector T.compression (P a x) (2 ^ T.registerBits) (finProdFinEquiv (a, x)) j)
      (fun j => emittedProduct checked_y.block.directions 1 j bD)
      (fun j => idealVector T.compression (P b y) (2 ^ T.registerBits) (finProdFinEquiv (b, y)) j)
      (checked_x.bound : ℝ) (checked_y.bound : ℝ)
      (fun j => abs_entry_le_one_of_transpose_mul_self _ horth_x j aD)
      (fun j => compileTargets_idealVector_abs_le_one S C P hC hP k T hT b y hb j)
      (fun j => hcol_x a ha aD haD j)
      (fun j => hcol_y b hb bD hbD j)
  · have hbxR : (checked_x.bound : ℝ) ≤ 1 / ((2 ^ (k + 3) : ℕ) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hbx_le
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h
    have hbyR : (checked_y.bound : ℝ) ≤ 1 / ((2 ^ (k + 3) : ℕ) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hby_le
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h
    push_cast at hbxR hbyR
    have hpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
      ring
    have hsum_pow : 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 3) = 1 / (2 : ℝ) ^ (k + 2) := by
      rw [hpow]
      have hne : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
      field_simp
      ring
    linarith

/-! ## Part 3: Shared-Register Basis Injectivity and Hilbert `Inner` Endpoint -/

/-- Two `sharedOuterFlag = true` basis registers coincide if and only if both their
outer index and system index coincide. -/
theorem sharedRegister_outerFlag_pair_eq (s r q : ℕ)
    (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)) :
    Function.update (sharedRegister s r q o₁.val j₁.val) (sharedOuterFlag s r q) true =
      Function.update (sharedRegister s r q o₂.val j₂.val) (sharedOuterFlag s r q) true ↔
      o₂ = o₁ ∧ j₂ = j₁ := by
  constructor
  · intro h
    have h0 := congrArg (fun x => Function.update x (sharedOuterFlag s r q) false) h
    simp only [Function.update_idem] at h0
    rw [show Function.update (sharedRegister s r q o₁.val j₁.val) (sharedOuterFlag s r q) false =
          sharedRegister s r q o₁.val j₁.val by
        rw [← sharedRegister_outerFlag_false s r q o₁.val j₁.val, Function.update_eq_self],
      show Function.update (sharedRegister s r q o₂.val j₂.val) (sharedOuterFlag s r q) false =
          sharedRegister s r q o₂.val j₂.val by
        rw [← sharedRegister_outerFlag_false s r q o₂.val j₂.val, Function.update_eq_self]] at h0
    exact (sharedRegister_pair_eq s r q o₁ o₂ j₁ j₂).mp h0
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For fixed outer index `o : Fin (2 ^ s)`, the map sending `j : Fin (2 ^ r)` to the
`sharedOuterFlag = true` register `Function.update (sharedRegister s r q o.val j.val) (sharedOuterFlag s r q) true`
is injective. -/
theorem sharedRegister_outerFlag_injective (s r q : ℕ) (o : Fin (2 ^ s)) :
    Function.Injective (fun j : Fin (2 ^ r) =>
      Function.update (sharedRegister s r q o.val j.val) (sharedOuterFlag s r q) true) := by
  intro j₁ j₂ h
  exact ((sharedRegister_outerFlag_pair_eq s r q o o j₁ j₂).mp h).2.symm

/-- The Hilbert inner product `Inner` of two real linear combinations of orthonormal
basis kets indexed by an injective map `f : Fin m → I` equals the real dot product of
their coefficients cast to `ℂ`. -/
theorem inner_sum_real_ket_of_injective {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (f : Fin m → I) (hf : Function.Injective f) (u v : Fin m → ℝ) :
    Qatlib.Foundations.PureStateMath.Inner
      (∑ k : Fin m, ((u k : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (f k))
      (∑ l : Fin m, ((v l : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (f l)) =
      ((∑ k : Fin m, u k * v k : ℝ) : ℂ) := by
  unfold Qatlib.Foundations.PureStateMath.Inner
  rw [star_sum, sum_dotProduct]
  simp only [dotProduct_sum, star_smul, RCLike.star_def, Complex.conj_ofReal,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  change (∑ k : Fin m, ∑ l : Fin m,
    ((v l : ℝ) : ℂ) * (((u k : ℝ) : ℂ) *
      Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (f k)) (Qatlib.Foundations.PureStateMath.Ket (f l)))) = _
  simp only [inner_ket_ket, hf.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The Hilbert inner product `Inner` between two ideal multi-reflection states on the
shared register (`sharedOuterFlag = true`, same outer basis index `o`) equals the dot
product of the corresponding columns of `emittedProduct dirs_x 1` and `emittedProduct dirs_y 1`. -/
theorem sharedFlagControlledReflectionSeq_inner_endpoint
    (s r q : ℕ)
    (dirs_x dirs_y : List (Vector ℚ (2 ^ r)))
    (vs_x vs_y : List (List ℚ))
    (hdirs_x : ∀ d ∈ dirs_x, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2)
    (hvs_x : vs_x = rationalBlockDirections r dirs_x)
    (hdirs_y : ∀ d ∈ dirs_y, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2)
    (hvs_y : vs_y = rationalBlockDirections r dirs_y)
    (o : Fin (2 ^ s)) (j₀ j₁ : Fin (2 ^ r)) :
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_x)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val j₀.val)
          (sharedOuterFlag s r q) true)))
      (ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_y)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val j₁.val)
          (sharedOuterFlag s r q) true))) =
      ((∑ j : Fin (2 ^ r),
        emittedProduct dirs_x (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ *
          emittedProduct dirs_y (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₁ : ℝ) : ℂ) := by
  subst hvs_x
  subst hvs_y
  rw [sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
      s r q dirs_x hdirs_x o j₀,
    sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
      s r q dirs_y hdirs_y o j₁]
  exact inner_sum_real_ket_of_injective
    (fun j : Fin (2 ^ r) =>
      Function.update (sharedRegister s r q o.val j.val) (sharedOuterFlag s r q) true)
    (sharedRegister_outerFlag_injective s r q o)
    (fun j => emittedProduct dirs_x 1 j j₀)
    (fun j => emittedProduct dirs_y 1 j j₁)

/-- Complete cross-state Hilbert inner-product endpoint for compiled rational completion
blocks on the shared register: the inner product `Inner ψ_x ψ_y` has zero imaginary part
and real part within `(checked_x.bound : ℝ) + (checked_y.bound : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2)`
of `S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))`. -/
theorem sharedCompiledBlocks_gram_endpoint
    {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (o : Fin (2 ^ s))
    (x y a b : Fin n) (ha : 0 < P a x) (hb : 0 < P b y)
    (aD bD : Fin (2 ^ T.registerBits)) (haD : aD.val = a.val) (hbD : bD.val = b.val)
    (checked_x checked_y : CheckedCompletion (2 ^ T.registerBits))
    (hx : compileCheckedBlock T k x = some checked_x)
    (hy : compileCheckedBlock T k y = some checked_y) :
    let r := T.registerBits
    let vs_x := rationalBlockDirections r checked_x.block.directions
    let vs_y := rationalBlockDirections r checked_y.block.directions
    let ψ_x := ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_x)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val aD.val)
        (sharedOuterFlag s r q) true))
    let ψ_y := ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_y)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val bD.val)
        (sharedOuterFlag s r q) true))
    (Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).im = 0 ∧
    |(Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).re -
      S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
      (checked_x.bound : ℝ) + (checked_y.bound : ℝ) ∧
    |(Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).re -
      S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
      1 / (2 : ℝ) ^ (k + 2) := by
  dsimp only
  obtain ⟨cx, hcx, _, _, _, _, _, _, hsafe_x, _, _⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT x
  obtain ⟨cy, hcy, _, _, _, _, _, _, hsafe_y, _, _⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT y
  have heq_x : checked_x = cx := Option.some.inj (hx.symm.trans hcx)
  have heq_y : checked_y = cy := Option.some.inj (hy.symm.trans hcy)
  subst heq_x
  subst heq_y
  have hInner := sharedFlagControlledReflectionSeq_inner_endpoint
    s T.registerBits q checked_x.block.directions checked_y.block.directions
    (rationalBlockDirections T.registerBits checked_x.block.directions)
    (rationalBlockDirections T.registerBits checked_y.block.directions)
    hsafe_x rfl hsafe_y rfl o aD bD
  have happrox := compileCheckedBlock_cross_gram_approx S C P hC hP k T hT
    x y a b ha hb aD bD haD hbD checked_x checked_y hx hy
  rw [hInner]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨trivial, happrox.1, happrox.1.trans happrox.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RationalGram

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RationalGram (
  sourceCompression_cross_gram
  compileTargets_ideal_cross_gram
  compileTargets_idealVector_abs_le_one
  abs_entry_le_one_of_transpose_mul_self
  sum_mul_sub_mul_le_of_scaled_entry_bounds
  compileCheckedBlock_cross_gram_approx
  sharedRegister_outerFlag_pair_eq
  sharedRegister_outerFlag_injective
  inner_sum_real_ket_of_injective
  sharedFlagControlledReflectionSeq_inner_endpoint
  sharedCompiledBlocks_gram_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RationalGram (
  sourceCompression_cross_gram
  compileTargets_ideal_cross_gram
  compileTargets_idealVector_abs_le_one
  abs_entry_le_one_of_transpose_mul_self
  sum_mul_sub_mul_le_of_scaled_entry_bounds
  compileCheckedBlock_cross_gram_approx
  sharedRegister_outerFlag_pair_eq
  sharedRegister_outerFlag_injective
  inner_sum_real_ket_of_injective
  sharedFlagControlledReflectionSeq_inner_endpoint
  sharedCompiledBlocks_gram_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RationalGram (
  sourceCompression_cross_gram
  compileTargets_ideal_cross_gram
  compileTargets_idealVector_abs_le_one
  abs_entry_le_one_of_transpose_mul_self
  sum_mul_sub_mul_le_of_scaled_entry_bounds
  compileCheckedBlock_cross_gram_approx
  sharedRegister_outerFlag_pair_eq
  sharedRegister_outerFlag_injective
  inner_sum_real_ket_of_injective
  sharedFlagControlledReflectionSeq_inner_endpoint
  sharedCompiledBlocks_gram_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
