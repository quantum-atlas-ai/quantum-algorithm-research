import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullBankSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Step-channel Kraus bridge from the full-space shared rational bank to `weightedLift`

This module bridges the full-space compiled rational reflection bank on the shared physical
register (`SharedRationalFullBankSynthesis`) to the stationary-ratio quantum channel
`weightedLift S π` (`GeneralWeightedChannel`):

1. `sharedSectorFreshEmbed`, `sharedSectorBlock`, and
   `sharedSectorBlock_error_le_freshColumns_error`:
   Every outer sector's system frame `sharedSectorSystemFrame s r q o.val` factors through
   `sharedFreshColumns s r q` via an isometric embedding `sharedSectorFreshEmbed s r q o.val`,
   so the reference-tensored L2 operator-norm error of every sector block
   `sharedSectorBlock s r q o'.val o.val` is bounded by the global fresh-column error.
2. `sharedSectorBlock_allStatesBankIdealMatrix_selected`,
   `sharedSectorBlock_allStatesBankIdealMatrix_unselected`, and
   `sharedSectorBlock_allStatesBankIdealMatrix_of_ne`:
   Explicit sector-block matrix evaluation for `allStatesBankIdealMatrix s r q dirsOf` across
   active diagonal blocks (`o.val < n`), padding diagonal blocks (`n ≤ o.val`), and off-diagonal
   blocks (`o' ≠ o`).
3. `idealStepKraus`, `compiledStepKraus`, `sharedBankStepKraus`, `stepKrausChannel`,
   `stepKrausChannel_idealStepKraus_eq_weightedLift`,
   `compileCheckedBlock_scaled_cross_gram_approx`, and `sharedRationalStepChannel_endpoint`:
   The ideal step Kraus channel equals `weightedLift S π` identically; the full-bank ideal
   sector blocks realize `compiledStepKraus` exactly; the executed full-bank sector blocks
   approximate the ideal sector blocks within `1 / (2 : ℝ) ^ (k + 2)` in reference-tensored
   L2 operator norm; and the scaled cross-Gram inner products of `compiledStepKraus`
   unconditionally approximate `S.coupling a b x y` within `1 / (2 : ℝ) ^ (k + 2)` for all
   `a, b, x, y : Fin n` (including zero-probability transitions).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Sector-to-Fresh Isometric Factorization & `sharedSectorBlock` Error Bounds -/

/-- Basis element in `WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)` for
outer index `o` and system index `j : Fin (2 ^ r)`. -/
def sharedSectorFreshBasis (s r q o : ℕ) (j : Fin (2 ^ r)) :
    WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) :=
  ⟨sharedRegister s r q o j.val, sharedRegister_fresh s r q o j.val⟩

/-- Embedding of the `2 ^ r`-dimensional system space of outer sector `o` into the clean
fresh reflection frame `WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)`. -/
def sharedSectorFreshEmbed (s r q o : ℕ) :
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) (Fin (2 ^ r)) ℂ :=
  fun a j => Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val) a.val

theorem sharedSectorFreshEmbed_eq_ket (s r q o : ℕ)
    (a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) (j : Fin (2 ^ r)) :
    sharedSectorFreshEmbed s r q o a j =
      Qatlib.Foundations.PureStateMath.Ket (sharedSectorFreshBasis s r q o j) a := by
  simp [sharedSectorFreshEmbed, sharedSectorFreshBasis, Qatlib.Foundations.PureStateMath.Ket, Subtype.ext_iff]

/-- `sharedFreshColumns s r q` multiplied by `sharedSectorFreshEmbed s r q o` recovers
the physical sector system frame `sharedSectorSystemFrame s r q o`. -/
theorem sharedFreshColumns_mul_sharedSectorFreshEmbed (s r q o : ℕ) :
    sharedFreshColumns s r q * sharedSectorFreshEmbed s r q o =
      sharedSectorSystemFrame s r q o := by
  ext y j
  rw [Matrix.mul_apply]
  have hterm (a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) :
      sharedFreshColumns s r q y a * sharedSectorFreshEmbed s r q o a j =
        if a = sharedSectorFreshBasis s r q o j then
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val) y
        else 0 := by
    rw [sharedSectorFreshEmbed_eq_ket]
    by_cases ha : a = sharedSectorFreshBasis s r q o j
    · subst ha
      simp [sharedFreshColumns, workColumns, Matrix.one_apply, sharedSectorFreshBasis,
        Qatlib.Foundations.PureStateMath.Ket]
    · simp [Qatlib.Foundations.PureStateMath.Ket, ha]
  simp_rw [hterm]
  simp [sharedSectorSystemFrame]

/-- For any outer sector `o : Fin (2 ^ s)`, `sharedSectorFreshEmbed s r q o.val` is an isometry. -/
theorem sharedSectorFreshEmbed_isometry (s r q : ℕ) (o : Fin (2 ^ s)) :
    (sharedSectorFreshEmbed s r q o.val)ᴴ * sharedSectorFreshEmbed s r q o.val = 1 := by
  have hinj : Function.Injective (sharedSectorFreshBasis s r q o.val) := by
    intro j₁ j₂ h
    exact sharedRegister_system_basis_injective s r q o (congrArg Subtype.val h)
  ext j₁ j₂
  have hcol (j : Fin (2 ^ r)) :
      (fun a => sharedSectorFreshEmbed s r q o.val a j) =
        Qatlib.Foundations.PureStateMath.Ket (sharedSectorFreshBasis s r q o.val j) := by
    funext a
    exact sharedSectorFreshEmbed_eq_ket s r q o.val a j
  change Qatlib.Foundations.PureStateMath.Inner
    (fun a => sharedSectorFreshEmbed s r q o.val a j₁)
    (fun a => sharedSectorFreshEmbed s r q o.val a j₂) = _
  rw [hcol j₁, hcol j₂, inner_ket_ket]
  simp only [hinj.eq_iff, Matrix.one_apply]

/-- Reduced `2 ^ r × 2 ^ r` system-register matrix block of a shared-register operator `M`
from input outer sector `o` to output outer sector `o'`. -/
noncomputable def sharedSectorBlock (s r q o' o : ℕ)
    (M : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ :=
  (sharedSectorSystemFrame s r q o')ᴴ * M * sharedSectorSystemFrame s r q o

theorem sharedSectorBlock_sub (s r q o' o : ℕ)
    (W U : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    sharedSectorBlock s r q o' o W - sharedSectorBlock s r q o' o U =
      (sharedSectorSystemFrame s r q o')ᴴ * ((W - U) * sharedSectorSystemFrame s r q o) := by
  simp only [sharedSectorBlock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem sharedSectorBlock_apply (s r q o' o : ℕ)
    (M : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)
    (j' j : Fin (2 ^ r)) :
    sharedSectorBlock s r q o' o M j' j =
      ApplyGate M (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val))
        (sharedRegister s r q o' j'.val) := by
  rw [sharedSectorBlock, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    sharedSectorSystemFrame, ApplyGate, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (sharedRegister s r q o' j'.val)]
  · simp [Qatlib.Foundations.PureStateMath.Ket]
  · intro y _ hy
    simp [Qatlib.Foundations.PureStateMath.Ket, hy]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- Reference-tensored L2 operator-norm error on `sharedSectorSystemFrame s r q o.val`
is bounded by the clean-frame error on `sharedFreshColumns s r q`. -/
theorem sharedSectorSystemFrame_error_le_freshColumns_error
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (o : Fin (2 ^ s))
    (W U : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    ‖((W - U) * sharedSectorSystemFrame s r q o.val) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((W - U) * sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ := by
  have hfac :
      ((W - U) * sharedSectorSystemFrame s r q o.val) ⊗ₖ (1 : Matrix R R ℂ) =
        (((W - U) * sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)) *
          (sharedSectorFreshEmbed s r q o.val ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← sharedFreshColumns_mul_sharedSectorFreshEmbed s r q o.val, ← Matrix.mul_assoc]
    simpa only [Matrix.one_mul] using
      Matrix.mul_kronecker_mul ((W - U) * sharedFreshColumns s r q)
        (sharedSectorFreshEmbed s r q o.val) (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hE_norm :
      ‖sharedSectorFreshEmbed s r q o.val ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 :=
    sharedIsometry_reference_norm (sharedSectorFreshEmbed s r q o.val)
      (sharedSectorFreshEmbed_isometry s r q o)
  rw [hfac]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE_norm)

/-- Reference-tensored L2 operator-norm error on `sharedSectorBlock s r q o'.val o.val`
is bounded by the clean-frame error on `sharedFreshColumns s r q`. -/
theorem sharedSectorBlock_error_le_freshColumns_error
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (o' o : Fin (2 ^ s))
    (W U : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) :
    ‖(sharedSectorBlock s r q o'.val o.val W -
        sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((W - U) * sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ := by
  have hfac :
      (sharedSectorBlock s r q o'.val o.val W -
          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ) =
        ((sharedSectorSystemFrame s r q o'.val ⊗ₖ (1 : Matrix R R ℂ))ᴴ) *
          (((W - U) * sharedSectorSystemFrame s r q o.val) ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [sharedSectorBlock_sub, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simpa only [Matrix.one_mul] using
      Matrix.mul_kronecker_mul (sharedSectorSystemFrame s r q o'.val)ᴴ
        ((W - U) * sharedSectorSystemFrame s r q o.val)
        (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hF'_norm :
      ‖(sharedSectorSystemFrame s r q o'.val ⊗ₖ (1 : Matrix R R ℂ))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact sharedIsometry_reference_norm (sharedSectorSystemFrame s r q o'.val)
      (sharedSectorSystemFrame_isometry s r q o')
  rw [hfac]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hF'_norm).trans ?_
  exact sharedSectorSystemFrame_error_le_freshColumns_error s r q o W U

/-! ## Part 2: Exact Ideal `sharedSectorBlock` Identities for `allStatesBankIdealMatrix` -/

/-- On an active outer sector `o : Fin (2 ^ s)` (`ho : o.val < n`), the diagonal sector block
`sharedSectorBlock s r q o.val o.val (allStatesBankIdealMatrix s r q dirsOf)` is the exact
rational Householder product `emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions 1` cast to `ℂ`. -/
theorem sharedSectorBlock_allStatesBankIdealMatrix_selected {n : ℕ}
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (o : Fin (2 ^ s)) (ho : o.val < n) :
    sharedSectorBlock s r q o.val o.val (allStatesBankIdealMatrix s r q dirsOf) =
      (emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions
        (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ)).map Complex.ofReal := by
  ext j' j₀
  rw [sharedSectorBlock_apply,
    allStatesBankIdealMatrix_column_selected hs hn dirsOf hdirs o ho j₀]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hterm (j : Fin (2 ^ r)) :
      ((emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions 1 j j₀ : ℝ) : ℂ) *
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
            (sharedRegister s r q o.val j'.val) =
        if j = j' then
          ((emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions 1 j' j₀ : ℝ) : ℂ)
        else 0 := by
    by_cases hj : j = j'
    · subst hj
      simp [Qatlib.Foundations.PureStateMath.Ket]
    · have hne : sharedRegister s r q o.val j'.val ≠ sharedRegister s r q o.val j.val :=
        fun h => hj (sharedRegister_system_basis_injective s r q o h.symm)
      simp [Qatlib.Foundations.PureStateMath.Ket, hj, hne]
  simp_rw [hterm]
  simp

/-- On an inactive padding outer sector `o : Fin (2 ^ s)` (`ho : n ≤ o.val`), the diagonal
sector block `sharedSectorBlock s r q o.val o.val (allStatesBankIdealMatrix s r q dirsOf)`
is the identity matrix `1`. -/
theorem sharedSectorBlock_allStatesBankIdealMatrix_unselected {n : ℕ}
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (o : Fin (2 ^ s)) (ho : n ≤ o.val) :
    sharedSectorBlock s r q o.val o.val (allStatesBankIdealMatrix s r q dirsOf) = 1 := by
  ext j' j₀
  rw [sharedSectorBlock_apply,
    allStatesBankIdealMatrix_column_unselected hs hn dirsOf o ho j₀]
  simp only [Qatlib.Foundations.PureStateMath.Ket, (sharedRegister_system_basis_injective s r q o).eq_iff,
    Matrix.one_apply]

/-- For distinct outer sectors `o' ≠ o`, the off-diagonal sector block
`sharedSectorBlock s r q o'.val o.val (allStatesBankIdealMatrix s r q dirsOf)` is `0`. -/
theorem sharedSectorBlock_allStatesBankIdealMatrix_of_ne {n : ℕ}
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (o' o : Fin (2 ^ s)) (hne : o' ≠ o) :
    sharedSectorBlock s r q o'.val o.val (allStatesBankIdealMatrix s r q dirsOf) = 0 := by
  ext j' j₀
  rw [sharedSectorBlock_apply,
    allStatesBankIdealMatrix_column_dichotomy hs hn dirsOf hdirs o j₀]
  split_ifs with ho
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hreg_ne : sharedRegister s r q o'.val j'.val ≠ sharedRegister s r q o.val j.val :=
      fun h => hne ((sharedRegister_pair_eq s r q o' o j' j).mp h).1.symm
    simp [Qatlib.Foundations.PureStateMath.Ket, hreg_ne]
  · have hreg_ne : sharedRegister s r q o'.val j'.val ≠ sharedRegister s r q o.val j₀.val :=
      fun h => hne ((sharedRegister_pair_eq s r q o' o j' j₀).mp h).1.symm
    simp [Qatlib.Foundations.PureStateMath.Ket, hreg_ne]

/-! ## Part 3: Step Kraus Operators & Exact/Approximate Lifting to `weightedLift S π` -/

theorem coupling_eq_zero_of_kernel_left_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (a b x y : Ω) (h0 : S.kernel a x = 0) :
    S.coupling a b x y = 0 := by
  have hle : S.coupling a b x y ≤ ∑ b' : Ω, S.coupling a b' x y :=
    Finset.single_le_sum (fun b' _ => S.nonneg a b' x y) (Finset.mem_univ b)
  rw [S.marginal_left, h0] at hle
  exact le_antisymm hle (S.nonneg a b x y)

theorem coupling_eq_zero_of_kernel_right_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (a b x y : Ω) (h0 : S.kernel b y = 0) :
    S.coupling a b x y = 0 := by
  have hle : S.coupling a b x y ≤ ∑ a' : Ω, S.coupling a' b x y :=
    Finset.single_le_sum (fun a' _ => S.nonneg a' b x y) (Finset.mem_univ a)
  rw [S.marginal_right, h0] at hle
  exact le_antisymm hle (S.nonneg a b x y)

theorem kernel_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (a x : Ω) :
    0 ≤ S.kernel a x := by
  rw [← S.marginal_left a x x]
  exact Finset.sum_nonneg (fun b _ => S.nonneg a b x x)

theorem kernel_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (a x : Ω) :
    S.kernel a x ≤ 1 := by
  rw [← S.stochastic x]
  exact Finset.single_le_sum (fun a' _ => kernel_nonneg S a' x) (Finset.mem_univ a)

/-- Unconditional scaled cross-state Gram identity for `idealVector`: holds for all
`a, b, x, y : Fin n`, including when `S.kernel a x = 0` or `S.kernel b y = 0`. -/
theorem compileTargets_scaled_ideal_cross_gram {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a b x y : Fin n) :
    (∑ j : Fin (2 ^ T.registerBits),
      (Real.sqrt (S.kernel a x) *
        idealVector T.compression (P a x) (2 ^ T.registerBits) (finProdFinEquiv (a, x)) j) *
      (Real.sqrt (S.kernel b y) *
        idealVector T.compression (P b y) (2 ^ T.registerBits) (finProdFinEquiv (b, y)) j)) =
      S.coupling a b x y := by
  by_cases hax : S.kernel a x = 0
  · simp [hax, coupling_eq_zero_of_kernel_left_eq_zero S a b x y hax]
  · by_cases hby : S.kernel b y = 0
    · simp [hby, coupling_eq_zero_of_kernel_right_eq_zero S a b x y hby]
    · have hax_pos : 0 < S.kernel a x :=
        lt_of_le_of_ne (kernel_nonneg S a x) (Ne.symm hax)
      have hby_pos : 0 < S.kernel b y :=
        lt_of_le_of_ne (kernel_nonneg S b y) (Ne.symm hby)
      have hsqrt_ne : Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y) ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hax_pos))
          (ne_of_gt (Real.sqrt_pos.mpr hby_pos))
      have hfactor :
          (∑ j : Fin (2 ^ T.registerBits),
            (Real.sqrt (S.kernel a x) *
              idealVector T.compression (P a x) (2 ^ T.registerBits)
                (finProdFinEquiv (a, x)) j) *
            (Real.sqrt (S.kernel b y) *
              idealVector T.compression (P b y) (2 ^ T.registerBits)
                (finProdFinEquiv (b, y)) j)) =
          (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y)) *
            (∑ j : Fin (2 ^ T.registerBits),
              idealVector T.compression (P a x) (2 ^ T.registerBits)
                (finProdFinEquiv (a, x)) j *
              idealVector T.compression (P b y) (2 ^ T.registerBits)
                (finProdFinEquiv (b, y)) j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hfactor, compileTargets_ideal_cross_gram S C P hC hP k T hT a b x y]
      exact mul_div_cancel₀ _ hsqrt_ne

/-- Ideal step Kraus operators built from `idealVector` of a compiled `RoundedTargets n` table `T`. -/
noncomputable def idealStepKraus {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (T : RoundedTargets n)
    (j : Fin (2 ^ T.registerBits)) : Matrix (Fin n) (Fin n) ℂ :=
  fun x a =>
    (sourceAmplitude π x / sourceAmplitude π a) *
      ((Real.sqrt (S.kernel a x) *
        idealVector T.compression (P a x) (2 ^ T.registerBits)
          (finProdFinEquiv (a, x)) j : ℝ) : ℂ)

/-- Compiled step Kraus operators built from the rational Householder products `emittedProduct`
of `dirsOf : Fin n → CheckedCompletion (2 ^ r)`. -/
noncomputable def compiledStepKraus {n r : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (j : Fin (2 ^ r)) : Matrix (Fin n) (Fin n) ℂ :=
  fun x a =>
    (sourceAmplitude π x / sourceAmplitude π a) *
      ((Real.sqrt (S.kernel a x) *
        emittedProduct (dirsOf x).block.directions
          (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
          ⟨a.val, a.isLt.trans_le hn_r⟩ : ℝ) : ℂ)

/-- Step Kraus operators extracted directly from the diagonal sector blocks
`sharedSectorBlock s r q x.val x.val M` of a shared-register operator `M`. -/
noncomputable def sharedBankStepKraus {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (s r q : ℕ) (hn_r : n ≤ 2 ^ r)
    (M : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)
    (j : Fin (2 ^ r)) : Matrix (Fin n) (Fin n) ℂ :=
  fun x a =>
    (sourceAmplitude π x / sourceAmplitude π a) *
      (Real.sqrt (S.kernel a x) : ℂ) *
      sharedSectorBlock s r q x.val x.val M j ⟨a.val, a.isLt.trans_le hn_r⟩

/-- Quantum channel map `A ↦ ∑ j : Fin (2 ^ r), K j * A * (K j)ᴴ` induced by a `2 ^ r`-indexed
Kraus family `K`. -/
noncomputable def stepKrausChannel {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j : Fin (2 ^ r), K j * A * (K j)ᴴ

/-- Evaluating `sharedBankStepKraus` on the full-space ideal bank unitary
`allStatesBankIdealMatrix s r q dirsOf` yields `compiledStepKraus` identically. -/
theorem sharedBankStepKraus_allStatesBankIdealMatrix_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (hn_s : n ≤ 2 ^ s) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (j : Fin (2 ^ r)) :
    sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf) j =
      compiledStepKraus S π hn_r dirsOf j := by
  ext x a
  let o : Fin (2 ^ s) := ⟨x.val, x.isLt.trans_le hn_s⟩
  have hblk := sharedSectorBlock_allStatesBankIdealMatrix_selected hs hn_s dirsOf hdirs o x.isLt
  have hentry := congrArg (fun B => B j ⟨a.val, a.isLt.trans_le hn_r⟩) hblk
  dsimp only [o] at hentry
  simp only [sharedBankStepKraus, compiledStepKraus, hentry, Matrix.map_apply,
    Complex.ofReal_mul]
  ring

/-- The Kraus channel `stepKrausChannel (idealStepKraus S π P T)` equals `weightedLift S π`
identically on all `n × n` complex matrices `A`. -/
theorem stepKrausChannel_idealStepKraus_eq_weightedLift {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A := by
  ext x y
  simp only [stepKrausChannel, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hswap :
      (∑ j : Fin (2 ^ T.registerBits),
        ∑ b : Fin n, (∑ a : Fin n, idealStepKraus S π P T j x a * A a b) *
          star (idealStepKraus S π P T j y b)) =
      ∑ a : Fin n, ∑ b : Fin n,
        (∑ j : Fin (2 ^ T.registerBits),
          idealStepKraus S π P T j x a * star (idealStepKraus S π P T j y b)) * A a b := by
    calc (∑ j : Fin (2 ^ T.registerBits),
            ∑ b : Fin n, (∑ a : Fin n, idealStepKraus S π P T j x a * A a b) *
              star (idealStepKraus S π P T j y b))
        = ∑ j : Fin (2 ^ T.registerBits), ∑ a : Fin n, ∑ b : Fin n,
            (idealStepKraus S π P T j x a * star (idealStepKraus S π P T j y b)) * A a b := by
          apply Finset.sum_congr rfl
          intro j _
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ = ∑ a : Fin n, ∑ j : Fin (2 ^ T.registerBits), ∑ b : Fin n,
            (idealStepKraus S π P T j x a * star (idealStepKraus S π P T j y b)) * A a b :=
          Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n,
            (∑ j : Fin (2 ^ T.registerBits),
              idealStepKraus S π P T j x a * star (idealStepKraus S π P T j y b)) * A a b := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_mul]
  rw [hswap]
  simp only [weightedLift]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hsum_j :
      (∑ j : Fin (2 ^ T.registerBits),
        idealStepKraus S π P T j x a * star (idealStepKraus S π P T j y b)) =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) := by
    rw [← compileTargets_scaled_ideal_cross_gram S C P hC hP k T hT a b x y,
      Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [idealStepKraus, star_mul', star_div₀, sourceAmplitude_star,
      RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hsum_j]

/-- Unconditional scaled cross-Gram approximation for compiled checked blocks:
holds for all `a, b, x, y : Fin n` (including when `S.kernel a x = 0` or `S.kernel b y = 0`),
with error at most `1 / (2 : ℝ) ^ (k + 2)`. -/
theorem compileCheckedBlock_scaled_cross_gram_approx {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (hn_r : n ≤ 2 ^ T.registerBits)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (a b x y : Fin n) :
    |(∑ j : Fin (2 ^ T.registerBits),
        (Real.sqrt (S.kernel a x) *
          emittedProduct (checked x).block.directions
            (1 : Matrix (Fin (2 ^ T.registerBits)) (Fin (2 ^ T.registerBits)) ℝ) j
            ⟨a.val, a.isLt.trans_le hn_r⟩) *
        (Real.sqrt (S.kernel b y) *
          emittedProduct (checked y).block.directions
            (1 : Matrix (Fin (2 ^ T.registerBits)) (Fin (2 ^ T.registerBits)) ℝ) j
            ⟨b.val, b.isLt.trans_le hn_r⟩)) -
      S.coupling a b x y| ≤ 1 / (2 : ℝ) ^ (k + 2) := by
  by_cases hax : S.kernel a x = 0
  · simp only [hax, Real.sqrt_zero, zero_mul, Finset.sum_const_zero,
      coupling_eq_zero_of_kernel_left_eq_zero S a b x y hax, sub_self, abs_zero]
    positivity
  · by_cases hby : S.kernel b y = 0
    · simp only [hby, Real.sqrt_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        coupling_eq_zero_of_kernel_right_eq_zero S a b x y hby, sub_self, abs_zero]
      positivity
    · have hax_pos : 0 < S.kernel a x :=
        lt_of_le_of_ne (kernel_nonneg S a x) (Ne.symm hax)
      have hby_pos : 0 < S.kernel b y :=
        lt_of_le_of_ne (kernel_nonneg S b y) (Ne.symm hby)
      have hPax : 0 < P a x := by
        rw [← Rat.cast_pos (K := ℝ), hP a x]
        exact hax_pos
      have hPby : 0 < P b y := by
        rw [← Rat.cast_pos (K := ℝ), hP b y]
        exact hby_pos
      let aD : Fin (2 ^ T.registerBits) := ⟨a.val, a.isLt.trans_le hn_r⟩
      let bD : Fin (2 ^ T.registerBits) := ⟨b.val, b.isLt.trans_le hn_r⟩
      have happrox := compileCheckedBlock_cross_gram_approx S C P hC hP k T hT
        x y a b hPax hPby aD bD rfl rfl (checked x) (checked y) (hchk x) (hchk y)
      have hunscaled :
          |(∑ j : Fin (2 ^ T.registerBits),
              emittedProduct (checked x).block.directions 1 j aD *
                emittedProduct (checked y).block.directions 1 j bD) -
            S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
          1 / (2 : ℝ) ^ (k + 2) :=
        happrox.1.trans happrox.2
      have hsqrt_pos : 0 < Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y) :=
        mul_pos (Real.sqrt_pos.mpr hax_pos) (Real.sqrt_pos.mpr hby_pos)
      have hsqrt_le_one : Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y) ≤ 1 := by
        have h1 : Real.sqrt (S.kernel a x) ≤ 1 :=
          Real.sqrt_le_one.mpr (kernel_le_one S a x)
        have h2 : Real.sqrt (S.kernel b y) ≤ 1 :=
          Real.sqrt_le_one.mpr (kernel_le_one S b y)
        nlinarith [Real.sqrt_nonneg (S.kernel a x), Real.sqrt_nonneg (S.kernel b y)]
      have hrew :
          (∑ j : Fin (2 ^ T.registerBits),
            (Real.sqrt (S.kernel a x) *
              emittedProduct (checked x).block.directions 1 j aD) *
            (Real.sqrt (S.kernel b y) *
              emittedProduct (checked y).block.directions 1 j bD)) -
          S.coupling a b x y =
          (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y)) *
            ((∑ j : Fin (2 ^ T.registerBits),
              emittedProduct (checked x).block.directions 1 j aD *
                emittedProduct (checked y).block.directions 1 j bD) -
              S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))) := by
        rw [mul_sub, Finset.mul_sum, mul_div_cancel₀ _ (ne_of_gt hsqrt_pos)]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hrew, abs_mul, abs_of_pos hsqrt_pos]
      calc (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y)) *
              |(∑ j : Fin (2 ^ T.registerBits),
                  emittedProduct (checked x).block.directions 1 j aD *
                    emittedProduct (checked y).block.directions 1 j bD) -
                S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))|
          ≤ 1 * (1 / (2 : ℝ) ^ (k + 2)) :=
            mul_le_mul hsqrt_le_one hunscaled (abs_nonneg _) (by norm_num)
        _ = 1 / (2 : ℝ) ^ (k + 2) := one_mul _

/-- Complete step-channel bridge endpoint from the full-space shared rational bank to
`weightedLift S π`:
1. `stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A` for all `A`;
2. `sharedBankStepKraus` evaluated on `allStatesBankIdealMatrix s r q checked` equals
   `compiledStepKraus S π hn_r checked`;
3. For every pair of outer sectors `o' o : Fin (2 ^ s)`, the reference-tensored L2 operator-norm
   error between the executed and ideal `sharedSectorBlock s r q o'.val o.val` is at most
   `1 / (2 : ℝ) ^ (k + 2)`;
4. Across all `a, b, x, y : Fin n` (unconditionally), the scaled `emittedProduct` cross-Gram
   sum approximates `S.coupling a b x y` within `1 / (2 : ℝ) ^ (k + 2)`. -/
theorem sharedRationalStepChannel_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) :
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    (∀ A : Matrix (Fin n) (Fin n) ℂ,
      stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A) ∧
    (∀ j : Fin (2 ^ r),
      sharedBankStepKraus S π s r q hn_r U j = compiledStepKraus S π hn_r checked j) ∧
    (∀ o' o : Fin (2 ^ s),
      ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        1 / (2 : ℝ) ^ (k + 2)) ∧
    (∀ a b x y : Fin n,
      |(∑ j : Fin (2 ^ r),
          (Real.sqrt (S.kernel a x) *
            emittedProduct (checked x).block.directions
              (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
              ⟨a.val, a.isLt.trans_le hn_r⟩) *
          (Real.sqrt (S.kernel b y) *
            emittedProduct (checked y).block.directions
              (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
              ⟨b.val, b.isLt.trans_le hn_r⟩)) -
        S.coupling a b x y| ≤ 1 / (2 : ℝ) ^ (k + 2)) := by
  dsimp only
  have hn_r : n ≤ 2 ^ T.registerBits := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
  have hdirs (x : Fin n) :
      ∀ d ∈ (checked x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ T.registerBits), (d.get j) ^ 2 := by
    obtain ⟨cx, hcx, _, _, _, _, _, _, hsafe, _, _⟩ :=
      compileCheckedBlock_endpoint S C P hC hP k T hT x
    have heq : checked x = cx := Option.some.inj ((hchk x).symm.trans hcx)
    subst heq
    exact hsafe
  have hfull := allStatesCompiledBank_endpoint (R := R) S C P hC hP k T hT s q hq hs hn_s
    checked hchk
  dsimp only at hfull
  rcases hfull with ⟨_, _, _, _, _, herr_fresh, _, _, _⟩
  refine ⟨fun A => stepKrausChannel_idealStepKraus_eq_weightedLift S π C P hC hP k T hT A,
    fun j => sharedBankStepKraus_allStatesBankIdealMatrix_eq S π hs hn_s hn_r checked hdirs j,
    fun o' o =>
      (sharedSectorBlock_error_le_freshColumns_error s T.registerBits q o' o _ _).trans herr_fresh,
    fun a b x y =>
      compileCheckedBlock_scaled_cross_gram_approx S C P hC hP k T hT hn_r checked hchk a b x y⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  sharedSectorFreshBasis
  sharedSectorFreshEmbed
  sharedSectorFreshEmbed_eq_ket
  sharedFreshColumns_mul_sharedSectorFreshEmbed
  sharedSectorFreshEmbed_isometry
  sharedSectorBlock
  sharedSectorBlock_sub
  sharedSectorBlock_apply
  sharedSectorSystemFrame_error_le_freshColumns_error
  sharedSectorBlock_error_le_freshColumns_error
  sharedSectorBlock_allStatesBankIdealMatrix_selected
  sharedSectorBlock_allStatesBankIdealMatrix_unselected
  sharedSectorBlock_allStatesBankIdealMatrix_of_ne
  coupling_eq_zero_of_kernel_left_eq_zero
  coupling_eq_zero_of_kernel_right_eq_zero
  kernel_nonneg
  kernel_le_one
  compileTargets_scaled_ideal_cross_gram
  idealStepKraus
  compiledStepKraus
  sharedBankStepKraus
  stepKrausChannel
  sharedBankStepKraus_allStatesBankIdealMatrix_eq
  stepKrausChannel_idealStepKraus_eq_weightedLift
  compileCheckedBlock_scaled_cross_gram_approx
  sharedRationalStepChannel_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  sharedSectorFreshBasis
  sharedSectorFreshEmbed
  sharedSectorFreshEmbed_eq_ket
  sharedFreshColumns_mul_sharedSectorFreshEmbed
  sharedSectorFreshEmbed_isometry
  sharedSectorBlock
  sharedSectorBlock_sub
  sharedSectorBlock_apply
  sharedSectorSystemFrame_error_le_freshColumns_error
  sharedSectorBlock_error_le_freshColumns_error
  sharedSectorBlock_allStatesBankIdealMatrix_selected
  sharedSectorBlock_allStatesBankIdealMatrix_unselected
  sharedSectorBlock_allStatesBankIdealMatrix_of_ne
  coupling_eq_zero_of_kernel_left_eq_zero
  coupling_eq_zero_of_kernel_right_eq_zero
  kernel_nonneg
  kernel_le_one
  compileTargets_scaled_ideal_cross_gram
  idealStepKraus
  compiledStepKraus
  sharedBankStepKraus
  stepKrausChannel
  sharedBankStepKraus_allStatesBankIdealMatrix_eq
  stepKrausChannel_idealStepKraus_eq_weightedLift
  compileCheckedBlock_scaled_cross_gram_approx
  sharedRationalStepChannel_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  sharedSectorFreshBasis
  sharedSectorFreshEmbed
  sharedSectorFreshEmbed_eq_ket
  sharedFreshColumns_mul_sharedSectorFreshEmbed
  sharedSectorFreshEmbed_isometry
  sharedSectorBlock
  sharedSectorBlock_sub
  sharedSectorBlock_apply
  sharedSectorSystemFrame_error_le_freshColumns_error
  sharedSectorBlock_error_le_freshColumns_error
  sharedSectorBlock_allStatesBankIdealMatrix_selected
  sharedSectorBlock_allStatesBankIdealMatrix_unselected
  sharedSectorBlock_allStatesBankIdealMatrix_of_ne
  coupling_eq_zero_of_kernel_left_eq_zero
  coupling_eq_zero_of_kernel_right_eq_zero
  kernel_nonneg
  kernel_le_one
  compileTargets_scaled_ideal_cross_gram
  idealStepKraus
  compiledStepKraus
  sharedBankStepKraus
  stepKrausChannel
  sharedBankStepKraus_allStatesBankIdealMatrix_eq
  stepKrausChannel_idealStepKraus_eq_weightedLift
  compileCheckedBlock_scaled_cross_gram_approx
  sharedRationalStepChannel_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
