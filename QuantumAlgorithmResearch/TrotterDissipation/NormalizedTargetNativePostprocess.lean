module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.NormalizedTargetPrecision
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Qatlib.Concepts.ChannelTheory.TwirlChannel
import Qatlib.Concepts.ReferenceError.DensityToRaw.ChannelTraceContraction
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Native implementation of the traceless block channel

Signed pair measurements supply the off-diagonal term without
cyclic clock phases. Computational-basis jumps supply the remaining
diagonal term. The original flag is retained during postprocessing.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- The cyclic reflection table visits every ordered partner once
per input coordinate. -/
public theorem sum_reflection_rounds {G : Type} [Fintype G] [AddCommGroup G]
    {A : Type} [AddCommMonoid A] (f : G → G → A) :
    (∑ r : G, ∑ i : G, f i (r - i)) = ∑ i : G, ∑ j : G, f i j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Fintype.sum_equiv (Equiv.addRight (-i)) _ _ (fun r => by simp [sub_eq_add_neg])

/-- A two-coordinate projective outcome with a signed correction.
The diagonal pair is the zero operator. -/
@[expose] public def signedNativePair {d : ℕ} (i j : Fin d) : Operator d :=
  Matrix.diagonal (fun a => (if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0))

/-- Measure one basis coordinate and move it to a different one. -/
@[expose] public def nativeBasisJump {d : ℕ} (i j : Fin d) : Operator d :=
  Matrix.single j i (if i = j then 0 else 1)

private theorem signed_pair_coefficient_sum {d : ℕ} (a b : Fin d) :
    (∑ i : Fin d, ∑ j : Fin d,
      ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
      ((if i = b then (1 : ℂ) else 0) - (if j = b then 1 else 0))) =
        2 * ((d : ℂ) * (if a = b then 1 else 0) - 1) := by
  let u := fun i : Fin d => if i = a then (1 : ℂ) else 0
  let v := fun i : Fin d => if i = b then (1 : ℂ) else 0
  let h : ℂ := if a = b then 1 else 0
  have hu : (∑ i, u i) = 1 := by simp [u]
  have hv : (∑ i, v i) = 1 := by simp [v]
  have huv : (∑ i : Fin d, u i * v i) = h := by
    classical
    by_cases hab : a = b
    · subst b
      simp [u, v, h]
    · have hz (i : Fin d) : u i * v i = 0 := by
        by_cases hi : i = a <;> simp [u, v, hi, hab]
      simp [hz, h, hab]
  change (∑ i : Fin d, ∑ j : Fin d, (u i - u j) * (v i - v j)) = _
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d,
        (u i * v i - u i * v j - u j * v i + u j * v j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin d, ((d : ℂ) * (u i * v i) - u i - v i + h) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hu, hv, huv, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hu, hv, huv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (d : ℂ) * h - 1 - 1 + (d : ℂ) * h = 2 * ((d : ℂ) * h - 1)
      ring

/-- Ordered signed pairs reproduce the traceless diagonal sector.
Each physical pair appears in both orientations. -/
public theorem signed_native_pair_sum {d : ℕ} (X : Operator d) :
    (∑ i : Fin d, ∑ j : Fin d, conjBranch (signedNativePair i j) X) =
      (2 : ℂ) • ((d : ℂ) • Matrix.diagonal (fun a => X a a) - X) := by
  apply Matrix.ext
  intro a b
  have h (i j : Fin d) : conjBranch (signedNativePair i j) X a b =
      (((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
        ((if i = b then (1 : ℂ) else 0) - (if j = b then 1 else 0))) * X a b := by
    simp only [signedNativePair, conjBranch_apply, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, star_sub,
      apply_ite star, star_one, star_zero]
    ring
  simp only [Matrix.sum_apply, h, ← Finset.sum_mul, signed_pair_coefficient_sum,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp only [if_true, mul_one]
    ring
  · simp only [if_neg hab, mul_zero]
    ring

/-- The actual cyclic rounds realize the ordered signed-pair sum.
A two-element outcome is counted twice and a singleton contributes zero. -/
public theorem native_reflection_round_pair_sum {d : ℕ} [NeZero d] (X : Operator d) :
    (∑ r : Fin d, ∑ i : Fin d, conjBranch (signedNativePair i (r - i)) X) =
      (2 : ℂ) • ((d : ℂ) • Matrix.diagonal (fun i => X i i) - X) := by
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, conjBranch (signedNativePair i j) X :=
      sum_reflection_rounds (fun i j : Fin d => conjBranch (signedNativePair i j) X)
    _ = _ := signed_native_pair_sum X

/-- Basis jumps make up the off-diagonal matrix-unit sector, interpreted
as a classical move of the diagonal populations. -/
public theorem native_basis_jump_sum {d : ℕ} (X : Operator d) :
    (∑ j : Fin d, ∑ i : Fin d, conjBranch (nativeBasisJump i j) X) =
      (Matrix.trace X) • (1 : Operator d) - Matrix.diagonal (fun a => X a a) := by
  apply Matrix.ext
  intro a b
  have h (i j : Fin d) : conjBranch (nativeBasisJump i j) X a b =
      if j = a ∧ j = b ∧ i ≠ j then X i i else 0 := by
    by_cases hij : i = j <;>
      simp [nativeBasisJump, hij, conjBranch_apply, Matrix.conjTranspose_single,
        Matrix.single_mul_mul_single, Matrix.single_apply]
  simp only [Matrix.sum_apply, h, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp only [eq_self, true_and, Matrix.one_apply_eq, mul_one]
      have hz :
          (∑ i : Fin d, if i ≠ a then X i i else 0) = Matrix.trace X - X a a := by
        calc
          _ = ∑ i : Fin d, (X i i - if i = a then X i i else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = a <;> simp [hi]
          _ = _ := by simp [Matrix.trace, Finset.sum_sub_distrib]
      rw [hz, Matrix.diagonal_apply_eq]
    · intro j _ hj
      simp [hj]
    · simp
  · have hz (j i : Fin d) : ¬(j = a ∧ j = b ∧ i ≠ j) := by
      rintro ⟨hja, hjb, _⟩
      exact hab (hja.symm.trans hjb)
    simp [hz, hab, Matrix.one_apply, Matrix.diagonal_apply]

/-- The actual Kraus map of the native pair-and-jump postprocessor.
The factor one half compensates for ordered pair labels. -/
@[expose] public def nativeTracelessMap (d : ℕ) : Operator d →ₗ[ℂ] Operator d :=
  ((((d : ℝ) ^ 2 - 1)⁻¹ : ℝ) : ℂ) •
    (((1 / 2 : ℝ) : ℂ) • (∑ i : Fin d, ∑ j : Fin d, conjBranch (signedNativePair i j)) +
      ((d : ℝ) : ℂ) • (∑ j : Fin d, ∑ i : Fin d, conjBranch (nativeBasisJump i j)))

/-- The native pair-and-jump map has the full traceless Weyl-average
formula on arbitrary complex input matrices. -/
public theorem native_traceless_apply {d : ℕ} (X : Operator d) :
    nativeTracelessMap d X =
      ((((d : ℝ) ^ 2 - 1)⁻¹ : ℝ) : ℂ) •
        (((d : ℂ) * Matrix.trace X) • (1 : Operator d) - X) := by
  simp only [nativeTracelessMap, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    signed_native_pair_sum, native_basis_jump_sum]
  apply Matrix.ext
  intro a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

private theorem traceless_den_positive {d : ℕ} (hd : 2 ≤ d) :
    0 < (d : ℝ) ^ 2 - 1 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [sq_nonneg ((d : ℝ) - 2)]

/-- The exact native postprocessor is a channel on the nontrivial
spectral block. -/
@[expose] public def nativeTracelessChannel (d : ℕ) (hd : 2 ≤ d) : QuantumChannel d d where
  map := nativeTracelessMap d
  completelyPositive := by
    apply completelyPositive_real_smul _ (inv_nonneg.mpr (traceless_den_positive hd).le)
    apply CompletelyPositive.add
    · apply completelyPositive_real_smul _ (by norm_num)
      exact CompletelyPositive.sum (fun i _ => CompletelyPositive.sum
        (fun j _ => completelyPositive_conjBranch (signedNativePair i j)))
    · exact completelyPositive_real_smul
        (CompletelyPositive.sum (fun j _ => CompletelyPositive.sum
          (fun i _ => completelyPositive_conjBranch (nativeBasisJump i j)))) (Nat.cast_nonneg d)
  tracePreserving := by
    intro X
    rw [native_traceless_apply, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    have hn : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
      exact_mod_cast (traceless_den_positive hd).ne'
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_one]
    field_simp [hn] <;> ring

/-- Insert the coordinates of a sector into their supplied ambient positions. -/
@[expose] public def nativeCoordinateEmbedding {d e : ℕ} (f : Fin e ↪ Fin d) :
    Matrix (Fin d) (Fin e) ℂ :=
  fun i j => if f j = i then 1 else 0

/-- Distinct supplied coordinates give an isometric embedding. -/
public theorem native_coordinate_embedding_isometry {d e : ℕ} (f : Fin e ↪ Fin d) :
    (nativeCoordinateEmbedding f)ᴴ * nativeCoordinateEmbedding f = 1 := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, nativeCoordinateEmbedding,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (f a)]
  · simp [Matrix.one_apply, f.injective.eq_iff, eq_comm]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem trace_conj_native {d e : ℕ} (E : Matrix (Fin e) (Fin d) ℂ)
    (X : Operator d) : Matrix.trace (conjBranch E X) = Matrix.trace ((Eᴴ * E) * X) := by
  rw [conjBranch_apply]
  exact Matrix.trace_mul_cycle E X Eᴴ

/-- Apply a supplied channel inside an embedded sector. The complementary
sector is projected and retained with its full mass. -/
@[expose] public def extendNativeSectorChannel {d e : ℕ}
    (E : Matrix (Fin d) (Fin e) ℂ) (hE : Eᴴ * E = 1) (T : QuantumChannel e e) :
    QuantumChannel d d where
  map :=
    (conjBranch E).comp (T.map.comp (conjBranch Eᴴ)) + conjBranch (1 - E * Eᴴ)
  completelyPositive :=
    ((completelyPositive_conjBranch E).comp
      (T.completelyPositive.comp (completelyPositive_conjBranch Eᴴ))).add
        (completelyPositive_conjBranch (1 - E * Eᴴ))
  tracePreserving := by
    intro X
    let P : Operator d := E * Eᴴ
    let Q : Operator d := 1 - P
    have hP : P * P = P := by
      dsimp [P]
      rw [Matrix.mul_assoc E Eᴴ (E * Eᴴ), ← Matrix.mul_assoc Eᴴ E Eᴴ, hE,
        Matrix.one_mul]
    have hPh : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
    have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hPh]
    have hQ : Q * Q = Q := by
      calc
        Q * Q = (1 - P) * 1 - (1 - P) * P := Matrix.mul_sub _ _ _
        _ = Q := by rw [Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, sub_zero]
    have htrace (Y : Operator e) : Matrix.trace (conjBranch E Y) = Matrix.trace Y := by
      rw [trace_conj_native, hE, Matrix.one_mul]
    change Matrix.trace (conjBranch E (T.map (conjBranch Eᴴ X)) + conjBranch Q X) =
      Matrix.trace X
    rw [Matrix.trace_add, htrace, T.tracePreserving, trace_conj_native,
      Matrix.conjTranspose_conjTranspose, trace_conj_native, hQh, hQ]
    change Matrix.trace (P * X) + Matrix.trace (Q * X) = Matrix.trace X
    have hPQ : P + Q = 1 := by simp [Q, add_sub_cancel]
    rw [← Matrix.trace_add, ← Matrix.add_mul, hPQ, Matrix.one_mul]

/-- Realize the signed-pair channel on a supplied embedded sector and
retain the complementary sector. -/
@[expose] public def embeddedNativeTracelessChannel {d e : ℕ}
    (E : Matrix (Fin d) (Fin e) ℂ) (hE : Eᴴ * E = 1) (he : 2 ≤ e) :
    QuantumChannel d d :=
  extendNativeSectorChannel E hE (nativeTracelessChannel e he)

/-- Apply a specified trace-preserving channel after each existing
flag, retaining that flag exactly. -/
@[expose] public def postprocessFlags {O : Type} [Fintype O] {d e k : ℕ}
    (I : Instrument O d e) (T : O → QuantumChannel e k) : Instrument O d k where
  branch o := (T o).map.comp (I.branch o)
  cp o := (T o).completelyPositive.comp (I.cp o)
  tni o := by
    intro A hA
    rw [LinearMap.comp_apply, (T o).tracePreserving (I.branch o A)]
    exact I.tni o hA
  total := by
    intro A
    calc
      _ = ∑ o : O, Matrix.trace (I.branch o A) := by
        rw [Matrix.trace_sum]
        apply Finset.sum_congr rfl
        intro o _
        exact (T o).tracePreserving _
      _ = Matrix.trace A := by
        rw [← Matrix.trace_sum]
        exact I.total A

/-- A common trace-preserving postprocessor on a flag preserves its raw
mass and contracts the trace-norm comparison on any joint reference. -/
public theorem postprocess_amplified_flag_comparison {d e k r : ℕ}
    (S M : Operator d →ₗ[ℂ] Operator e) (hS : CompletelyPositive S)
    (hM : CompletelyPositive M) (T : QuantumChannel e k)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    let A := ChannelAmplification S r X
    let B := ChannelAmplification M r Y
    let A' := ChannelAmplification (T.map.comp S) r X
    let B' := ChannelAmplification (T.map.comp M) r Y
    Matrix.trace A' = Matrix.trace A ∧ Matrix.trace B' = Matrix.trace B ∧
      Matrix.traceNorm (A' - B') ≤ Matrix.traceNorm (A - B) := by
  intro A B A' B'
  have hA' : A' = ChannelAmplification T.map r A := rfl
  have hB' : B' = ChannelAmplification T.map r B := rfl
  have hHerm : (A - B).IsHermitian :=
    (hS r X hX).isHermitian.sub (hM r Y hY).isHermitian
  rw [hA', hB']
  refine ⟨amplification_trace T.map T.tracePreserving r A,
    amplification_trace T.map T.tracePreserving r B, ?_⟩
  rw [← amplification_sub]
  exact channel_reference_hermitian_trace_contraction T hHerm

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
