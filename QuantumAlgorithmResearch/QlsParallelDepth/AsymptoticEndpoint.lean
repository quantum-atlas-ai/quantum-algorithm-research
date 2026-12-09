module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointPoint
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointLower
import Mathlib.Data.Nat.Log

/-!

A concrete high-precision sequence for the external permutation-chain
bound. All probability and parameter comparisons here are internal.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.AsymptoticEndpoint

open EndpointOracle EndpointLower ChargedOracle

local instance {p s : ℕ} {A W : Type} [DecidableEq A] [DecidableEq W] :
    DecidableEq (Original p s A W) :=
  inferInstanceAs (DecidableEq ((Fin p → A × BitVec s) × W))

/-- Damping strength is the largest power of two below the scale. -/
def dampingBits (a : ℕ) : ℕ := Nat.log 2 a

/-- Number of identity-tail clock layers. -/
def tail (a : ℕ) : ℕ := 2 ^ dampingBits a

/-- Number of unknown permutation layers. -/
def chain (a : ℕ) : ℕ := tail a * a

/-- Binary width of the permutation address. -/
def addressBits (a : ℕ) : ℕ := 64 * a

/-- Dimension of the two-sector history. -/
def dimension (a : ℕ) : ℕ := 2 * (chain a + tail a) * 2 ^ addressBits a

/-- Parallel query width permitted for the actual dimension. -/
def width (a : ℕ) : ℕ := (Nat.clog 2 (dimension a)) ^ 2

private theorem scale_lt_pow (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
      rw [pow_succ]
      have h := Nat.two_pow_pos a
      omega

/-- The size, condition parameter, and chain length have the required orders. -/
theorem scales (a : ℕ) (ha : 2 ≤ a) :
    tail a ≤ a ∧ a < 2 * tail a ∧
      a ^ 2 < 2 * chain a ∧ chain a ≤ a ^ 2 ∧
      64 * a ≤ Nat.clog 2 (dimension a) ∧ Nat.clog 2 (dimension a) ≤ 128 * a := by
  have ht : tail a ≤ a := Nat.pow_log_le_self 2 (by omega)
  have ht' : a < 2 * tail a := by
    simpa only [tail, dampingBits, Nat.pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) a
  have htail : 0 < tail a := Nat.two_pow_pos _
  have ha' : 0 < a := by omega
  have hchain : a ^ 2 < 2 * chain a := by
    unfold chain
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right ht' ha'
  have hp : a ≤ 2 ^ a := scale_lt_pow a
  have htwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a)
  have hd₁ : 2 ^ addressBits a ≤ dimension a := by
    unfold dimension
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hd₂ : dimension a ≤ 2 ^ (128 * a) := by
    have hc : chain a + tail a ≤ a * (a + 1) := by
      unfold chain
      rw [Nat.mul_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right a ht) ht
    have hs : a + 1 ≤ 2 ^ a * 2 := by have hh := Nat.two_pow_pos a; omega
    calc
      _ ≤ 2 * (a * (a + 1)) * 2 ^ addressBits a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ ≤ 2 ^ a * (2 ^ a * (2 ^ a * 2 ^ a)) * 2 ^ addressBits a := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul htwo (Nat.mul_le_mul hp (hs.trans (Nat.mul_le_mul_left _ htwo)))
      _ = 2 ^ (a + (a + (a + a)) + addressBits a) := by simp only [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold addressBits; omega)
  refine ⟨ht, ht', hchain, ?_, ?_, ?_⟩
  · rw [chain, pow_two]
    exact Nat.mul_le_mul_right _ ht
  · have h := hd₁.trans (Nat.le_pow_clog (by decide : 1 < 2) (dimension a))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hd₂

/-- The source-theorem constant and first valid scale are the only
external numerical information used. The family has a quadratic
chain and parallel width in its address length. -/
def ChiaOnFamily (C : ℝ) (first : ℕ) : Prop :=
  ∀ a : ℕ, first ≤ a →
    ChiaEndpointBound (chain a) (addressBits a) (width a)
      (C * (chain a : ℝ) * Real.sqrt ((width a : ℝ) / 2 ^ addressBits a))

/-- The asymptotic comparison has an explicit finite cutoff for the
constant in Chia et al.'s bound and for the target precision. -/
theorem numeric_gap (C : ℝ) (hC : 0 ≤ C) (a precision : ℕ) (ha : 16 ≤ a)
    (hconst : 2048 * C ≤ (2 : ℝ) ^ (21 * a)) (hprec : a ^ 2 ≤ precision) :
    let ε := ((2 : ℝ) ^ precision)⁻¹
    let S := (1 - Real.exp (-2)) * Real.exp (-(16 * (a : ℝ)) / 4) - 2 * ε
    0 ≤ S ∧ C * (chain a : ℝ) * Real.sqrt ((width a : ℝ) / 2 ^ addressBits a) < (2 / 3 : ℝ) * S := by
  let R : ℝ := ((2 : ℝ) ^ (8 * a))⁻¹
  have hR : 0 < R := by positivity
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have ht : R ≤ Real.exp (-(16 * (a : ℝ)) / 4) := by
    unfold R
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a)
    linarith
  have hc : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2) := by
    have h := Real.add_one_le_exp (2 : ℝ)
    have hh : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith
    linarith
  have he : ((2 : ℝ) ^ precision)⁻¹ ≤ R / 16 := by
    have hk : 8 * a + 4 ≤ precision := by
      have hl := Nat.mul_le_mul_right a ha
      rw [pow_two] at hprec
      omega
    have hb : (2 : ℝ) ^ (8 * a + 4) ≤ 2 ^ precision := pow_le_pow_right₀ (by norm_num) hk
    have hi := inv_anti₀ (by positivity) hb
    simpa only [pow_add, mul_inv, div_eq_mul_inv, show (2 : ℝ) ^ 4 = 16 by norm_num] using hi
  have hw : Real.sqrt ((width a : ℝ) / 2 ^ addressBits a) ≤
      (128 * (a : ℝ)) / (2 : ℝ) ^ (32 * a) := by
    have hk : ((Nat.clog 2 (dimension a) : ℕ) : ℝ) ≤ 128 * (a : ℝ) := by
      exact_mod_cast (scales a (by omega)).2.2.2.2.2
    rw [width, addressBits, Nat.cast_pow, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hd : Real.sqrt ((2 : ℝ) ^ (64 * a)) = (2 : ℝ) ^ (32 * a) := by
      rw [show 64 * a = 32 * a * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
    rw [hd]
    exact div_le_div_of_nonneg_right hk (by positivity)
  have hq : (chain a : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast (scales a (by omega)).2.2.2.1
  have hu : C * (chain a : ℝ) * Real.sqrt ((width a : ℝ) / 2 ^ addressBits a) ≤ R / 16 := by
    calc
      _ ≤ (C * (a : ℝ) ^ 2) * (128 * (a : ℝ) / (2 : ℝ) ^ (32 * a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq hC) hw (Real.sqrt_nonneg _) (by positivity)
      _ = 128 * C * (a : ℝ) ^ 3 / (2 : ℝ) ^ (32 * a) := by ring
      _ ≤ 128 * C * (2 : ℝ) ^ (3 * a) / (2 : ℝ) ^ (32 * a) := by
        have hn : (a : ℝ) ≤ 2 ^ a := by exact_mod_cast scale_lt_pow a
        rw [Nat.mul_comm 3 a, pow_mul (2 : ℝ) a 3]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg a) hn _) (by positivity)) (by positivity)
      _ ≤ R / 16 := by
        have hp : 128 * C ≤ (2 : ℝ) ^ (21 * a) / 16 := by linarith
        apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2 : ℝ) ^ (3 * a))) (by positivity)).trans
        apply le_of_eq
        have hpow : (2 : ℝ) ^ (32 * a) = 2 ^ (21 * a) * 2 ^ (3 * a) * 2 ^ (8 * a) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [hpow]
        unfold R
        field_simp
  have hl := mul_le_mul hc ht hR.le (by linarith : 0 ≤ 1 - Real.exp (-2))
  dsimp only
  constructor <;> linarith

/-- Beyond a finite cutoff, the Chia source bound is below the
instance-wise guaranteed hit probability of the charged solver. -/
theorem eventual_numeric_gap (C : ℝ) (hC : 0 ≤ C) (first : ℕ) :
    ∃ cutoff : ℕ, first ≤ cutoff ∧ 16 ≤ cutoff ∧
      ∀ a ≥ cutoff, ∀ precision ≥ a ^ 2,
        let ε := ((2 : ℝ) ^ precision)⁻¹
        let S := (1 - Real.exp (-2)) * Real.exp (-(16 * (a : ℝ)) / 4) - 2 * ε
        0 ≤ S ∧ C * (chain a : ℝ) * Real.sqrt ((width a : ℝ) / 2 ^ addressBits a) < (2 / 3 : ℝ) * S := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2048 * C)
  refine ⟨max (max first 16) N, by omega, by omega, ?_⟩
  intro a ha precision hp
  have hcast : (N : ℝ) ≤ a := by exact_mod_cast (show N ≤ a by omega)
  have ha' : (a : ℝ) ≤ 2 ^ a := by exact_mod_cast scale_lt_pow a
  exact numeric_gap C hC a precision (by omega)
    (hN.trans (hcast.trans (ha'.trans (pow_le_pow_right₀ (by norm_num) (by omega))))) hp

/-- The finite family has exactly the declared input dimension. -/
theorem dimension_card (a : ℕ) :
    Fintype.card (Index (chain a + tail a) (addressBits a)) = dimension a := by
  have h (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
    simpa using Fintype.card_congr (Equiv.ofBijective BitVec.toFin
      ⟨BitVec.toFin_injective, fun i => ⟨BitVec.ofFin i, rfl⟩⟩ : BitVec n ≃ Fin (2 ^ n))
  rw [EndpointSparse.hard_dimension, h, dimension, Nat.mul_assoc]

/-- A successful solve on the actual uniformly encoded hard family
needs quadratically many rounds in its dimension bit width. The
external bound is used at the actual query width and nowhere else. -/
theorem window_lower (C : ℝ) (hC : 0 ≤ C) (first : ℕ) (hSource : ChiaOnFamily C first) :
    ∃ cutoff : ℕ, ∀ a ≥ cutoff, ∀ precision ≥ a ^ 2,
      ∀ {W : Type} [Fintype W] [DecidableEq W]
        (c : Circuit (Original (width a)
          (EndpointReduction.answerWidth (chain a + tail a) (addressBits a) (dampingBits a))
          (Request (chain a + tail a) (addressBits a))
          (SolverWork (chain a) (dampingBits a) (addressBits a) W)))
        (ψ : QState (Original (width a)
          (EndpointReduction.answerWidth (chain a + tail a) (addressBits a) (dampingBits a))
          (Request (chain a + tail a) (addressBits a))
          (SolverWork (chain a) (dampingBits a) (addressBits a) W))),
        Normalized ψ → IsUnitaryCircuit c →
        (∀ π : Fin (chain a) → Equiv.Perm (BitVec (addressBits a)),
          let out := solverOutput π c ψ
          (2 / 3 : ℝ) ≤ (goodBranch out).trace.re ∧
            (conditional out - EndpointReadout.idealDensity (EndpointHistory.extend π) 0
              (1 - ((2 : ℝ) ^ dampingBits a)⁻¹)).traceNorm / 2 ≤ ((2 : ℝ) ^ precision)⁻¹) →
        (Nat.clog 2 (dimension a)) ^ 2 < 131072 * QueryCount c := by
  obtain ⟨cutoff, hfirst, hmin, hgap⟩ := eventual_numeric_gap C hC first
  refine ⟨cutoff, ?_⟩
  intro a ha precision hp W _ _ c ψ hψ hc hsolve
  obtain ⟨hpos, hsm⟩ := hgap a ha precision hp
  have ha₀ : 2 ≤ a := by omega
  have hbits : 0 < dampingBits a := Nat.log_pos (by decide) ha₀
  have hq : 0 < chain a := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have htime : (chain a : ℝ) ≤ (2 : ℝ) ^ dampingBits a * (16 * (a : ℝ)) / 16 := by
    unfold chain tail
    push_cast
    apply le_of_eq
    ring
  have hlow := matrix_depth_lower hq hbits (16 * (a : ℝ)) (((2 : ℝ) ^ precision)⁻¹)
    _ htime (hSource a (hfirst.trans ha)) hpos hsm c ψ hψ hc hsolve
  change (chain a - 1) / 2 < 2 * QueryCount c at hlow
  have hround : chain a ≤ 4 * QueryCount c := by omega
  have hquad : a ^ 2 < 8 * QueryCount c := by
    have h := (scales a ha₀).2.2.1
    omega
  calc
    _ ≤ (128 * a) ^ 2 := Nat.pow_le_pow_left (scales a ha₀).2.2.2.2.2 _
    _ = 16384 * a ^ 2 := by ring
    _ < _ := by omega

/-- The quadratic lower bound applies when the successful component is
present in the solver's output distribution, even without a readable
success flag. The decoder simply measures the output register. -/
theorem window_lower_unheralded (C : ℝ) (hC : 0 ≤ C) (first : ℕ) (hSource : ChiaOnFamily C first) :
    ∃ cutoff : ℕ, ∀ a ≥ cutoff, ∀ precision ≥ a ^ 2,
      ∀ {W : Type} [Fintype W] [DecidableEq W]
        (c : Circuit (Original (width a)
          (EndpointReduction.answerWidth (chain a + tail a) (addressBits a) (dampingBits a))
          (Request (chain a + tail a) (addressBits a))
          (SolverWork (chain a) (dampingBits a) (addressBits a) W)))
        (ψ : QState (Original (width a)
          (EndpointReduction.answerWidth (chain a + tail a) (addressBits a) (dampingBits a))
          (Request (chain a + tail a) (addressBits a))
          (SolverWork (chain a) (dampingBits a) (addressBits a) W))),
        Normalized ψ → IsUnitaryCircuit c →
        (∀ π : Fin (chain a) → Equiv.Perm (BitVec (addressBits a)),
          ∃ (s : ℝ) (σ residual : Matrix (Index (chain a + tail a) (addressBits a))
              (Index (chain a + tail a) (addressBits a)) ℂ),
            (2 / 3 : ℝ) ≤ s ∧ wholeOutput (solverOutput π c ψ) = s • σ + residual ∧
              residual.PosSemidef ∧
              (σ - EndpointReadout.idealDensity (EndpointHistory.extend π) 0
                (1 - ((2 : ℝ) ^ dampingBits a)⁻¹)).traceNorm / 2 ≤ ((2 : ℝ) ^ precision)⁻¹) →
        (Nat.clog 2 (dimension a)) ^ 2 < 131072 * QueryCount c := by
  obtain ⟨cutoff, hfirst, hmin, hgap⟩ := eventual_numeric_gap C hC first
  refine ⟨cutoff, ?_⟩
  intro a ha precision hp W _ _ c ψ hψ hc hsolve
  obtain ⟨hpos, hsm⟩ := hgap a ha precision hp
  have ha₀ : 2 ≤ a := by omega
  have hq : 0 < chain a := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have htime : (chain a : ℝ) ≤ (2 : ℝ) ^ dampingBits a * (16 * (a : ℝ)) / 16 := by
    unfold chain tail
    push_cast
    apply le_of_eq
    ring
  have hK : 2 ≤ tail a := by
    have h := Nat.log_pos (by decide : 1 < 2) ha₀
    exact (show (2 : ℕ) ^ 1 ≤ 2 ^ dampingBits a from Nat.pow_le_pow_right (by decide) h)
  have hlow := depth_of_hit hq _ _ (hSource a (hfirst.trans ha)) hsm c ψ hψ hc
    (fun x => decode (chain a) true x.2.1) (fun π => by
      obtain ⟨s, σ, residual, hprob, heq, hresidual, hacc⟩ := hsolve π
      exact unheralded_hit hK (16 * (a : ℝ)) _ (by simpa only [tail, Nat.cast_pow, Nat.cast_ofNat] using htime)
        π (solverOutput π c ψ) s σ residual hprob heq hresidual
        (by simpa only [tail, Nat.cast_pow, Nat.cast_ofNat] using hacc) hpos)
  change (chain a - 1) / 2 < 2 * QueryCount c at hlow
  have hround : chain a ≤ 4 * QueryCount c := by omega
  have hquad : a ^ 2 < 8 * QueryCount c := by
    have h := (scales a ha₀).2.2.1
    omega
  calc
    _ ≤ (128 * a) ^ 2 := Nat.pow_le_pow_left (scales a ha₀).2.2.2.2.2 _
    _ = 16384 * a ^ 2 := by ring
    _ < _ := by omega

/-- The chosen inverse-norm promise has logarithmic scale, the
unpacked value width is linear in the dimension's bit count, and
the requested precision can be quadratic in that same count. -/
theorem input_window (a : ℕ) (ha : 2 ≤ a) :
    let n := Nat.clog 2 (dimension a)
    let κ := 2 * tail a
    let valueBits := dampingBits a + 2
    let precision := a ^ 2
    n ≤ 128 * κ ∧ κ ≤ n ∧ valueBits ≤ n ∧
      precision ≤ n ^ 2 ∧ n ^ 2 ≤ 16384 * precision := by
  obtain ⟨hK, hK', _, _, hn0, hn1⟩ := scales a ha
  have hlog : dampingBits a ≤ a := Nat.log_le_self _ _
  dsimp only
  refine ⟨?_, by omega, by omega, ?_, ?_⟩
  · omega
  · exact Nat.pow_le_pow_left (by omega) _
  · calc
      _ ≤ (128 * a) ^ 2 := Nat.pow_le_pow_left hn1 _
      _ = _ := by ring

end QuantumAlgorithmResearch.QlsParallelDepth.AsymptoticEndpoint
