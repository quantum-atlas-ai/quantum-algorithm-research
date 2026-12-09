module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointReduction
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!

A successful finite query circuit gives an endpoint guess by
measuring its answer flag, sector, clock and address. This module
transfers the average endpoint bound in Chia et al., CCC 2023,
Theorem 18, stated as an explicit external input.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointLower

open EndpointOracle EndpointHistory ChargedOracle

local instance {p w s : ℕ} {A K : Type} [DecidableEq A] [DecidableEq K] :
    DecidableEq (Fin p → Tape A K w s) := Fintype.decidablePiFintype

local instance {p s : ℕ} {A : Type} [DecidableEq A] :
    DecidableEq (Fin p → A × BitVec s) := Fintype.decidablePiFintype

/-- Read a guessed address only on a successful flag at a sufficiently
late lower-sector clock coordinate. -/
def decode {T aw : ℕ} (q : ℕ) (success : Bool) (j : Index T aw) : Option (BitVec aw) :=
  match j with
  | .inl _ => none
  | .inr (t, x) => if success ∧ q ≤ t.val then some x else none

/-- The probability of a fixed measured answer with no normalization
on a postselected branch. -/
noncomputable def hit {X : Type} [Fintype X] {aw : ℕ} (read : X → Option (BitVec aw))
    (a : BitVec aw) (ψ : QState X) : ℝ :=
  ∑ x, if read x = some a then BornProb ψ x else 0

/-- Partial trace of the successful flag sector over every caller lane
and the private workspace. -/
noncomputable def goodBranch {L W : Type} [Fintype L] [Fintype W] {T aw : ℕ}
    (ψ : QState (L × (Bool × Index T aw × W))) : Matrix (Index T aw) (Index T aw) ℂ :=
  Matrix.of fun i j => ∑ l : L, ∑ w : W, ψ (l, true, i, w) * star (ψ (l, true, j, w))

/-- The readout of the circuit equals the endpoint effect applied to
the actual unnormalized successful output. -/
theorem hit_goodBranch {L W : Type} [Fintype L] [Fintype W] {T aw : ℕ}
    (q : ℕ) (a : BitVec aw) (ψ : QState (L × (Bool × Index T aw × W))) :
    hit (fun x => decode q x.2.1 x.2.2.1) a ψ = EndpointReadout.mass q a (goodBranch ψ) := by
  rw [EndpointReadout.mass_diagonal]
  simp only [hit, Fintype.sum_prod_type, Fintype.sum_bool, decode, Bool.false_eq_true,
    false_and, ite_false, reduceCtorEq, Finset.sum_const_zero, Fintype.sum_sum_type, zero_add,
    add_zero, true_and, goodBranch, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : q ≤ t.val
  · simp only [ht, ite_true]
    apply Finset.sum_congr rfl
    intro l _
    rw [Fintype.sum_eq_single a]
    · simp [BornProb, Complex.mul_conj, Complex.sq_norm]
    · intro x hx
      simp [hx]
  · simp [ht]

/-- Summing the state extension over computational-basis readouts
makes the added clean query work invisible to the endpoint decoder. -/
theorem hit_include {A K W : Type} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    [Fintype W] [DecidableEq W] {p w s aw : ℕ} (key : K)
    (read : W → Option (BitVec aw)) (a : BitVec aw) (ψ : QState (Original p s A W)) :
    hit (fun x => read x.2) a (includeState (w := w) key ψ) =
      hit (fun x => read x.2) a ψ := by
  let e : Original p s A W ↪ Extended p w s A K W := cleanEmbedding key
  unfold hit
  let f : Extended p w s A K W → ℝ :=
    fun x => if read x.2 = some a then BornProb (includeState key ψ) x else 0
  change (∑ i, f i) = _
  have hsub : (∑ i ∈ Finset.univ.map e, f i) = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hn (x : Original p s A W) : z ≠ clean (w := w) key x := by
      intro h
      exact hz (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, h.symm⟩)
    simp [f, BornProb, includeState_outside key ψ z hn]
  rw [← hsub, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  simp only [f, e, cleanEmbedding, Function.Embedding.coeFn_mk, BornProb]
  rw [includeState_clean]
  rfl

/-- Uniform average over independent uniform permutations. -/
noncomputable def average {q aw : ℕ} (f : (Fin q → Equiv.Perm (BitVec aw)) → ℝ) : ℝ :=
  (∑ π, f π) / Fintype.card (Fin q → Equiv.Perm (BitVec aw))

/-- A uniform lower bound on every instance bounds their mean. -/
theorem average_lower {q aw : ℕ} (f : (Fin q → Equiv.Perm (BitVec aw)) → ℝ)
    (r : ℝ) (h : ∀ π, r ≤ f π) : r ≤ average f := by
  have hn : Nonempty (Fin q → Equiv.Perm (BitVec aw)) := ⟨fun _ => Equiv.refl _⟩
  have hc : (0 : ℝ) < Fintype.card (Fin q → Equiv.Perm (BitVec aw)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  apply (le_div_iff₀ hc).2
  calc
    _ = ∑ _ : Fin q → Equiv.Perm (BitVec aw), r := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun π _ => h π

/-- Finite form of the external permutation-chain endpoint bound.
The unknown input is confined to the original bidirectional query
instruction. The circuit, initial state and decoder are chosen once
for all permutations. The published bound scales as
a constant times q times the square root of p divided by the number
of addresses, in its polylogarithmic parameter regime. -/
def ChiaEndpointBound (q aw p : ℕ) (B : ℝ) : Prop :=
  ∀ {R W : Type} [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W] {s : ℕ}
    (c : Circuit (Extended p aw s R (Key q aw) W)) (ψ : QState (Extended p aw s R (Key q aw) W))
    (read : W → Option (BitVec aw)),
    Normalized ψ → IsUnitaryCircuit c → QueryCount c ≤ (q - 1) / 2 →
    average (fun π => hit (fun x => read x.2) (trajectory (extend π) 0 q)
      (Run (oracle (permutations π)) c ψ)) ≤ B

/-- The density normalized within the actual successful flag sector. -/
noncomputable def conditional {L W : Type} [Fintype L] [Fintype W] {T aw : ℕ}
    (ψ : QState (L × (Bool × Index T aw × W))) : Matrix (Index T aw) (Index T aw) ℂ :=
  ((goodBranch ψ).trace.re⁻¹ : ℝ) • goodBranch ψ

private theorem mass_smul {T aw : ℕ} (q : ℕ) (a : BitVec aw)
    (M : Matrix (Index T aw) (Index T aw) ℂ) (s : ℝ) :
    EndpointReadout.mass q a (s • M) = s * EndpointReadout.mass q a M := by
  rw [EndpointReadout.mass, EndpointReadout.mass, Matrix.mul_smul, Matrix.trace_smul]
  exact Complex.re_ofReal_mul _ _

/-- For the actual sparse circuit output, three ingredients give the
endpoint lower bound: conditional accuracy, flag probability and the
quantitative tail of the exact hard solution. -/
theorem hit_from_accuracy {q K aw : ℕ} {L W : Type} [Fintype L] [Fintype W]
    (hK : 2 ≤ K) (ℓ ε : ℝ) (hq : (q : ℝ) ≤ K * ℓ / 16)
    (π : Fin q → Equiv.Perm (BitVec aw))
    (ψ : QState (L × (Bool × Index (q + K) aw × W)))
    (hprob : (2 / 3 : ℝ) ≤ (goodBranch ψ).trace.re)
    (hacc : (conditional ψ - EndpointReadout.idealDensity (extend π) 0 (1 - (K : ℝ)⁻¹)).traceNorm /
      2 ≤ ε)
    (hpositive : 0 ≤ (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε) :
    (2 / 3 : ℝ) * ((1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε) ≤
      hit (fun x => decode q x.2.1 x.2.2.1) (trajectory (extend π) 0 q) ψ := by
  let ρ := 1 - (K : ℝ)⁻¹
  let e := trajectory (extend π) (0 : BitVec aw) q
  let s := (goodBranch ψ).trace.re
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : 0 < s := by dsimp only [s]; linarith
  have hKp : (0 : ℝ) < K := by linarith
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hρ1 : ρ < 1 := sub_lt_self _ (inv_pos.mpr hKp)
  have ht := EndpointSparse.damping_tail_lower K q hK ℓ hq
  have ha := EndpointReadout.approximate_endpoint (by omega : 0 < q + K) π 0 ρ hρ0 hρ1
    (conditional ψ) ε hacc
  have hb : (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε ≤
      EndpointReadout.mass q e (conditional ψ) := (sub_le_sub_right ht _).trans ha
  have he : goodBranch ψ = s • conditional ψ := by
    unfold conditional
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hit_goodBranch, he, mass_smul]
  exact mul_le_mul hprob hb hpositive hs.le

/-- The exact workspace exposed by a heralded sparse solver. -/
abbrev SolverWork (q bits aw : ℕ) (W : Type) := Bool × Index (q + 2 ^ bits) aw × W

local instance {q bits aw : ℕ} {W : Type} [DecidableEq W] :
    DecidableEq (SolverWork q bits aw W) :=
  inferInstanceAs (DecidableEq (Bool × Index (q + 2 ^ bits) aw × W))

local instance {p s : ℕ} {A W : Type} [DecidableEq A] [DecidableEq W] :
    DecidableEq (Original p s A W) :=
  inferInstanceAs (DecidableEq ((Fin p → A × BitVec s) × W))

/-- The same solver tape is run on each hard matrix with its actual
point and signed-value oracle. -/
noncomputable def solverOutput {q aw p bits : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (π : Fin q → Equiv.Perm (BitVec aw))
    (c : Circuit (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W)))
    (ψ : QState (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W))) :
    QState (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W)) :=
  Run (EndpointReduction.sparseOracle π bits) c ψ

/-- Instantiate the original permutation-chain bound on the charged
solver circuit, with the same basis decoder on every permutation.
Success and trace-distance assumptions are on the actual output of
the solver tape. Consequently its original matrix-query depth
exceeds the allowed permutation depth after the exact factor of two. -/
theorem matrix_depth_lower {q aw p bits : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hq : 0 < q) (hbits : 0 < bits) (ℓ ε B : ℝ)
    (htime : (q : ℝ) ≤ (2 : ℝ) ^ bits * ℓ / 16)
    (hsource : ChiaEndpointBound q aw p B)
    (hpositive : 0 ≤ (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε)
    (hstrict : B < (2 / 3 : ℝ) * ((1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε))
    (c : Circuit (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W)))
    (ψ : QState (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W)))
    (hψ : Normalized ψ) (hc : IsUnitaryCircuit c)
    (hsolve : ∀ π : Fin q → Equiv.Perm (BitVec aw),
      let out := solverOutput π c ψ
      (2 / 3 : ℝ) ≤ (goodBranch out).trace.re ∧
        (conditional out - EndpointReadout.idealDensity (extend π) 0 (1 - ((2 : ℝ) ^ bits)⁻¹)).traceNorm /
          2 ≤ ε) :
    (q - 1) / 2 < 2 * QueryCount c := by
  by_contra! hcount
  let C := EndpointReduction.compile hq bits c
  let read (x : SolverWork q bits aw W) := decode q x.1 x.2.1
  let init : Key q aw := EndpointReduction.initial hq
  have hcharge := EndpointReduction.reduction hq (fun _ => Equiv.refl (BitVec aw)) bits c ψ
  have hs := hsource C (includeState init ψ) read (includeState_normalized init ψ hψ)
    (hcharge.2.1 hc) (hcharge.1.trans_le hcount)
  apply (not_le_of_gt hstrict)
  refine le_trans (average_lower _ _ ?_) hs
  intro π
  rw [(EndpointReduction.reduction hq π bits c ψ).2.2, hit_include]
  have hK : 2 ≤ (2 : ℕ) ^ bits := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hbits
  have he := hsolve π
  exact hit_from_accuracy hK ℓ ε (by exact_mod_cast htime) π (solverOutput π c ψ)
    he.1 (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using he.2) hpositive

/-- The decoder may discard every success or random flag. The actual
unconditional solution register is obtained by tracing all other wires. -/
noncomputable def wholeOutput {L W : Type} [Fintype L] [Fintype W] {T aw : ℕ}
    (ψ : QState (L × (Bool × Index T aw × W))) : Matrix (Index T aw) (Index T aw) ℂ :=
  Matrix.of fun i j => ∑ l : L, ∑ flag : Bool, ∑ w : W,
    ψ (l, flag, i, w) * star (ψ (l, flag, j, w))

/-- Read the endpoint from the unconditional, physically produced
solution register. This decoder never needs to recognize success. -/
theorem hit_whole {L W : Type} [Fintype L] [Fintype W] {T aw : ℕ}
    (q : ℕ) (a : BitVec aw) (ψ : QState (L × (Bool × Index T aw × W))) :
    hit (fun x => decode q true x.2.2.1) a ψ = EndpointReadout.mass q a (wholeOutput ψ) := by
  rw [EndpointReadout.mass_diagonal]
  simp only [hit, Fintype.sum_prod_type, decode, true_and, reduceCtorEq, ite_false,
    Finset.sum_const_zero, Fintype.sum_sum_type, zero_add, wholeOutput, Matrix.of_apply, Complex.re_sum]
  conv_lhs =>
    arg 2
    intro l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : q ≤ t.val
  · simp only [ht, ite_true]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro flag _
    rw [Fintype.sum_eq_single a]
    · simp [BornProb, Complex.mul_conj, Complex.sq_norm]
    · intro x hx
      simp [hx]
  · simp [ht]

/-- A successful component in the physical output distribution suffices,
even if the circuit returns no success flag. Only the positive residual
and the successful component's trace distance are used. -/
theorem unheralded_hit {q K aw : ℕ} {L W : Type} [Fintype L] [Fintype W]
    (hK : 2 ≤ K) (ℓ ε : ℝ) (hq : (q : ℝ) ≤ K * ℓ / 16)
    (π : Fin q → Equiv.Perm (BitVec aw))
    (ψ : QState (L × (Bool × Index (q + K) aw × W)))
    (s : ℝ) (σ residual : Matrix (Index (q + K) aw) (Index (q + K) aw) ℂ)
    (hprob : (2 / 3 : ℝ) ≤ s) (hreal : wholeOutput ψ = s • σ + residual)
    (hresidual : residual.PosSemidef)
    (hacc : (σ - EndpointReadout.idealDensity (extend π) 0 (1 - (K : ℝ)⁻¹)).traceNorm / 2 ≤ ε)
    (hpositive : 0 ≤ (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε) :
    (2 / 3 : ℝ) * ((1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε) ≤
      hit (fun x => decode q true x.2.2.1) (trajectory (extend π) 0 q) ψ := by
  let ρ := 1 - (K : ℝ)⁻¹
  let e := trajectory (extend π) (0 : BitVec aw) q
  have hs : 0 ≤ s := by linarith
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0 : ℝ) < K := by linarith
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hρ1 : ρ < 1 := sub_lt_self _ (inv_pos.mpr hKp)
  have ht := EndpointSparse.damping_tail_lower K q hK ℓ hq
  have ha := EndpointReadout.approximate_endpoint (by omega : 0 < q + K) π 0 ρ hρ0 hρ1 σ ε hacc
  have hb : (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε ≤
      EndpointReadout.mass q e σ := (sub_le_sub_right ht _).trans ha
  have hrest : 0 ≤ EndpointReadout.mass q e residual := by
    rw [EndpointReadout.mass_diagonal]
    apply Finset.sum_nonneg
    intro i _
    split
    · exact (Complex.nonneg_iff.1 hresidual.diag_nonneg).1
    · exact le_rfl
  rw [hit_whole, hreal]
  have hlin : EndpointReadout.mass q e (s • σ + residual) =
      s * EndpointReadout.mass q e σ + EndpointReadout.mass q e residual := by
    rw [← mass_smul]
    simp only [EndpointReadout.mass, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  change _ ≤ EndpointReadout.mass q e (s • σ + residual)
  rw [hlin]
  exact (mul_le_mul hprob hb hpositive hs).trans (le_add_of_nonneg_right hrest)

/-- A fixed decoder on the actual sparse output gives the matrix-query
lower bound after charged compilation. -/
theorem depth_of_hit {q aw p bits : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hq : 0 < q) (B target : ℝ) (hsource : ChiaEndpointBound q aw p B) (hstrict : B < target)
    (c : Circuit (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W)))
    (ψ : QState (Original p (EndpointReduction.answerWidth (q + 2 ^ bits) aw bits)
      (Request (q + 2 ^ bits) aw) (SolverWork q bits aw W)))
    (hψ : Normalized ψ) (hc : IsUnitaryCircuit c) (read : SolverWork q bits aw W → Option (BitVec aw))
    (hhit : ∀ π : Fin q → Equiv.Perm (BitVec aw),
      target ≤ hit (fun x => read x.2) (trajectory (extend π) 0 q) (solverOutput π c ψ)) :
    (q - 1) / 2 < 2 * QueryCount c := by
  by_contra! hcount
  let C := EndpointReduction.compile hq bits c
  let init : Key q aw := EndpointReduction.initial hq
  have hcharge := EndpointReduction.reduction hq (fun _ => Equiv.refl (BitVec aw)) bits c ψ
  have hs := hsource C (includeState init ψ) read (includeState_normalized init ψ hψ)
    (hcharge.2.1 hc) (hcharge.1.trans_le hcount)
  apply (not_le_of_gt hstrict)
  refine le_trans (average_lower _ _ ?_) hs
  intro π
  rw [(EndpointReduction.reduction hq π bits c ψ).2.2, hit_include]
  exact hhit π

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointLower
