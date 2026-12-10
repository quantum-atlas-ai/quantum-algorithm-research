module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteTicketSampling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGraphEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!

# Exact star elimination and one finite-word clique sample
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- The weight produced jointly by one uniformly selected and one conductance-selected
incident edge in a clique sample. -/
noncomputable def harmonicConductance (a b : ℝ) : ℝ := a * b / (a + b)

theorem harmonicConductance_comm (a b : ℝ) :
    harmonicConductance a b = harmonicConductance b a := by
  simp only [harmonicConductance, mul_comm a b, add_comm a b]

theorem harmonicConductance_mul_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * harmonicConductance a b = a * b := by
  by_cases hz : a + b = 0
  · have h : a = 0 := by linarith
    simp [h, harmonicConductance]
  · unfold harmonicConductance
    field_simp

/-- Each harmonic conductance is monotone in both inputs. -/
theorem harmonicConductance_mono {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') :
    harmonicConductance a b ≤ harmonicConductance a' b' := by
  have ha' := ha.trans haa
  have hb' := hb.trans hbb
  by_cases hz : a + b = 0
  · simp only [harmonicConductance, hz, div_zero]
    exact div_nonneg (mul_nonneg ha' hb') (add_nonneg ha' hb')
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
    have hpos' : 0 < a' + b' := hpos.trans_le (add_le_add haa hbb)
    unfold harmonicConductance
    apply (div_le_div_iff₀ hpos hpos').mpr
    have hOne := mul_nonneg (mul_nonneg ha ha') (sub_nonneg.mpr hbb)
    have hTwo := mul_nonneg (mul_nonneg hb hb') (sub_nonneg.mpr haa)
    nlinarith only [hOne, hTwo]

/-- A common positive scaling of the two input weights scales the harmonic output. -/
theorem harmonicConductance_scale (a b s : ℝ) (hs : 0 < s) :
    harmonicConductance (s * a) (s * b) = s * harmonicConductance a b := by
  unfold harmonicConductance
  rw [← mul_add]
  by_cases h : a + b = 0
  · simp [h]
  · field_simp

/-- Coupled samples on multiplicatively close edge tables remain multiplicatively
close after a harmonic weight update. -/
theorem harmonicConductance_sandwich {a b a' b' l u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hu : 0 < u) (hloA : l * a ≤ a') (hloB : l * b ≤ b')
    (hhiA : a' ≤ u * a) (hhiB : b' ≤ u * b) :
    l * harmonicConductance a b ≤ harmonicConductance a' b' ∧
      harmonicConductance a' b' ≤ u * harmonicConductance a b := by
  rw [← harmonicConductance_scale a b l hl, ← harmonicConductance_scale a b u hu]
  have ha' := (mul_nonneg hl.le ha).trans hloA
  have hb' := (mul_nonneg hl.le hb).trans hloB
  exact ⟨harmonicConductance_mono (mul_nonneg hl.le ha) (mul_nonneg hl.le hb) hloA hloB,
    harmonicConductance_mono ha' hb' hhiA hhiB⟩

/-- Compute the sampled weight as two words. They contain the exact numerator and
denominator for a single clique sample from two input conductance words. -/
def harmonicWords {w : ℕ} (a b : BitVec w) : BitVec (w + w + 1) × BitVec (w + w + 1) :=
  (BitVec.ofNat _ (a.toNat * b.toNat), BitVec.ofNat _ (a.toNat + b.toNat))

/-- Arithmetic on those two output words does not wrap. -/
theorem harmonicWords_exact {w : ℕ} (a b : BitVec w) :
    (harmonicWords a b).1.toNat = a.toNat * b.toNat ∧
      (harmonicWords a b).2.toNat = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hpow : 0 < 2 ^ w := by positivity
  have hMul : a.toNat * b.toNat < 2 ^ w * 2 ^ w * 2 := by
    have hm := Nat.mul_le_mul ha.le hb.le
    have hp : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos hpow hpow
    omega
  have hAdd : a.toNat + b.toNat < 2 ^ w * 2 ^ w * 2 := by
    have he : 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.le_mul_of_pos_right _ hpow
    omega
  constructor <;> simp only [harmonicWords, BitVec.toNat_ofNat, pow_succ, pow_add]
  · exact Nat.mod_eq_of_lt hMul
  · exact Nat.mod_eq_of_lt hAdd

/-- The literal sampler reads a uniform incident-edge index and a weighted ticket.
If the ticket was rejected it returns no edge. Repeating the same occurrence gives no edge. -/
def sampleStar {w : ℕ} (edges : List (BitVec w)) (first : Fin edges.length)
    (ticket : ℕ) : Option (Fin edges.length × Fin edges.length ×
      (BitVec (w + w + 1) × BitVec (w + w + 1))) :=
  (locateTicket (edges.map BitVec.toNat) ticket).bind fun j =>
    let second := j.cast (List.length_map _)
    if first = second then none else
      some (first, second, harmonicWords (edges.get first) (edges.get second))

variable {J : Type} [Fintype J]

/-- Unnormalized expected energy after taking one sample per incident edge. The
conductance ticket multiplicities contribute the weights of the second endpoint.
Symmetrizing the two ordered choices recovers the exact clique energy. -/
theorem cliqueSample_energy (w x : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2 * (∑ i, ∑ j, w j * harmonicConductance (w i) (w j) * (x i - x j) ^ 2) =
      ∑ i, ∑ j, w i * w j * (x i - x j) ^ 2 := by
  let term (i j : J) := w j * harmonicConductance (w i) (w j) * (x i - x j) ^ 2
  have hPair (i j : J) : term i j + term j i = w i * w j * (x i - x j) ^ 2 := by
    dsimp [term]
    rw [harmonicConductance_comm (w j) (w i),
      show (x j - x i) ^ 2 = (x i - x j) ^ 2 by ring]
    have h := harmonicConductance_mul_sum (w i) (w j) (hw i) (hw j)
    linear_combination ((x i - x j) ^ 2) * h
  change 2 * (∑ i, ∑ j, term i j) = _
  rw [two_mul]
  conv_lhs => arg 2; rw [sum_comm]
  simp_rw [← sum_add_distrib, hPair]

/-- Decode the energy of exactly the edge returned by the word sampler. -/
noncomputable def sampledStarEnergy {w : ℕ} (edges : List (BitVec w))
    (x : Fin edges.length → ℝ) (first : Fin edges.length) (ticket : ℕ) : ℝ :=
  (sampleStar edges first ticket).elim 0 fun p =>
    ((p.2.2.1.toNat : ℝ) / (p.2.2.2.toNat : ℝ)) * (x p.1 - x p.2.1) ^ 2

/-- Literal summation over all pairs of uniform index and weight ticket recovers
the exact clique form, with the normalization supplied by the total conductance. -/
theorem sampledStarEnergy_exact {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ) :
    2 * (∑ i : Fin edges.length, ∑ t : Fin (edges.map BitVec.toNat).sum,
          sampledStarEnergy edges x i t.val) =
      ∑ i : Fin edges.length, ∑ j : Fin edges.length,
        ((edges.get i).toNat : ℝ) * ((edges.get j).toNat : ℝ) * (x i - x j) ^ 2 := by
  let weights := edges.map BitVec.toNat
  let weight (i : Fin edges.length) : ℝ := (edges.get i).toNat
  let e : Fin weights.length ≃ Fin edges.length := {
    toFun := Fin.cast (List.length_map _)
    invFun := Fin.cast (List.length_map _).symm
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl }
  let score (i : Fin edges.length) (j : Fin weights.length) :=
    harmonicConductance (weight i) (weight (e j)) * (x i - x (e j)) ^ 2
  have hScore (i : Fin edges.length) (t : Fin weights.sum) :
      sampledStarEnergy edges x i t.val = (locateTicket weights t.val).elim 0 (score i) := by
    unfold sampledStarEnergy sampleStar
    change ((locateTicket weights t.val).bind fun j => if i = e j then none
      else some (i, e j, harmonicWords (edges.get i) (edges.get (e j)))).elim 0 _ = _
    cases hj : locateTicket weights t.val with
    | none => rfl
    | some j =>
      have he := harmonicWords_exact (edges.get i) (edges.get (e j))
      by_cases h : i = e j
      · simp [h, score]
      · simp only [Option.bind_some, h, ↓reduceIte, Option.elim_some, score, weight,
          harmonicConductance, he.1, he.2, Nat.cast_mul, Nat.cast_add]
  have hWeighted (i : Fin edges.length) :
      (∑ t : Fin weights.sum, sampledStarEnergy edges x i t.val) =
        ∑ j : Fin edges.length, weight j * harmonicConductance (weight i) (weight j) * (x i - x j) ^ 2 := by
    simp only [hScore, ticket_sum_weighted]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    have hGet : weights.get j = (edges.get (e j)).toNat := by
      simp [weights, e, List.get_eq_getElem, Fin.val_cast]
    rw [hGet]
    dsimp [score, weight]
    ring
  change 2 * (∑ i, ∑ t : Fin weights.sum, sampledStarEnergy edges x i t.val) = _
  simp_rw [hWeighted]
  exact cliqueSample_energy weight x fun _ => Nat.cast_nonneg _

/-- Completing the square eliminates the star centre exactly. Any other centre
adds the displayed nonnegative square to the Schur energy. -/
theorem star_complete_square (w x : J → ℝ) (hTotal : 0 < ∑ i, w i) (v : ℝ) :
    (∑ i, w i * (v - x i) ^ 2) =
      (∑ i, w i * x i ^ 2) - (∑ i, w i * x i) ^ 2 / (∑ i, w i) +
      (∑ i, w i) * (v - (∑ i, w i * x i) / (∑ i, w i)) ^ 2 := by
  have hExpand (i : J) : w i * (v - x i) ^ 2 =
      w i * v ^ 2 - (w i * x i) * (2 * v) + w i * x i ^ 2 := by ring
  simp_rw [hExpand, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  field_simp
  ring

/-- The ordered clique form equals twice the total incident conductance times the
minimal star energy. This is the normalization required by the sampled word tickets. -/
theorem starClique_eq_schur (w x : J → ℝ) (hTotal : 0 < ∑ i, w i) :
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
      2 * (∑ i, w i) * (∑ i, w i * ((∑ j, w j * x j) / (∑ j, w j) - x i) ^ 2) := by
  have hExpand (i j : J) : w i * w j * (x i - x j) ^ 2 =
      (w i * x i ^ 2) * w j + w i * (w j * x j ^ 2) -
        ((2 * (w i * x i)) * (w j * x j)) := by ring
  rw [star_complete_square w x hTotal]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  simp_rw [hExpand, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  field_simp
  ring_nf
  simp only [← sum_mul]
  ring

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
