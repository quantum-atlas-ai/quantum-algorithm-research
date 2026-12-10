import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.ExplicitCircuit
import Mathlib.Data.Rat.Lemmas

/-! Standard-coordinate decoding and bit bounds for the explicit single-query reduction. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators

/-- Recover digits using a right shift for the quotient and a remainder for the low bits. -/
def sumBinaryDigits (h : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | rounds + 1, z => z % 2 ^ h + sumBinaryDigits h rounds (z >>> h)

/-- The binary postprocessor agrees with the proved radix decoder. -/
theorem sumBinaryDigits_eq (h rounds z : ℕ) :
    sumBinaryDigits h rounds z = sumRadixDigits (2 ^ h) rounds z := by
  induction rounds generalizing z with
  | zero => rfl
  | succ rounds ih => simp [sumBinaryDigits, sumRadixDigits, Nat.shiftRight_eq_div_pow, ih]

/-- The quotient registers shrink during decoding. The remainders fit in h bits. -/
theorem binaryDigit_step_bounds (h width z : ℕ) (hz : z < 2 ^ width) :
    z >>> h < 2 ^ width ∧ z % 2 ^ h < 2 ^ h := by
  rw [Nat.shiftRight_eq_div_pow]
  exact ⟨(Nat.div_le_self ..).trans_lt hz, Nat.mod_lt _ (by positivity)⟩

namespace BipartiteTable

variable {l r : ℕ} (g : BipartiteTable l r)

/-- Vertex roster and row-major adjacency bits are charged in the source input. -/
def inputBits (_g : BipartiteTable l r) : ℕ := l + r + l * r

/-- The count of edges agrees with the physical edge index table. -/
theorem edgeCount_eq : g.edgeCodes.card = g.edges.card := by
  simpa using Fintype.card_congr g.edgeOrder

/-- The edge count is bounded by the number of adjacency bits. -/
theorem edges_le_input : g.edges.card ≤ g.inputBits := by
  rw [← g.edgeCount_eq]
  have h : g.edgeCodes.card ≤ l * r := by simpa using Finset.card_le_univ g.edgeCodes
  exact h.trans (Nat.le_add_left ..)

/-- The wire count is polynomial in the explicit source encoding. -/
theorem wires_le_input : g.wires ≤ 4 * (g.inputBits + 1)^2 := by
  have hn : l + r ≤ g.inputBits := Nat.le_add_right ..
  have he : g.edgeCodes.card ≤ g.inputBits := by rw [g.edgeCount_eq]; exact g.edges_le_input
  have hh : repeats (l := l) (r := r) ≤ g.inputBits + 1 := Nat.succ_le_succ hn
  calc
    g.wires ≤ g.inputBits + (g.inputBits * (g.inputBits + 1)) * 3 := by
      exact Nat.add_le_add hn (Nat.mul_le_mul_right 3 (Nat.mul_le_mul he hh))
    _ ≤ 4 * (g.inputBits + 1)^2 := by nlinarith

/-- Linear bound on the record count of the emitted gate word. -/
theorem gates_le_wires : g.gateWord.length ≤ 9 * g.wires := by
  have htail := g.tailCount_add
  change (∑ v, g.tail v) + (l + r) = l + r + g.blocks * 3 at htail
  rw [g.gateWord_length]
  change 2 * (l + r + g.blocks * 3) + 10 * g.blocks + 3 * (∑ v, g.tail v) ≤
    9 * (l + r + g.blocks * 3)
  omega

/-- A conservative sequential-scan budget for the output records.
The extra records account for the phase coefficients, tree, prefix and normalization. -/
def constructionBitBudget : ℕ :=
  (g.gateWord.length + g.rowWords.length + 5 * g.wires + 1) *
    (g.inputBits + g.wires + 1)^4

/-- The emitted record counts and per-record scan budget are polynomial in the source encoding. -/
theorem constructionBitBudget_poly :
    g.constructionBitBudget ≤
      (60 * (g.inputBits + 1)^2 + 1) *
        (g.inputBits + 4 * (g.inputBits + 1)^2 + 1)^4 := by
  unfold constructionBitBudget
  apply Nat.mul_le_mul
  · rw [g.rowWords_length]
    have hg := g.gates_le_wires
    have hw := g.wires_le_input
    omega
  · exact Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left g.wires_le_input g.inputBits) 1) _

/-- The exact numerator scale used by the query. -/
def scaleExponent : ℕ :=
  l + r + (repeats (l := l) (r := r)) * g.edges.card

/-- The scale exponent fits within the physical wire budget. -/
theorem scaleExponent_le_wires : g.scaleExponent ≤ g.wires := by
  unfold scaleExponent
  rw [← g.edgeCount_eq, Nat.mul_comm (repeats (l := l) (r := r))]
  change l + r + g.blocks ≤ l + r + g.blocks * 3
  omega

/-- Every accuracy-preserving coordinate response is the canonical dyadic rational. -/
theorem coordinates_of_word (p : Qsqrt2) (hp : embedQsqrt2 p = g.wordProbability) :
    p = ⟨(scaledNumerator g.edges (2 ^ repeats (l := l) (r := r)) : ℚ) /
      (2 : ℚ) ^ g.scaleExponent, 0⟩ := by
  have h := reducedProbability_scale g.edges (repeats (l := l) (r := r)) (Nat.succ_pos _)
  simp only [Fintype.card_fin] at h
  rw [← pow_mul, ← pow_add] at h
  apply embedQsqrt2.injective
  rw [hp, wordProbability_eq, gateProbability_eq, hardPrefixProbability_correct, embedQsqrt2_apply]
  have hq : reducedProbability g.edges (repeats (l := l) (r := r)) =
      (scaledNumerator g.edges (2 ^ repeats (l := l) (r := r)) : ℚ) / 2 ^ g.scaleExponent :=
    (eq_div_iff (by positivity)).mpr (by simpa [scaleExponent, mul_comm] using h)
  simp [hq]

/-- The unnormalized dyadic numerator is bounded by its denominator scale. -/
theorem scaled_le_scale :
    scaledNumerator g.edges (2 ^ repeats (l := l) (r := r)) ≤ 2 ^ g.scaleExponent := by
  let h := repeats (l := l) (r := r)
  unfold scaledNumerator scaleExponent
  calc
    _ ≤ ∑ _d : BipartiteBits (Fin l) (Fin r), (2 ^ h) ^ g.edges.card := by
      apply Finset.sum_le_sum
      intro d _
      split
      · exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le ..)
      · exact Nat.zero_le _
    _ = 2 ^ (l + r + h * g.edges.card) := by
      simp [BipartiteBits, Bits, pow_add, pow_mul]

/-- Reduced standard coordinates fit in binary registers of scale exponent plus one. -/
theorem answer_words (p : Qsqrt2) (hp : embedQsqrt2 p = g.wordProbability) :
    p.im = 0 ∧ 0 ≤ p.re.num ∧ p.re.num.natAbs ≤ p.re.den ∧
      p.re.den ≤ 2 ^ g.scaleExponent := by
  rw [g.coordinates_of_word p hp]
  let j := scaledNumerator g.edges (2 ^ repeats (l := l) (r := r))
  let d := 2 ^ g.scaleExponent
  let q := Rat.divInt (j : ℤ) (d : ℤ)
  have hd : (0 : ℕ) < d := by positivity
  have hq : (j : ℚ) / 2 ^ g.scaleExponent = q := by
    simp [q, Rat.divInt_eq_div, d]
  rw [hq]
  have hnon : 0 ≤ q.num := Rat.num_nonneg.mpr (by rw [← hq]; positivity)
  have hle : q ≤ 1 := by
    rw [← hq]
    apply (div_le_iff₀ (by positivity)).mpr
    have hdq : (d : ℚ) = 2 ^ g.scaleExponent := by simp [d]
    rw [one_mul, ← hdq]
    exact_mod_cast (show j ≤ d from g.scaled_le_scale)
  have hb : (q.num : ℚ) ≤ q.den := by
    have h := mul_le_mul_of_nonneg_right hle (show (0 : ℚ) ≤ q.den by positivity)
    rwa [Rat.mul_den_eq_num, one_mul] at h
  have hab : (q.num.natAbs : ℤ) ≤ (q.den : ℤ) := by
    rw [Int.natAbs_of_nonneg hnon]
    exact_mod_cast hb
  have hdvd : q.den ∣ d := by
    exact_mod_cast Rat.den_dvd (j : ℤ) (d : ℤ)
  exact ⟨rfl, hnon, by exact_mod_cast hab, Nat.le_of_dvd hd hdvd⟩

/-- The postprocessor works directly on the answer numerator and denominator. -/
def decode (p : Qsqrt2) : ℕ :=
  sumBinaryDigits (repeats (l := l) (r := r)) (g.edges.card + 1)
    ((p.re.num.toNat <<< g.scaleExponent) / p.re.den)

/-- A query is sent only when a graph has an edge. Otherwise its count is computed directly. -/
def runReduction (oracle : Query g.wires → Qsqrt2) : ℕ :=
  if g.edges.Nonempty then g.decode (oracle g.query) else 1 <<< (l + r)

/-- The division performed by the decoder yields the scaled numerator exactly. -/
theorem shiftedNumerator (p : Qsqrt2) (hp : embedQsqrt2 p = g.wordProbability) :
    p.re.num.toNat <<< g.scaleExponent =
      scaledNumerator g.edges (2 ^ repeats (l := l) (r := r)) * p.re.den := by
  have hnon := (g.answer_words p hp).2.1
  have heq := congrArg (fun x : Qsqrt2 => x.re) (g.coordinates_of_word p hp)
  have hmul := Rat.mul_den_eq_num p.re
  rw [Nat.shiftLeft_eq]
  have h : (p.re.num : ℚ) * (2 : ℚ) ^ g.scaleExponent =
      (scaledNumerator g.edges (2 ^ repeats (l := l) (r := r)) : ℚ) * p.re.den := by
    rw [← hmul]
    change p.re = _ at heq
    rw [heq]
    field_simp
  exact_mod_cast (show (p.re.num.toNat : ℤ) * (2 : ℤ) ^ g.scaleExponent =
      (scaledNumerator g.edges (2 ^ repeats (l := l) (r := r)) : ℤ) * p.re.den by
    rw [Int.toNat_of_nonneg hnon]
    exact_mod_cast h)

/-- The generated gate query followed by the binary decoder counts independent vertex sets. -/
theorem decode_correct (p : Qsqrt2) (hp : embedQsqrt2 p = g.wordProbability) :
    g.decode p = (independentVertexSets g.edges).card := by
  unfold decode
  rw [g.shiftedNumerator p hp, Nat.mul_div_cancel _ p.re.den_pos, sumBinaryDigits_eq]
  simpa using (scaledNumerator_decode g.edges).trans (independentAssignments_card g.edges)

/-- Zero calls suffice on an edgeless table and one exact response suffices on any other table. -/
theorem runReduction_correct (oracle : Query g.wires → Qsqrt2)
    (hp : g.edges.Nonempty → embedQsqrt2 (oracle g.query) = g.wordProbability) :
    g.runReduction oracle = (independentVertexSets g.edges).card := by
  unfold runReduction
  split
  · rename_i he
    exact g.decode_correct (oracle g.query) (hp he)
  · rename_i he
    have hz := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hz, ← independentAssignments_card]
    have all : independentAssignments (∅ : Finset (Fin l × Fin r)) = Finset.univ := by
      ext d
      simp [independentAssignments, independent]
    rw [all]
    simp [BipartiteBits, Bits, Nat.shiftLeft_eq, pow_add]

/-- Scaling the concrete answer never requires more than twice the dyadic exponent plus one. -/
theorem shiftedNumerator_bits (p : Qsqrt2) (hp : embedQsqrt2 p = g.wordProbability) :
    p.re.num.toNat <<< g.scaleExponent < 2 ^ (2 * g.scaleExponent + 1) := by
  have hscale : 2 ^ (2 * g.scaleExponent + 1) = (2 : ℕ) ^ g.scaleExponent * 2 ^ g.scaleExponent * 2 := by
    rw [pow_succ, two_mul, pow_add]
  rw [g.shiftedNumerator p hp, hscale]
  have h := Nat.mul_le_mul g.scaled_le_scale (g.answer_words p hp).2.2.2
  have hpos : 0 < 2 ^ g.scaleExponent * 2 ^ g.scaleExponent := by positivity
  omega

/-- Each school-arithmetic round uses bounded-width registers, with one round per radix digit. -/
def decodeBitBudget : ℕ :=
  (g.edges.card + 2) * (2 * g.scaleExponent + 2)^2

/-- The school-arithmetic budget is polynomial in the explicit source encoding. -/
theorem decodeBitBudget_poly :
    g.decodeBitBudget ≤ (g.inputBits + 2) * (8 * (g.inputBits + 1)^2 + 2)^2 := by
  unfold decodeBitBudget
  apply Nat.mul_le_mul (Nat.add_le_add_right g.edges_le_input 2)
  apply Nat.pow_le_pow_left
  have hw := g.scaleExponent_le_wires.trans g.wires_le_input
  omega

end BipartiteTable

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
