module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceSemantics
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Signed addition and complete integer-interface source budgets -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- Attachment allocates no Bool nodes; its numerical width is controlled before normalization. -/
theorem attach_bound (s : Bool) (xs : List Bool) :
    (attach s xs).value.natAbs.size ≤ xs.length ∧ (attach s xs).cells = 0 ∧
    (attach s xs).work ≤ 20*(xs.length+1)^2 := by
  have hd := decode_spec xs
  have hw := bitValue_width xs
  have ha : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs)).natAbs = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs := by
    cases s <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude]
  refine ⟨by rw [attach_value,ha]; exact hw,hd.2.1,?_⟩
  simp only [attach,decode_value]
  nlinarith [hd.2.2]

/-- Raw sign/magnitude lists, including all redundant high zero bits, are paid for. -/
theorem signedAdd_bound (s t : Bool) (xs ys : List Bool) :
    (signedAdd s t xs ys).value.natAbs.size ≤ max xs.length ys.length+1 ∧
    (signedAdd s t xs ys).cells ≤ (signedAdd s t xs ys).work ∧
    (signedAdd s t xs ys).work ≤ 200*(max xs.length ys.length+1)^2 := by
  let k := max xs.length ys.length
  have hx := length_bound xs
  have hy := length_bound ys
  have hm := maxWork_bound xs.length ys.length
  have xc : (length xs).work ≤ 3*(k+1)^2 := hx.2.trans (by gcongr; exact le_max_left _ _)
  have yc : (length ys).work ≤ 3*(k+1)^2 := hy.2.trans (by gcongr; exact le_max_right _ _)
  have att (s : Bool) (bs : List Bool) (hl : bs.length ≤ k+1) :
      (attach s bs).value.natAbs.size ≤ k+1 ∧ (attach s bs).cells = 0 ∧
      (attach s bs).work ≤ 80*(k+1)^2 := by
    have h := attach_bound s bs
    refine ⟨h.1.trans hl,h.2.1,?_⟩
    calc (attach s bs).work ≤ 20*(bs.length+1)^2 := h.2.2
         _ ≤ 20*(2*(k+1))^2 := by gcongr; omega
         _ = 80*(k+1)^2 := by ring
  have hc := compare_bound k xs ys true
  have hsize : xs.length ≤ k ∧ ys.length ≤ k := ⟨le_max_left _ _,le_max_right _ _⟩
  simp only [signedAdd,length_value]
  split_ifs with hst hcmp
  · have hd := subtract_bound k ys xs true
    have ha := att t (subtract k ys xs true).value.1 (by rw [subtract_length]; omega)
    refine ⟨ha.1,?_,?_⟩
    · dsimp only [k] at *; omega
    · change (length xs).work+(length ys).work+maxWork xs.length ys.length+3+
        (compare k xs ys true).work+(subtract k ys xs true).work+
        (attach t (subtract k ys xs true).value.1).work ≤ 200*(k+1)^2
      nlinarith [ha.2.2,hd.2.2,hc.2]
  · have hd := subtract_bound k xs ys true
    have ha := att s (subtract k xs ys true).value.1 (by rw [subtract_length]; omega)
    refine ⟨ha.1,?_,?_⟩
    · dsimp only [k] at *; omega
    · change (length xs).work+(length ys).work+maxWork xs.length ys.length+3+
        (compare k xs ys true).work+(subtract k xs ys true).work+
        (attach s (subtract k xs ys true).value.1).work ≤ 200*(k+1)^2
      nlinarith [ha.2.2,hd.2.2,hc.2]
  · have hd := add_bound k xs ys false
    have ha := att s (add k xs ys false).value (by rw [add_length])
    refine ⟨ha.1,?_,?_⟩
    · dsimp only [k] at *; omega
    · change (length xs).work+(length ys).work+maxWork xs.length ys.length+3+
        (add k xs ys false).work+(attach s (add k xs ys false).value).work ≤ 200*(k+1)^2
      nlinarith [ha.2.2,hd.2.2]

/-- Both encodings and the actual untrimmed product contribute to the same run. -/
theorem mulBits_bound (a b w : ℕ) (ha : a.size ≤ w) (hb : b.size ≤ w) :
    (mulBits a b).value.length ≤ 3*w ∧ (mulBits a b).cells ≤ (mulBits a b).work ∧
    (mulBits a b).work ≤ 1000*(w+1)^3 := by
  have xa := encode_spec a
  have xb := encode_spec b
  have ml := mul_length a.bits b.bits
  have mc := mul_bound a.bits b.bits
  simp only [Nat.size_eq_bits_len] at ml mc
  have eg (n : ℕ) (h : n.size ≤ w) : (encode n).work ≤ 10*(w+1)^3 := by
    calc (encode n).work ≤ 10*(n.size+1)^2 := (encode_spec n).2.2.2
         _ ≤ 10*(w+1)^2 := by gcongr
         _ ≤ 10*(w+1)^3 := by gcongr <;> omega
  have ea := eg a ha
  have eb := eg b hb
  have mg : (mul a.bits b.bits).work ≤ 800*(w+1)^3 := by
    calc (mul a.bits b.bits).work ≤ 200*(a.size+1)*(a.size+b.size+2)^2 := mc.2
         _ ≤ 200*(w+1)*(2*(w+1))^2 := by gcongr; omega
         _ = 800*(w+1)^3 := by ring
  simp only [mulBits,encode_value]
  have hp : 0 < (w+1)^3 := by positivity
  refine ⟨by omega,?_,?_⟩ <;> omega

/-- The product's decode cost is based on its padded output, not its shorter numeric size. -/
theorem natMul_bound (a b w : ℕ) (ha : a.size ≤ w) (hb : b.size ≤ w) :
    (natMul a b).value.size ≤ 3*w ∧ (natMul a b).cells ≤ (natMul a b).work ∧
    (natMul a b).work ≤ 2000*(w+1)^3 := by
  have h := mulBits_bound a b w ha hb
  have d := decode_spec (mulBits a b).value
  have dw : (decode (mulBits a b).value).value.size ≤ 3*w := by
    rw [d.1]; exact (bitValue_width _).trans h.1
  have dg : (decode (mulBits a b).value).work ≤ 90*(w+1)^3 := by
    calc (decode (mulBits a b).value).work ≤ 10*((mulBits a b).value.length+1)^2 := d.2.2
         _ ≤ 10*(3*(w+1))^2 := by gcongr; omega
         _ = 90*(w+1)^2 := by ring
         _ ≤ 90*(w+1)^3 := by gcongr <;> omega
  have hp : 0 < (w+1)^3 := by positivity
  simp only [natMul]
  exact ⟨dw,by omega,by omega⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

theorem intMul_bound (a b : ℤ) :
    (intMul a b).cells ≤ (intMul a b).work ∧
    (intMul a b).work ≤ 5000*(max a.natAbs.size b.natAbs.size+1)^3 := by
  let w := max a.natAbs.size b.natAbs.size
  have h := natMul_bound a.natAbs b.natAbs w (le_max_left _ _) (le_max_right _ _)
  have ha : a.natAbs.size ≤ w := le_max_left _ _
  have hb : b.natAbs.size ≤ w := le_max_right _ _
  have hp : w+1 ≤ (w+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 3)
  dsimp only [w] at h ha hb hp
  simp only [intMul]
  constructor <;> omega

theorem intAdd_bound (a b : ℤ) :
    (intAdd a b).cells ≤ (intAdd a b).work ∧
    (intAdd a b).work ≤ 5000*(max a.natAbs.size b.natAbs.size+1)^3 := by
  let w := max a.natAbs.size b.natAbs.size
  have ha : a.natAbs.size ≤ w := le_max_left _ _
  have hb : b.natAbs.size ≤ w := le_max_right _ _
  have ea := encode_spec a.natAbs
  have eb := encode_spec b.natAbs
  have h := signedAdd_bound (decide (a < 0)) (decide (b < 0)) a.natAbs.bits b.natAbs.bits
  simp only [Nat.size_eq_bits_len] at h
  have ag : (encode a.natAbs).work ≤ 10*(w+1)^2 := ea.2.2.2.trans (by gcongr)
  have bg : (encode b.natAbs).work ≤ 10*(w+1)^2 := eb.2.2.2.trans (by gcongr)
  have hp : (w+1)^2 ≤ (w+1)^3 := by nlinarith
  have hlin : w+1 ≤ (w+1)^2 := by nlinarith
  simp only [intAdd,encode_value]
  constructor
  · omega
  · change (encode a.natAbs).work+(encode b.natAbs).work+
      (signedAdd (decide (a < 0)) (decide (b < 0)) a.natAbs.bits b.natAbs.bits).work+
      4+a.natAbs.size+b.natAbs.size ≤ 5000*(w+1)^3
    dsimp only [w] at *
    omega

theorem intSub_bound (a b : ℤ) :
    (intSub a b).cells ≤ (intSub a b).work ∧
    (intSub a b).work ≤ 10000*(max a.natAbs.size b.natAbs.size+1)^3 := by
  have h := intAdd_bound a (-b)
  simp only [Int.natAbs_neg] at h
  have hp : max a.natAbs.size b.natAbs.size+1 ≤
      (max a.natAbs.size b.natAbs.size+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (by omega : 1 ≤ max a.natAbs.size b.natAbs.size+1) (by decide : 1 ≤ 3)
  have hb := le_max_right a.natAbs.size b.natAbs.size
  simp only [intSub]
  constructor <;> omega

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- All three integer interfaces retain the same values and a uniform complete boundary budget. -/
theorem integer_interfaces (a b : ℤ) :
    (intMul a b).value = BinomialErased.intMul a b ∧
    (intAdd a b).value = BinomialErased.intAdd a b ∧
    (intSub a b).value = BinomialErased.intSub a b ∧
    ∀ r ∈ [intMul a b,intAdd a b,intSub a b],
      r.cells ≤ r.work ∧ r.work ≤ 10000*(max a.natAbs.size b.natAbs.size+1)^3 := by
  refine ⟨intMul_value a b,intAdd_value a b,intSub_value a b,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have h := intMul_bound a b; exact ⟨h.1,h.2.trans (by omega)⟩
  · have h := intAdd_bound a b; exact ⟨h.1,h.2.trans (by omega)⟩
  · exact intSub_bound a b

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
