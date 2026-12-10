module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Comparison
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketRoot
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
/-! # Bit-register simulation of the complete root execution

The loop never decodes numeric registers. Redundant zeros are bounded, not silently trimmed.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Dropping the low bit implements integer halving, including noncanonical representations. -/
theorem binomial_bit_tail_value (xs : List Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs.tail = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs/2 := by
  cases xs with
  | nil => simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue]
  | cons b xs => cases b <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,Nat.add_div]

private theorem step_value (w : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (List.replicate w false ++ [true]) = 2^w := by
  induction w with
  | zero => simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue]
  | succ w ih => simp [List.replicate_succ,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,ih,pow_succ,Nat.mul_comm]

private theorem run_semantics (ns : List Bool) (k : ℕ) (a p : List Bool) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (binomialRegisterRun ns k a p).1.1,
      (binomialRegisterRun ns k a p).1.2.map BinomialRegisterTrial.decode) =
      binomialSqrtRun (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ns) k (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a) (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p) := by
  induction k generalizing a p with
  | zero => rfl
  | succ k ih =>
    let add := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd (max a.length p.tail.length) a p.tail false
    let mul := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul add.1 add.1
    let cmp := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare (max mul.1.length ns.length) mul.1 ns true
    have ha := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_add (max a.length p.tail.length) a p.tail false
      (le_max_left _ _) (le_max_right _ _)
    have hav : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue add.1 = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail := by
      simpa only [Bool.toNat_false,add_zero] using ha.1
    have hmv : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue mul.1 =
        (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail)*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail) := by
      simpa only [hav] using (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_mul add.1 add.1).1
    have hc : cmp.1 = true ↔
        (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail)*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ns := by
      simpa only [hmv,Bool.toNat_true,Nat.add_le_add_iff_right] using
        (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_compare (max mul.1.length ns.length) mul.1 ns true
          (le_max_left _ _) (le_max_right _ _)).1
    have hchoose : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (if cmp.1 then add.1 else a) =
        if (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail)*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ns
        then Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue p.tail else Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a := by
      by_cases h : cmp.1 = true
      · rw [if_pos h,if_pos (hc.mp h),hav]
      · rw [if_neg h,if_neg (mt hc.mpr h)]
    have hi := ih (if cmp.1 then add.1 else a) p.tail
    have hv := congrArg Prod.fst hi
    have ht := congrArg Prod.snd hi
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (binomialRegisterRun ns k (if cmp.1 then add.1 else a) p.tail).1.1,
      BinomialRegisterTrial.decode ⟨p.tail,add.1,mul.1⟩ ::
        (binomialRegisterRun ns k (if cmp.1 then add.1 else a) p.tail).1.2.map BinomialRegisterTrial.decode) = _
    change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (binomialRegisterRun ns k (if cmp.1 then add.1 else a) p.tail).1.1 = _ at hv
    change (binomialRegisterRun ns k (if cmp.1 then add.1 else a) p.tail).1.2.map BinomialRegisterTrial.decode = _ at ht
    rw [hv,ht]
    simp only [BinomialRegisterTrial.decode,hchoose,hav,hmv,binomial_bit_tail_value,binomialSqrtRun]

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem run_bounds (ns : List Bool) (k : ℕ) (a p : List Bool) (B : ℕ)
    (ha : a.length+k ≤ B) (hp : p.length+k ≤ B) :
    (binomialRegisterRun ns k a p).1.1.length ≤ B ∧
    (binomialRegisterRun ns k a p).1.2.length = k ∧
    (∀ t ∈ (binomialRegisterRun ns k a p).1.2,
      t.bit.length ≤ B ∧ t.candidate.length ≤ B ∧ t.square.length ≤ 3*B) ∧
    (binomialRegisterRun ns k a p).2 ≤ k*(11*B^2+5*B+5*max (3*B) ns.length) := by
  induction k generalizing a p with
  | zero => simpa [binomialRegisterRun] using ha
  | succ k ih =>
    let b := p.tail
    let add := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd (max a.length b.length) a b false
    let mul := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul add.1 add.1
    let cmp := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare (max mul.1.length ns.length) mul.1 ns true
    have hb : b.length ≤ p.length := by simp [b,List.length_tail]
    obtain ⟨_,hal,hag⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_add (max a.length b.length) a b false
      (le_max_left _ _) (le_max_right _ _)
    change add.1.length = _ at hal
    change add.2 = _ at hag
    obtain ⟨_,hml,hmg⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_mul add.1 add.1
    change mul.1.length ≤ _ at hml
    change mul.2 = _ at hmg
    have hcg := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_compare (max mul.1.length ns.length) mul.1 ns true
      (le_max_left _ _) (le_max_right _ _)).2
    change cmp.2 = _ at hcg
    have hak : add.1.length+k ≤ B := by omega
    have hbk : b.length+k ≤ B := by omega
    have hac : (if cmp.1 then add.1 else a).length+k ≤ B := by
      split_ifs <;> omega
    obtain ⟨hr,hl,ht,hg⟩ := ih (if cmp.1 then add.1 else a) b hac hbk
    have had : add.1.length ≤ B := by omega
    have hmd : mul.1.length ≤ 3*B := by omega
    refine ⟨hr,?_,?_,?_⟩
    · change (binomialRegisterRun ns k (if cmp.1 then add.1 else a) b).1.2.length+1 = _
      omega
    · intro t hm
      change t ∈ (⟨b,add.1,mul.1⟩ : BinomialRegisterTrial)::
        (binomialRegisterRun ns k (if cmp.1 then add.1 else a) b).1.2 at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨by change b.length ≤ B; omega,had,hmd⟩
      · exact ht t hm
    · have hadg : add.2 ≤ 5*B := by omega
      have hmlg : mul.2 ≤ 11*B^2 := by
        have hh := Nat.mul_self_le_mul_self had
        nlinarith [hmg]
      have hcmp : max mul.1.length ns.length ≤ max (3*B) ns.length :=
        max_le_max_right _ hmd
      have hcmpg : cmp.2 ≤ 5*max (3*B) ns.length := by omega
      change add.2+mul.2+cmp.2+(binomialRegisterRun ns k (if cmp.1 then add.1 else a) b).2 ≤ _
      nlinarith

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- No per-iteration numeric conversion is needed; redundant bits remain linearly bounded. -/
theorem binomial_register_sqrt (n : ℕ) :
    let w := n.size
    let r := binomialRegisterSqrt n.bits
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.1.1,r.1.2.map BinomialRegisterTrial.decode) = binomialBinarySqrt n ∧
    r.1.2.length = w ∧ r.1.1.length ≤ 2*w+1 ∧
    (∀ t ∈ r.1.2, t.bit.length ≤ 2*w+1 ∧ t.candidate.length ≤ 2*w+1 ∧
      t.square.length ≤ 3*(2*w+1)) ∧
    r.2 ≤ w*(11*(2*w+1)^2+20*(2*w+1)) := by
  let w := n.size
  let p := List.replicate w false ++ [true]
  have he := run_semantics n.bits w [] p
  have he' : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (binomialRegisterSqrt n.bits).1.1,
      (binomialRegisterSqrt n.bits).1.2.map BinomialRegisterTrial.decode) = binomialBinarySqrt n := by
    simpa only [binomialRegisterSqrt,binomialBinarySqrt,Nat.size_eq_bits_len,p,
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,step_value,Nat.shiftLeft_eq,one_mul,w] using he
  obtain ⟨hr,hl,ht,hg⟩ := run_bounds n.bits w [] p (2*w+1)
    (by simp; omega) (by simp [p]; omega)
  have hmax : max (3*(2*w+1)) n.bits.length = 3*(2*w+1) := by
    rw [Nat.size_eq_bits_len]; apply max_eq_left; dsimp [w]; omega
  rw [hmax] at hg
  have hd : binomialRegisterSqrt n.bits = binomialRegisterRun n.bits w [] p := by
    simp only [binomialRegisterSqrt,Nat.size_eq_bits_len]
    rfl
  refine ⟨he',?_,?_,?_,?_⟩
  · rw [hd]; exact hl
  · rw [hd]; exact hr
  · rw [hd]; exact ht
  · rw [hd]; nlinarith

/-- The boundary decoder preserves both the old root and all old numeric trial records. -/
theorem binomial_register_root (n : ℕ) :
    (binomialRegisterRoot n).1 = binomialBinarySqrt n ∧
    (binomialRegisterRoot n).2 ≤ n.size*binomialRegisterGateCap n.size := by
  have h := binomial_register_sqrt n
  exact ⟨h.1,h.2.2.2.2⟩

end QuantumAlgorithmResearch.MultivarNorm
