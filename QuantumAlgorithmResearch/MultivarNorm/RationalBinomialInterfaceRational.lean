module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceInteger
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # All four rational source interfaces, including raw products and normalization -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

theorem rational_widths (q : ℚ) : q.num.natAbs.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ∧
    q.den.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size :=
  ⟨Nat.size_le_size (le_max_left _ _),Nat.size_le_size (le_max_right _ _)⟩

private theorem magnitude_size (s : Bool) (n : ℕ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s n).natAbs.size = n.size := by
  cases s <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude]

private theorem normalization_bound (a : ℤ) (d w : ℕ)
    (ha : a.natAbs.size ≤ 3*w+1) (hd : d.size ≤ 3*w+1) :
    (signed a d).cells ≤ (signed a d).work ∧
    (signed a d).work ≤ 1024000000*(w+1)^4 := by
  have h := signed_spec a d
  refine ⟨h.2.2.1,?_⟩
  calc (signed a d).work ≤ 4000000*(max a.natAbs.size d.size+1)^4 := h.2.2.2
       _ ≤ 4000000*(4*(w+1))^4 := by gcongr; omega
       _ = 1024000000*(w+1)^4 := by ring

private theorem product_budget (s : Bool) (a b c d w : ℕ)
    (ha : a.size ≤ w) (hb : b.size ≤ w) (hc : c.size ≤ w) (hd : d.size ≤ w) :
    let n := natMul a b
    let m := natMul c d
    let r := signed (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s n.value) m.value
    n.cells+m.cells+r.cells ≤ n.work+m.work+r.work ∧
    n.work+m.work+r.work+8+2*w+n.value.size ≤ 1100000000*(w+1)^4 := by
  have n := natMul_bound a b w ha hb
  have m := natMul_bound c d w hc hd
  have r := normalization_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (natMul a b).value) (natMul c d).value w
    (by rw [magnitude_size]; omega) (by omega)
  have hp : (w+1)^3 ≤ (w+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlin : w+1 ≤ (w+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 4)
  dsimp only
  constructor <;> omega

theorem ratMul_bound (a b : ℚ) :
    (ratMul a b).cells ≤ (ratMul a b).work ∧
    (ratMul a b).work ≤ 1100000000*(max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1)^4 := by
  let w := max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
  have aw := rational_widths a
  have bw := rational_widths b
  have al : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size ≤ w := le_max_left _ _
  have bl : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size ≤ w := le_max_right _ _
  have h := product_budget (Bool.xor (decide (a.num < 0)) (decide (b.num < 0)))
    a.num.natAbs b.num.natAbs a.den b.den w (by omega) (by omega) (by omega) (by omega)
  dsimp only [w] at h al bl
  simp only [ratMul]
  constructor <;> omega

theorem ratDiv_bound (a b : ℚ) :
    (ratDiv a b).cells ≤ (ratDiv a b).work ∧
    (ratDiv a b).work ≤ 1100000000*(max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1)^4 := by
  let w := max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
  have aw := rational_widths a
  have bw := rational_widths b
  have al : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size ≤ w := le_max_left _ _
  have bl : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size ≤ w := le_max_right _ _
  have h := product_budget (Bool.xor (decide (a.num < 0)) (decide (b.num < 0)))
    a.num.natAbs b.den a.den b.num.natAbs w (by omega) (by omega) (by omega) (by omega)
  dsimp only [w] at h al bl
  simp only [ratDiv]
  constructor <;> omega

theorem ratAdd_bound (a b : ℚ) :
    (ratAdd a b).cells ≤ (ratAdd a b).work ∧
    (ratAdd a b).work ≤ 1100000000*(max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1)^4 := by
  let w := max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
  have aw := rational_widths a
  have bw := rational_widths b
  have al : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size ≤ w := le_max_left _ _
  have bl : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size ≤ w := le_max_right _ _
  dsimp only [ratAdd]
  generalize hx : mulBits a.num.natAbs b.den = x
  generalize hy : mulBits b.num.natAbs a.den = y
  generalize hd : natMul a.den b.den = d
  generalize hn : signedAdd (decide (a.num < 0)) (decide (b.num < 0)) x.value y.value = n
  generalize hr : signed n.value d.value = r
  have xc := mulBits_bound a.num.natAbs b.den w (by omega) (by omega); rw [hx] at xc
  have yc := mulBits_bound b.num.natAbs a.den w (by omega) (by omega); rw [hy] at yc
  have dc := natMul_bound a.den b.den w (by omega) (by omega); rw [hd] at dc
  have nc := signedAdd_bound (decide (a.num < 0)) (decide (b.num < 0)) x.value y.value
  rw [hn] at nc
  have nw : n.value.natAbs.size ≤ 3*w+1 := nc.1.trans (by omega)
  have rc := normalization_bound n.value d.value w nw (by omega); rw [hr] at rc
  have ng : n.work ≤ 1800*(w+1)^2 := by
    calc n.work ≤ 200*(max x.value.length y.value.length+1)^2 := nc.2.2
         _ ≤ 200*(3*(w+1))^2 := by gcongr; omega
         _ = 1800*(w+1)^2 := by ring
  have p24 : (w+1)^2 ≤ (w+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have p34 : (w+1)^3 ≤ (w+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have pl : w+1 ≤ (w+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 4)
  constructor
  · omega
  · change x.work+y.work+d.work+n.work+r.work+8+a.num.natAbs.size+b.num.natAbs.size ≤
      1100000000*(w+1)^4
    omega

theorem ratSub_bound (a b : ℚ) :
    (ratSub a b).cells ≤ (ratSub a b).work ∧
    (ratSub a b).work ≤ 2000000000*(max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1)^4 := by
  have h := ratAdd_bound a (-b)
  have hn : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (-b) = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b := by simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]
  rw [hn] at h
  let w := max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
  have hb : b.num.natAbs.size ≤ w := (rational_widths b).1.trans (le_max_right _ _)
  have hp : w+1 ≤ (w+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 4)
  dsimp only [w] at hb hp
  simp only [ratSub]
  constructor <;> omega

/-- Exact unbounded rational operations, including zero divisors, with complete interface budgets. -/
theorem rational_interfaces (a b : ℚ) :
    (ratMul a b).value = a*b ∧ (ratDiv a b).value = a/b ∧
    (ratAdd a b).value = a+b ∧ (ratSub a b).value = a-b ∧
    ∀ r ∈ [ratMul a b,ratDiv a b,ratAdd a b,ratSub a b],
      r.cells ≤ r.work ∧ r.work ≤
        2000000000*(max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1)^4 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [ratMul_value,BinomialErased.ratMul_eq]; exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits a b).1
  · rw [ratDiv_value,BinomialErased.ratDiv_eq]; exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits a b).1
  · rw [ratAdd_value,BinomialErased.ratAdd_eq]; exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits a b).1
  · rw [ratSub_value,BinomialErased.ratSub_eq]; exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits a b).1
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have h := ratMul_bound a b; exact ⟨h.1,h.2.trans (by omega)⟩
    · have h := ratDiv_bound a b; exact ⟨h.1,h.2.trans (by omega)⟩
    · have h := ratAdd_bound a b; exact ⟨h.1,h.2.trans (by omega)⟩
    · exact ratSub_bound a b

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
