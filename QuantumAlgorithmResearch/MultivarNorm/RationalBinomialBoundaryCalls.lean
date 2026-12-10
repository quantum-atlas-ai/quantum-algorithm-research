module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryCodecs
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralConsumers
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Gcd
/-! # Numeric root and shared-input reduction with both conversion boundaries charged -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

@[simp] theorem encode_value (n : ℕ) : (encode n).value = n.bits := (encode_spec n).1
@[simp] theorem decode_value (xs : List Bool) : (decode xs).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs := (decode_spec xs).1

@[simp] theorem root_value (n : ℕ) : (root n).value = BinomialErased.root n := by
  simp only [root,encode_value,decode_value,rootBits_decode]

@[simp] theorem reduce_value (a d : ℕ) : (reduce a d).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d := by
  simp only [reduce,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce,encode_value,gcd_value,divmod_value,decode_value]

private theorem quotient_length (ds xs : List Bool) : (divmod ds xs).value.1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [divmod]
    split <;> simp only [List.length_cons] <;> omega

/-- The final register's redundant high zero bits are included in decoding work. -/
theorem root_spec (n : ℕ) : (root n).value = BinomialErased.root n ∧
    (root n).cells ≤ (root n).work ∧ (root n).work ≤ 2000000*(n.size+1)^4 := by
  refine ⟨root_value n,?_⟩
  dsimp only [root]
  generalize he : encode n = e
  generalize hr : rootBits e.value = r
  generalize hd : decode r.value = d
  have ec := encode_spec n; rw [he] at ec
  have rc := rootBits_bound e.value; rw [hr,ec.1,Nat.size_eq_bits_len] at rc
  have dc := decode_spec r.value; rw [hd] at dc
  have rl : r.value.length ≤ 2*n.size+1 := by
    rw [← hr,ec.1,rootBits_value,BinomialErased.rootRun_eq]
    exact (binomial_register_sqrt n).2.2.1
  let B := n.size+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have h24 : B^2 ≤ B^4 := Nat.pow_le_pow_right hB (by decide)
  have hp : 1 ≤ B^4 := Nat.one_le_pow _ _ hB
  have eg : e.work ≤ 10*B^4 := ec.2.2.2.trans (Nat.mul_le_mul_left 10 h24)
  have dg : d.work ≤ 40*B^4 := by
    calc d.work ≤ 10*(r.value.length+1)^2 := dc.2.2
         _ ≤ 10*(2*B)^2 := by gcongr; dsimp [B]; omega
         _ = 40*B^2 := by ring
         _ ≤ 40*B^4 := Nat.mul_le_mul_left 40 h24
  have rg : r.work ≤ 1000000*B^4 := rc.2
  constructor
  · omega
  · change e.work+r.work+d.work+2 ≤ 2000000*B^4
    omega

/-- Sharing the two actual encodings avoids no hidden quotient or gcd conversion. -/
theorem reduce_spec (a d : ℕ) : (reduce a d).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d ∧
    (reduce a d).cells ≤ (reduce a d).work ∧
    (reduce a d).work ≤ 2000000*(max a.size d.size+1)^4 := by
  refine ⟨reduce_value a d,?_⟩
  let w := max a.size d.size
  dsimp only [reduce]
  generalize hx : encode a = x
  generalize hy : encode d = y
  generalize hg : gcd x.value y.value = g
  generalize hq : divmod g.value x.value = q
  generalize hr : divmod g.value y.value = r
  generalize hu : decode q.value.1 = u
  generalize hv : decode r.value.1 = v
  have xc := encode_spec a; rw [hx] at xc
  have yc := encode_spec d; rw [hy] at yc
  have xl : x.value.length ≤ w := by rw [xc.1,Nat.size_eq_bits_len]; exact le_max_left _ _
  have yl : y.value.length ≤ w := by rw [yc.1,Nat.size_eq_bits_len]; exact le_max_right _ _
  have gl : g.value.length ≤ w := by
    rw [← hg,gcd_value,BinomialErased.gcd_eq]
    exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_gcd x.value y.value).2.1.trans (max_le xl yl)
  have gc := gcd_bound w x.value y.value xl yl; rw [hg] at gc
  have qc := divmod_bound g.value x.value; rw [hq] at qc
  have rc := divmod_bound g.value y.value; rw [hr] at rc
  have ql : q.value.1.length ≤ w := by rw [← hq,quotient_length]; exact xl
  have rl : r.value.1.length ≤ w := by rw [← hr,quotient_length]; exact yl
  have uc := decode_spec q.value.1; rw [hu] at uc
  have vc := decode_spec r.value.1; rw [hv] at vc
  let B := w+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have h24 : B^2 ≤ B^4 := Nat.pow_le_pow_right hB (by decide)
  have h34 : B^3 ≤ B^4 := Nat.pow_le_pow_right hB (by decide)
  have hp : 0 < B^4 := by positivity
  have small {g n : ℕ} (hn : n ≤ w) (h : g ≤ 10*(n+1)^2) : g ≤ 10*B^4 := by
    calc g ≤ 10*(n+1)^2 := h
         _ ≤ 10*B^2 := by gcongr; dsimp [B]; omega
         _ ≤ 10*B^4 := Nat.mul_le_mul_left 10 h24
  have xg := small (le_max_left a.size d.size) xc.2.2.2
  have yg := small (le_max_right a.size d.size) yc.2.2.2
  have ug := small ql uc.2.2
  have vg := small rl vc.2.2
  have division {g m n : ℕ} (hm : m ≤ w) (hn : n ≤ w)
      (h : g ≤ 300*(n+1)*(m+n+2)^2) : g ≤ 1200*B^4 := by
    calc g ≤ 300*(n+1)*(m+n+2)^2 := h
         _ ≤ 300*B*(2*B)^2 := by gcongr <;> dsimp [B] <;> omega
         _ = 1200*B^3 := by ring
         _ ≤ 1200*B^4 := Nat.mul_le_mul_left 1200 h34
  have qg := division gl xl qc.2
  have rg := division gl yl rc.2
  have gg : g.work ≤ 1000000*B^4 := gc.2
  constructor
  · omega
  · change x.work+y.work+g.work+q.work+r.work+u.work+v.work+5 ≤ 2000000*B^4
    omega

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
