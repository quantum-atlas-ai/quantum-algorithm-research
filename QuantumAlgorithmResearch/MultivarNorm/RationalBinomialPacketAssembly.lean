module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketArithmeticData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialAddData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSignedData
/-! # Exact signed integer assembly of the unreduced packet

These wrappers reuse existing Boolean arithmetic, without integer multiplication or
addition as an uncharged value-producing primitive. Conversion costs remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem signed_abs (a : ℤ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude (decide (a < 0)) a.natAbs = a := by
  by_cases h : a < 0
  · have hn := Int.natAbs_of_nonneg (by omega : 0 ≤ -a)
    simp only [Int.natAbs_neg] at hn
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude,decide_eq_true h,if_true]
    omega
  · simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude,h,Int.natAbs_of_nonneg (by omega : 0 ≤ a)]

private theorem signed_product (s t : Bool) (a b : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude (Bool.xor s t) (a*b) =
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s a*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude t b := by
  cases s <;> cases t <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude]

private theorem size_product (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

private theorem size_sum (a b : ℕ) : (a+b).size ≤ 1+a.size+b.size := by
  apply Nat.size_le.mpr
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have ha' : 2^a.size ≤ 2^(a.size+b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' : 2^b.size ≤ 2^(a.size+b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^(1+a.size+b.size) = 2*2^(a.size+b.size) := by
    rw [show 1+a.size+b.size = 1+(a.size+b.size) by omega,pow_add]; rfl
  rw [he]
  omega

/-- Magnitude multiplication and sign XOR supply the actual integer product. -/
theorem binomial_int_mul_bits (a b : ℤ) :
    (binomialIntMulBits a b).1 = a*b ∧
    (binomialIntMulBits a b).1.natAbs.size ≤ a.natAbs.size+b.natAbs.size ∧
    (binomialIntMulBits a b).2 ≤ 11*(a.natAbs.size+b.natAbs.size)^2+1 := by
  obtain ⟨hv,_,hg⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_mul a.natAbs.bits b.natAbs.bits
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,Nat.size_eq_bits_len] at hv hg
  have he : (binomialIntMulBits a b).1 = a*b := by
    simp only [binomialIntMulBits,hv,signed_product,signed_abs]
  refine ⟨he,?_,?_⟩
  · rw [he,Int.natAbs_mul]; exact size_product _ _
  · change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul a.natAbs.bits b.natAbs.bits).2+1 ≤ _
    rw [hg]
    nlinarith

/-- The existing signed-list adder supplies the integer sum, including cancellation. -/
theorem binomial_int_add_bits (a b : ℤ) :
    (binomialIntAddBits a b).1 = a+b ∧
    (binomialIntAddBits a b).1.natAbs.size ≤ 1+a.natAbs.size+b.natAbs.size ∧
    (binomialIntAddBits a b).2 ≤ 1+11*max a.natAbs.size b.natAbs.size := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_add_bits (decide (a < 0)) (decide (b < 0)) a.natAbs.bits b.natAbs.bits
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,signed_abs,Nat.size_eq_bits_len] at h
  exact ⟨h.1,(Nat.size_le_size h.2.1).trans (size_sum _ _),h.2.2⟩

theorem binomial_int_sub_bits (a b : ℤ) :
    (binomialIntSubBits a b).1 = a-b ∧
    (binomialIntSubBits a b).1.natAbs.size ≤ 1+a.natAbs.size+b.natAbs.size ∧
    (binomialIntSubBits a b).2 ≤ 1+11*max a.natAbs.size b.natAbs.size := by
  simpa only [binomialIntSubBits,Int.natAbs_neg,sub_eq_add_neg] using binomial_int_add_bits a (-b)

/-- The four integers themselves, not only their decoded ratios, are preserved. -/
theorem binomial_scalar_assembly_computed (A B D N k : ℤ) :
    let W := 16+8*(A.natAbs.size+B.natAbs.size+D.natAbs.size+N.natAbs.size+k.natAbs.size)
    let r := binomialScalarAssemblyComputed A B D N k
    r.1 = ⟨2*(N+k)*A*N*D,2*(N+k)*B*N*D,
      ((N+k)*D)^2-(A^2+B^2)*N^2,((N+k)*D)^2+(A^2+B^2)*N^2⟩ ∧
    r.2 ≤ 13*(11*W^2+1)+4*(11*W+1) := by
  let W := 16+8*(A.natAbs.size+B.natAbs.size+D.natAbs.size+N.natAbs.size+k.natAbs.size)
  dsimp only [binomialScalarAssemblyComputed]
  generalize hs : binomialIntAddBits N k = s
  generalize hv : binomialIntMulBits s.1 D = v
  generalize hn : binomialIntMulBits N N = nn
  generalize ha : binomialIntMulBits A A = aa
  generalize hb : binomialIntMulBits B B = bb
  generalize hsq : binomialIntAddBits aa.1 bb.1 = sq
  generalize hw : binomialIntMulBits sq.1 nn.1 = w
  generalize hvv : binomialIntMulBits v.1 v.1 = vv
  generalize ht : binomialIntMulBits 2 s.1 = two
  generalize hax : binomialIntMulBits two.1 A = ax
  generalize han : binomialIntMulBits ax.1 N = an
  generalize hx : binomialIntMulBits an.1 D = x
  generalize hbx : binomialIntMulBits two.1 B = bx
  generalize hbn : binomialIntMulBits bx.1 N = bn
  generalize hy : binomialIntMulBits bn.1 D = y
  generalize hr : binomialIntSubBits vv.1 w.1 = r
  generalize hd : binomialIntAddBits vv.1 w.1 = den
  have st := binomial_int_add_bits N k
  have vt := binomial_int_mul_bits s.1 D
  have nt := binomial_int_mul_bits N N
  have aat := binomial_int_mul_bits A A
  have bt := binomial_int_mul_bits B B
  have sqt := binomial_int_add_bits aa.1 bb.1
  have wt := binomial_int_mul_bits sq.1 nn.1
  have vvt := binomial_int_mul_bits v.1 v.1
  have tt := binomial_int_mul_bits 2 s.1
  have axt := binomial_int_mul_bits two.1 A
  have ant := binomial_int_mul_bits ax.1 N
  have xt := binomial_int_mul_bits an.1 D
  have bxt := binomial_int_mul_bits two.1 B
  have bnt := binomial_int_mul_bits bx.1 N
  have yt := binomial_int_mul_bits bn.1 D
  have rt := binomial_int_sub_bits vv.1 w.1
  have dt := binomial_int_add_bits vv.1 w.1
  rw [hs] at st; rw [hv] at vt; rw [hn] at nt
  rw [ha] at aat; rw [hb] at bt; rw [hsq] at sqt
  rw [hw] at wt; rw [hvv] at vvt; rw [ht] at tt
  rw [hax] at axt; rw [han] at ant; rw [hx] at xt
  rw [hbx] at bxt; rw [hbn] at bnt; rw [hy] at yt
  rw [hr] at rt; rw [hd] at dt
  have sw := st.2.1; have vw := vt.2.1; have nw := nt.2.1
  have aw := aat.2.1; have bw := bt.2.1; have sqw := sqt.2.1
  have ww := wt.2.1; have vvw := vvt.2.1; have tw := tt.2.1
  have axw := axt.2.1; have anw := ant.2.1; have bxw := bxt.2.1; have bnw := bnt.2.1
  have htwo : (2 : ℤ).natAbs.size = 2 := by decide
  rw [htwo] at tw
  have mb {n g : ℕ} (hh : n ≤ W) (hg : g ≤ 11*n^2+1) : g ≤ 11*W^2+1 :=
    hg.trans (by gcongr)
  have ab {n g : ℕ} (hh : n ≤ W) (hg : g ≤ 1+11*n) : g ≤ 11*W+1 := by omega
  have sg := ab (by dsimp [W]; omega) st.2.2
  have vg := mb (by dsimp [W]; omega) vt.2.2
  have ng := mb (by dsimp [W]; omega) nt.2.2
  have ag := mb (by dsimp [W]; omega) aat.2.2
  have bg := mb (by dsimp [W]; omega) bt.2.2
  have sqg := ab (by dsimp [W]; omega) sqt.2.2
  have wg := mb (by dsimp [W]; omega) wt.2.2
  have vvg := mb (by dsimp [W]; omega) vvt.2.2
  have tg := mb (by rw [htwo]; dsimp [W]; omega) tt.2.2
  have axg := mb (by dsimp [W]; omega) axt.2.2
  have ang := mb (by dsimp [W]; omega) ant.2.2
  have xg := mb (by dsimp [W]; omega) xt.2.2
  have bxg := mb (by dsimp [W]; omega) bxt.2.2
  have bng := mb (by dsimp [W]; omega) bnt.2.2
  have yg := mb (by dsimp [W]; omega) yt.2.2
  have rg := ab (by dsimp [W]; omega) rt.2.2
  have dg := ab (by dsimp [W]; omega) dt.2.2
  constructor
  · simp only [xt.1,yt.1,rt.1,dt.1,ant.1,bnt.1,axt.1,bxt.1,tt.1,vvt.1,wt.1,
      sqt.1,aat.1,bt.1,nt.1,vt.1,st.1,pow_two]
  · change s.2+v.2+nn.2+aa.2+bb.2+sq.2+w.2+vv.2+two.2+ax.2+an.2+x.2+bx.2+bn.2+y.2+r.2+den.2 ≤ 13*(11*W^2+1)+4*(11*W+1)
    omega

end QuantumAlgorithmResearch.MultivarNorm
