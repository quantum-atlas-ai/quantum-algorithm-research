module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNormData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFloorDivision
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialAddData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSignedData
/-! # Complete rational arithmetic in a coefficient norm enclosure

The old Boolean floor and register root bills are unchanged. Every surrounding
rational addition, product and quotient supplies its actual charged output.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem nat_width (n : ℕ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (n : ℚ)).size ≤ n.size+1 := by
  by_cases hn : n = 0
  · subst n; norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]
  · have hp : 1 ≤ n := by omega
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_eq_left hp]
    omega

private theorem abs_height (q : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight |q| = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]

private theorem root_width (p : ℚ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ((binomialRegisterRoot (binomialRatFloorDivided p).1).1.1 : ℚ)).size ≤
      1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size := by
  have hv := congrArg (fun r => r.1) (binomial_register_root (binomialRatFloorDivided p).1).1
  change (binomialRegisterRoot (binomialRatFloorDivided p).1).1.1 =
    (binomialBinarySqrt (binomialRatFloorDivided p).1).1 at hv
  rw [(binomial_binary_sqrt _).1] at hv
  have hn := Nat.size_le_size (Nat.sqrt_le_self (binomialRatFloorDivided p).1)
  have hf := (binomial_rat_floor_divided p).2.1
  have hp := Nat.size_le_size (le_max_left p.num.natAbs p.den)
  have hc := nat_width (binomialRegisterRoot (binomialRatFloorDivided p).1).1.1
  rw [hv] at hc
  rw [hv]
  change p.num.natAbs.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size at hp
  omega

private theorem add_cap_mono {a b : ℕ} (h : a ≤ b) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap a ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap b := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap
  gcongr

private theorem op_cap_mono {a b : ℕ} (h : a ≤ b) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap a ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap b := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap
  gcongr

/-- The entire norm enclosure has the same output and floor/root trace, even at a zero grid. -/
theorem binomial_complex_upper_computed (c : ℚ × ℚ) (N : ℕ) :
    let W := 12+6*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size+N.size)
    let r := binomialComplexUpperComputed c N
    r.1 = (binomialComplexUpperAtGrid c N).1 ∧
    r.2.2 = (binomialComplexUpperAtGrid c N).2 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1.1).size ≤ W ∧ r.2.1 ≤ binomialNormOpGateCap W := by
  let W := 12+6*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size+N.size)
  dsimp only [binomialComplexUpperComputed]
  generalize hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits |c.1| |c.2| = s
  generalize hx : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.1 c.1 = x
  generalize hy : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.2 c.2 = y
  generalize hsq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits x.1 y.1 = sq
  generalize hss : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits s.1 s.1 = ss
  generalize hq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits sq.1 ss.1 = q
  generalize hnn : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (N : ℚ) (N : ℚ) = nn
  generalize hp : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits q.1 nn.1 = p
  generalize hf : binomialRatFloorDivided p.1 = f
  generalize hr : binomialRegisterRoot f.1 = r
  generalize hlo : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (r.1.1 : ℚ) (N : ℚ) = lo
  generalize hi : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits 1 (N : ℚ) = inv
  generalize hu : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits lo.1 inv.1 = up
  generalize hv : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits s.1 up.1 = v
  have st := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits |c.1| |c.2|
  have xt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits c.1 c.1
  have yt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits c.2 c.2
  have sqt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits x.1 y.1
  have sst := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits s.1 s.1
  have qt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits sq.1 ss.1
  have nnt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits (N : ℚ) (N : ℚ)
  have pt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits q.1 nn.1
  have lt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits (r.1.1 : ℚ) (N : ℚ)
  have it := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits 1 (N : ℚ)
  have ut := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits lo.1 inv.1
  have vt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits s.1 up.1
  rw [hs] at st
  rw [hx] at xt
  rw [hy] at yt
  rw [hsq] at sqt
  rw [hss] at sst
  rw [hq] at qt
  rw [hnn] at nnt
  rw [hp] at pt
  rw [hlo] at lt
  rw [hi] at it
  rw [hu] at ut
  rw [hv] at vt
  have pv : p.1 = rationalBinomialComplexSquare c/rationalBinomialComplexSize c^2*(N : ℚ)^2 := by
    rw [pt.1,qt.1,sqt.1,sst.1,xt.1,yt.1,st.1,nnt.1]
    simp only [rationalBinomialComplexSquare,rationalBinomialComplexSize,pow_two]
  have vv : v.1 = rationalBinomialComplexSize c*((r.1.1 : ℚ)/N+1/N) := by
    rw [vt.1,ut.1,lt.1,it.1,st.1]
    rfl
  have rwid := root_width p.1
  rw [hf,hr] at rwid
  have nw := nat_width N
  have h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have sw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight s.1).size ≤ 1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size := by
    simpa only [abs_height] using st.2.1
  have xw := xt.2.1
  have yw := yt.2.1
  have sqw := sqt.2.1
  have ssw := sst.2.1
  have qw := qt.2.1
  have nnw := nnt.2.1
  have pw := pt.2.1
  have lw := lt.2.1
  have iw := it.2.1
  rw [h1] at iw
  have uw := ut.2.1
  have vw := vt.2.1
  have sg : s.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := st.2.2.trans
    (add_cap_mono (by rw [abs_height,abs_height]; dsimp [W]; omega))
  have xg : x.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := xt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have yg : y.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := yt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have sqg : sq.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := sqt.2.2.trans (add_cap_mono (by dsimp [W]; omega))
  have ssg : ss.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sst.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have qg : q.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := qt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have nng : nn.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := nnt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have pg : p.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := pt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have lg : lo.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := lt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have ig : inv.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := it.2.2.trans
    (op_cap_mono (by rw [h1]; dsimp [W]; omega))
  have ug : up.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := ut.2.2.trans (add_cap_mono (by dsimp [W]; omega))
  have vg : v.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := vt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  refine ⟨?_,?_,?_,?_⟩
  · rw [vv,← hr,← hf,pv]
    rfl
  · rw [← hr,← hf,pv]
    rfl
  · change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight v.1).size ≤ W
    dsimp [W]
    omega
  · change s.2+x.2+y.2+sq.2+ss.2+q.2+nn.2+p.2+lo.2+inv.2+up.2+v.2 ≤ binomialNormOpGateCap W
    unfold binomialNormOpGateCap
    omega

end QuantumAlgorithmResearch.MultivarNorm
