module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketAssembly
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFloorDivision
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketRational
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Complete scalar-packet interior arithmetic

The normalized defect feeds the old floor/root, while raw cross-products feed the
original four unreduced output integers. Neither branch is a specification replay.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem nat_width (n : ℕ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (n : ℚ)).size ≤ n.size+1 := by
  by_cases hn : n = 0
  · subst n; norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]
  · have hp : 1 ≤ n := by omega
    simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight,max_eq_left hp]

private theorem root_width (p : ℚ) :
    (binomialRegisterRoot (binomialRatFloorDivided p).1).1.1.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size := by
  have hv := congrArg (fun r => r.1) (binomial_register_root (binomialRatFloorDivided p).1).1
  change (binomialRegisterRoot (binomialRatFloorDivided p).1).1.1 =
    (binomialBinarySqrt (binomialRatFloorDivided p).1).1 at hv
  rw [(binomial_binary_sqrt _).1] at hv
  rw [hv]
  exact (Nat.size_le_size (Nat.sqrt_le_self _)).trans
    ((binomial_rat_floor_divided p).2.1.trans (Nat.size_le_size (le_max_left _ _)))

private theorem widths (q : ℚ) : q.num.natAbs.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ∧
    q.den.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := ⟨Nat.size_le_size (le_max_left _ _),Nat.size_le_size (le_max_right _ _)⟩

/-- Entire scalar interior: same raw packet and root trace, with every surrounding arithmetic bill. -/
theorem binomial_scalar_packet_computed (c : ℚ × ℚ) (N : ℕ) :
    let W := 64+48*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size+N.size)
    let r := binomialScalarPacketComputed c N
    r.1 = (binomialRationalPacketDivided c N).1 ∧
    r.2.2 = (binomialRationalPacketDivided c N).2 ∧ r.2.1 ≤ binomialScalarOpGateCap W := by
  let W := 64+48*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size+N.size)
  dsimp only [binomialScalarPacketComputed]
  generalize ha : binomialIntMulBits c.1.num (c.2.den : ℤ) = a
  generalize hb : binomialIntMulBits c.2.num (c.1.den : ℤ) = b
  generalize hd : binomialIntMulBits (c.1.den : ℤ) (c.2.den : ℤ) = d
  generalize hx : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.1 c.1 = xx
  generalize hy : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits c.2 c.2 = yy
  generalize hsq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits xx.1 yy.1 = sq
  generalize he : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits 1 sq.1 = defect
  generalize hn : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (N : ℚ) (N : ℚ) = nn
  generalize hp : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits defect.1 nn.1 = p
  generalize hf : binomialRatFloorDivided p.1 = f
  generalize hk : binomialRegisterRoot f.1 = k
  generalize ho : binomialScalarAssemblyComputed a.1 b.1 d.1 (N : ℤ) (k.1.1 : ℤ) = out
  have aat := binomial_int_mul_bits c.1.num (c.2.den : ℤ)
  have bt := binomial_int_mul_bits c.2.num (c.1.den : ℤ)
  have dt := binomial_int_mul_bits (c.1.den : ℤ) (c.2.den : ℤ)
  have xt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits c.1 c.1
  have yt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits c.2 c.2
  have sqt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits xx.1 yy.1
  have et := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits 1 sq.1
  have nt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits (N : ℚ) (N : ℚ)
  have pt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits defect.1 nn.1
  have ot := binomial_scalar_assembly_computed a.1 b.1 d.1 (N : ℤ) (k.1.1 : ℤ)
  rw [ha] at aat; rw [hb] at bt; rw [hd] at dt
  rw [hx] at xt; rw [hy] at yt; rw [hsq] at sqt
  rw [he] at et; rw [hn] at nt; rw [hp] at pt; rw [ho] at ot
  have pv : p.1 = (1-rationalBinomialComplexSquare c)*(N : ℚ)^2 := by
    rw [pt.1,et.1,sqt.1,xt.1,yt.1,nt.1]
    simp only [rationalBinomialComplexSquare,pow_two]
  have kw := root_width p.1
  rw [hf,hk] at kw
  have h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have nqw := nat_width N
  have c1w := widths c.1
  have c2w := widths c.2
  have aw := aat.2.1; have bw := bt.2.1; have dw := dt.2.1
  simp only [Int.natAbs_natCast] at aw bw dw
  have xw := xt.2.1; have yw := yt.2.1; have sqw := sqt.2.1
  have ew := et.2.1; rw [h1] at ew
  have nw := nt.2.1; have pw := pt.2.1
  have mb {n g : ℕ} (hh : n ≤ W) (hg : g ≤ 11*n^2+1) : g ≤ 11*W^2+1 :=
    hg.trans (by gcongr)
  have ag := mb (by simp only [Int.natAbs_natCast]; dsimp [W]; omega) aat.2.2
  have bg := mb (by simp only [Int.natAbs_natCast]; dsimp [W]; omega) bt.2.2
  have dg := mb (by simp only [Int.natAbs_natCast]; dsimp [W]; omega) dt.2.2
  have pm {n : ℕ} (h : n ≤ W) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap n ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := by
    unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap; gcongr
  have am {n : ℕ} (h : n ≤ W) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap n ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := by
    unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap; gcongr
  have xg := xt.2.2.trans (pm (by dsimp [W]; omega))
  have yg := yt.2.2.trans (pm (by dsimp [W]; omega))
  have sqg := sqt.2.2.trans (am (by dsimp [W]; omega))
  have eg := et.2.2.trans (am (by rw [h1]; dsimp [W]; omega))
  have ng := nt.2.2.trans (pm (by dsimp [W]; omega))
  have pg := pt.2.2.trans (pm (by dsimp [W]; omega))
  have ow : 16+8*(a.1.natAbs.size+b.1.natAbs.size+d.1.natAbs.size+
      (N : ℤ).natAbs.size+(k.1.1 : ℤ).natAbs.size) ≤ W := by
    simp only [Int.natAbs_natCast]
    dsimp [W]
    omega
  have og : out.2 ≤ 13*(11*W^2+1)+4*(11*W+1) := ot.2.trans (by gcongr)
  refine ⟨?_,?_,?_⟩
  · rw [ot.1,aat.1,bt.1,dt.1]
    simp only [binomialRationalPacketDivided,binomialIntegerPacketDivided,
      binomialFloorRootDivided,binomial_rational_common]
    rw [← pv,hf,hk]
    simp only [Nat.cast_mul]
  · simp only [binomialRationalPacketDivided,binomialIntegerPacketDivided,
      binomialFloorRootDivided,binomial_rational_common]
    rw [← pv,hf,hk]
  · change a.2+b.2+d.2+xx.2+yy.2+sq.2+defect.2+nn.2+p.2+out.2 ≤ binomialScalarOpGateCap W
    unfold binomialScalarOpGateCap
    omega

end QuantumAlgorithmResearch.MultivarNorm
