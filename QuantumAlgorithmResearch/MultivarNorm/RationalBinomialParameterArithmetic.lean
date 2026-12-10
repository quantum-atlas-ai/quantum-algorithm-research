module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialParameterData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFloorDivision
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialAddData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSignedData
/-! # All rational operations from norm enclosures to the three scalar inputs

The amplitude floor and root retain their earlier bills. The returned coupling
is computed by this run, including the totalized zero-defect branch.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem nat_width (n : ℕ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (n : ℚ)).size ≤ n.size+1 := by
  by_cases hn : n = 0
  · subst n; norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]
  · have hp : 1 ≤ n := Nat.pos_of_ne_zero hn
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

/-- The nineteen actual rational operations preserve every scalar input and the amplitude root trace. -/
theorem binomial_parameters_computed (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) :
    let W := 32+6*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z).size+
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size+N.size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size+
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size)
    let β := rationalBinomialScale D Z ε
    let T := binomialSqrtDownDivided (1-|D|/β) N
    let r := binomialParametersComputed d z D Z ε N
    r.1 = (binomialParameterReference d z D Z ε N,T.1.2) ∧ r.2.2 = T.2 ∧
      r.1.1.heightBits ≤ W ∧ r.2.1 ≤ binomialParameterOpGateCap W := by
  let W := 32+6*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z).size+
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size+N.size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size+
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size)
  dsimp only [binomialParametersComputed]
  generalize he : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits 1 ε = e
  generalize hh : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits |Z| 2 = h
  generalize hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits |D| h.1 = s
  generalize hb : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits e.1 s.1 = b
  generalize ha : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits |D| b.1 = a
  generalize hq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits 1 a.1 = q
  generalize hnn : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (N : ℚ) (N : ℚ) = nn
  generalize hp : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits q.1 nn.1 = p
  generalize hf : binomialRatFloorDivided p.1 = f
  generalize hr : binomialRegisterRoot f.1 = r
  generalize ht : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (r.1.1 : ℚ) (N : ℚ) = t
  generalize htt : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits t.1 t.1 = tt
  generalize hb2 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits 2 b.1 = b2
  generalize hv : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits b2.1 tt.1 = v
  generalize hd1 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d.1 b.1 = d1
  generalize hd2 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d.2 b.1 = d2
  generalize hu1 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits z.1 v.1 = u1
  generalize hu2 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits z.2 v.1 = u2
  generalize hj : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits 1 tt.1 = j
  generalize hc1 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d1.1 j.1 = c1
  generalize hc2 : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d2.1 j.1 = c2
  have se := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits 1 ε
  have sh := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits |Z| 2
  have ss := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits |D| h.1
  have sb := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits e.1 s.1
  have sa := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits |D| b.1
  have sq := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits 1 a.1
  have snn := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits (N : ℚ) (N : ℚ)
  have sp := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits q.1 nn.1
  have st := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits (r.1.1 : ℚ) (N : ℚ)
  have stt := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits t.1 t.1
  have sb2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits 2 b.1
  have sv := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits b2.1 tt.1
  have sd1 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits d.1 b.1
  have sd2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits d.2 b.1
  have su1 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits z.1 v.1
  have su2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits z.2 v.1
  have sj := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits 1 tt.1
  have sc1 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits d1.1 j.1
  have sc2 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits d2.1 j.1
  rw [he] at se
  rw [hh] at sh
  rw [hs] at ss
  rw [hb] at sb
  rw [ha] at sa
  rw [hq] at sq
  rw [hnn] at snn
  rw [hp] at sp
  rw [ht] at st
  rw [htt] at stt
  rw [hb2] at sb2
  rw [hv] at sv
  rw [hd1] at sd1
  rw [hd2] at sd2
  rw [hu1] at su1
  rw [hu2] at su2
  rw [hj] at sj
  rw [hc1] at sc1
  rw [hc2] at sc2
  have vb : b.1 = rationalBinomialScale D Z ε := by
    rw [sb.1,se.1,ss.1,sh.1]
    rfl
  have vp : p.1 = (1-|D|/rationalBinomialScale D Z ε)*(N : ℚ)^2 := by
    rw [sp.1,sq.1,sa.1,vb,snn.1,pow_two]
  have vt : t.1 = (binomialSqrtDownDivided (1-|D|/rationalBinomialScale D Z ε) N).1.1 := by
    rw [st.1,← hr,← hf,vp]
    rfl
  have vu1 : u1.1 = z.1/(2*b.1*t.1^2) := by rw [su1.1,sv.1,sb2.1,stt.1,pow_two]
  have vu2 : u2.1 = z.2/(2*b.1*t.1^2) := by rw [su2.1,sv.1,sb2.1,stt.1,pow_two]
  have vc1 : c1.1 = (d.1/b.1)/(1-t.1^2) := by rw [sc1.1,sd1.1,sj.1,stt.1,pow_two]
  have vc2 : c2.1 = (d.2/b.1)/(1-t.1^2) := by rw [sc2.1,sd2.1,sj.1,stt.1,pow_two]
  have h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have h2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (2 : ℚ)).size = 2 := by decide
  have nh := nat_width N
  have rh := root_width p.1
  rw [hf,hr] at rh
  have ew := se.2.1
  have hw := sh.2.1
  have sw := ss.2.1
  have bw := sb.2.1
  have aw := sa.2.1
  have qw := sq.2.1
  simp only [h1,h2,abs_height] at ew hw sw aw qw
  have nnw := snn.2.1
  have pw := sp.2.1
  have tw := st.2.1
  have ttw := stt.2.1
  have b2w := sb2.2.1
  rw [h2] at b2w
  have vw := sv.2.1
  have d1w := sd1.2.1
  have d2w := sd2.2.1
  have u1w := su1.2.1
  have u2w := su2.2.1
  have jw := sj.2.1
  rw [h1] at jw
  have c1w := sc1.2.1
  have c2w := sc2.2.1
  have eg : e.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := se.2.2.trans
    (add_cap_mono (by rw [h1]; dsimp [W]; omega))
  have hg : h.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sh.2.2.trans
    (op_cap_mono (by rw [h2,abs_height]; dsimp [W]; omega))
  have sg : s.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := ss.2.2.trans
    (add_cap_mono (by rw [abs_height]; dsimp [W]; omega))
  have bg : b.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sb.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have ag : a.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sa.2.2.trans
    (op_cap_mono (by rw [abs_height]; dsimp [W]; omega))
  have qg : q.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := sq.2.2.trans
    (add_cap_mono (by rw [h1]; dsimp [W]; omega))
  have nng : nn.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := snn.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have pg : p.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sp.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have tg : t.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := st.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have ttg : tt.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := stt.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have b2g : b2.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sb2.2.2.trans
    (op_cap_mono (by rw [h2]; dsimp [W]; omega))
  have vg : v.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sv.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have d1g : d1.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sd1.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have d2g : d2.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sd2.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have u1g : u1.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := su1.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have u2g : u2.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := su2.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have jg : j.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap W := sj.2.2.trans
    (add_cap_mono (by rw [h1]; dsimp [W]; omega))
  have c1g : c1.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sc1.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  have c2g : c2.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := sc2.2.2.trans (op_cap_mono (by dsimp [W]; omega))
  refine ⟨?_,?_,?_,?_⟩
  · rw [sd1.1,sd2.1,vu1,vu2,vc1,vc2,vb,vt,← hr,← hf,vp]
    rfl
  · rw [← hr,← hf,vp]
    rfl
  · change (BinomialParameterValues.mk b.1 t.1 (d1.1,d2.1) (u1.1,u2.1) (c1.1,c2.1)).heightBits ≤ W
    simp only [BinomialParameterValues.heightBits,max_le_iff]
    dsimp [W]
    omega
  · change e.2+h.2+s.2+b.2+a.2+q.2+nn.2+p.2+t.2+tt.2+b2.2+v.2+
      d1.2+d2.2+u1.2+u2.2+j.2+c1.2+c2.2 ≤ binomialParameterOpGateCap W
    unfold binomialParameterOpGateCap
    omega

end QuantumAlgorithmResearch.MultivarNorm
