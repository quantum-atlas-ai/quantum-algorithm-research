import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PiBinaryPrecomputeData
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
set_option backward.isDefEq.respectTransparency false
/-! Exact binary Machin values and their explicit classical scan fees. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] gaussianSignedMul q1PiBinaryAtan q1PiBinaryPrecompute q1AngleLiteralBinaryPrecompute

private theorem pb_mul_nat (a b : ℕ) :
    (gaussianSignedMul (a:ℤ) (b:ℤ)).value.natAbs=a*b := by
  rw [(gaussian_signed_mul_certificate _ _).1,←Int.natCast_mul,Int.natAbs_natCast]
private theorem pb_nat_bits (x y a b : ℕ) (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x*y).size ≤ a+b := by
  have h := gaussian_integer_mul_bits (x:ℤ) (y:ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h
private theorem pb_size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem pb_mul_charge (x y : ℤ) (W : ℕ) (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
    (gaussianSignedMul x y).charge ≤ 64*(2*W+2)^2 :=
  (gaussian_signed_mul_certificate x y).2.2.trans
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2))
private theorem pb_scan_sum (xs : List ℤ) (W : ℕ) :
    (∀ z ∈ xs, z.natAbs.size ≤ W) → (xs.map (fun z => z.natAbs.size+1)).sum ≤ xs.length*(W+1) := by
  induction xs with
  | nil => intro _; simp
  | cons z zs ih =>
    intro hw
    have hz := hw z (by simp)
    have ht := ih (fun y hy => hw y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith
private theorem pb_primitive_charge (xs : List ℤ) (W : ℕ) (hw : ∀ z ∈ xs, z.natAbs.size ≤ W) :
    q1PiBinaryPrimitiveCharge xs ≤ 16*xs.length*(W+1)+16 := by
  have h := Nat.add_le_add_right (Nat.mul_le_mul_left 16 (pb_scan_sum xs W hw)) 16
  simpa only [q1PiBinaryPrimitiveCharge,mul_assoc] using h

theorem q1_pi_binary_atan_value (D n : ℕ) :
    (q1PiBinaryAtan D n).value=gaussianAtanIntegerRun D n := by
  induction n with
  | zero => unfold q1PiBinaryAtan gaussianAtanIntegerRun; rfl
  | succ j ih =>
    have ho : (2*(j:ℤ)).natAbs=2*j := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      rfl
    rw [q1PiBinaryAtan,gaussianAtanIntegerRun]
    simp only [q1PiBinaryAtanStep,ih,(gaussian_signed_mul_certificate _ _).1,←Int.natCast_mul,Int.natAbs_natCast,ho]

private theorem pb_counters (D n : ℕ) :
    (gaussianAtanIntegerRun D n).multiplications=7*n ∧ (gaussianAtanIntegerRun D n).additions=n := by
  induction n with
  | zero => constructor <;> rfl
  | succ j ih =>
    simp only [gaussianAtanIntegerRun,ih.1,ih.2,Nat.mul_add,mul_one,and_self]

theorem q1_pi_binary_precompute_value (q : ℕ) :
    (q1PiBinaryPrecompute q).value=gaussianIntegerPi q := by
  unfold q1PiBinaryPrecompute gaussianIntegerPi
  simp only [q1_pi_binary_atan_value,(gaussian_signed_mul_certificate _ _).1,←Int.natCast_mul,Int.natAbs_natCast]

theorem q1_angle_literal_binary_value (N q : ℕ) :
    let r := q1AngleLiteralBinaryPrecompute N q
    r.numerator=(gaussianIntegerPi q).numerator ∧
      r.denominator=(gaussianIntegerPi q).denominator*N := by
  unfold q1AngleLiteralBinaryPrecompute
  dsimp only
  rw [q1_pi_binary_precompute_value]
  exact ⟨rfl,pb_mul_nat _ _⟩

theorem q1_angle_literal_binary_consumer (N n q : ℕ) :
    let r := q1AngleLiteralBinaryPrecompute N q
    let w := q1AngleWordMagnitudeWidth N n q
    let R := q1AngleWordDivWidth N n q q
    r.numerator.natAbs.size ≤ w ∧ r.denominator.size ≤ w ∧
      q1AngleWordLiteral n w r.numerator=q1AngleWordLiteral n w (gaussianIntegerPi q).numerator ∧
      q1AngleWordLiteral n R (r.denominator:ℤ)=
        q1AngleWordLiteral n R (((gaussianIntegerPi q).denominator*N:ℕ):ℤ) := by
  have hv := q1_angle_literal_binary_value N q
  dsimp only at hv ⊢
  refine ⟨?_,?_,?_,?_⟩
  · rw [hv.1]
    unfold q1AngleWordMagnitudeWidth
    omega
  · rw [hv.2]
    unfold q1AngleWordMagnitudeWidth
    omega
  · exact congrArg (q1AngleWordLiteral n (q1AngleWordMagnitudeWidth N n q)) hv.1
  · exact congrArg (fun v : ℕ => q1AngleWordLiteral n (q1AngleWordDivWidth N n q q) (v:ℤ)) hv.2

private theorem pb_nat_cast_bits (m W : ℕ) (h : m.size ≤ W) : (m:ℤ).natAbs.size ≤ W := by
  simpa only [Int.natAbs_natCast] using h
private theorem pb_eight_price (S a b c d e f g h p : ℕ) (hs : 1 ≤ S)
    (ha : a ≤ 64*(2*S+2)^2) (hb : b ≤ 64*(2*S+2)^2)
    (hc : c ≤ 64*(2*S+2)^2) (hd : d ≤ 64*(2*S+2)^2)
    (he : e ≤ 64*(2*S+2)^2) (hf : f ≤ 64*(2*S+2)^2)
    (hg : g ≤ 64*(2*S+2)^2) (hh : h ≤ 64*(2*S+2)^2)
    (hp : p ≤ 400*(S+1)+16) : a+b+c+d+e+f+g+h+p ≤ 32768*S^2 := by
  have hs2 : S ≤ S^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left S hs
  have h12 := hs.trans hs2
  nlinarith only [ha,hb,hc,hd,he,hf,hg,hh,hp,hs2,h12]

private theorem pb_atan_step_charge (D j n : ℕ) (hj : j<n) :
    (q1PiBinaryAtanStep D j (q1PiBinaryAtan D j)).charge ≤ (q1PiBinaryAtan D j).charge+
      32768*(gaussianAtanBits D n+D.size+n.size+32)^2 := by
  let b := gaussianAtanIntegerRun D j
  let S := gaussianAtanBits D n+D.size+n.size+32
  have hs32 : 32 ≤ S := by dsimp only [S]; omega
  have hwS : gaussianAtanBits D n ≤ S := by dsimp only [S]; omega
  have get (z : ℤ) (hz : z ∈ gaussianAtanIntegerWork D j) : z.natAbs.size ≤ S :=
    ((gaussian_atan_integer_work_bits D n).2 j hj z hz).trans hwS
  have hD : D.size ≤ S := by dsimp only [S]; omega
  have hjSize : j.size ≤ n.size := Nat.size_le_size hj.le
  have hj1Size : (j+1).size ≤ n.size := Nat.size_le_size (by omega)
  have hjS : j.size ≤ S := by dsimp only [S]; omega
  have hj1S : (j+1).size ≤ S := by dsimp only [S]; omega
  have w_odd : (2*j+1:ℕ).size ≤ S := by
    have h := get ((2*j+1:ℕ):ℤ) (by simp [gaussianAtanIntegerWork])
    simpa only [Int.natAbs_natCast] using h
  have w_square : (D*D:ℕ).size ≤ S := by
    have h := get ((D*D:ℕ):ℤ) (by simp [gaussianAtanIntegerWork])
    simpa only [Int.natAbs_natCast] using h
  have w_scale : (D*D*(2*j+1):ℕ).size ≤ S := by
    have h := get ((D*D*(2*j+1):ℕ):ℤ) (by simp [gaussianAtanIntegerWork])
    simpa only [Int.natAbs_natCast] using h
  have w_weight : b.weight.size ≤ S := by
    have h := get (b.weight:ℤ) (by simp [gaussianAtanIntegerWork,b])
    simpa only [Int.natAbs_natCast] using h
  have w_den : b.denominator.size ≤ S := by
    have h := get (b.denominator:ℤ) (by simp [gaussianAtanIntegerWork,b])
    simpa only [Int.natAbs_natCast] using h
  have w_num : (b.numerator).natAbs.size ≤ S :=
    get (b.numerator) (by simp [gaussianAtanIntegerWork,b])
  have w_sign : (b.sign).natAbs.size ≤ S :=
    get (b.sign) (by simp [gaussianAtanIntegerWork,b])
  have w_term : (D*b.weight:ℕ).size ≤ S := by
    have h := get ((D*b.weight:ℕ):ℤ) (by simp [gaussianAtanIntegerWork,b])
    simpa only [Int.natAbs_natCast] using h
  have w_newWeight : ((2*j+1)*b.weight:ℕ).size ≤ S := by
    have h := get (((2*j+1)*b.weight:ℕ):ℤ) (by simp [gaussianAtanIntegerWork,b])
    simpa only [Int.natAbs_natCast] using h
  have w_newDen : (D*D*(2*j+1)*b.denominator:ℕ).size ≤ S := by
    have h := get ((D*D*(2*j+1)*b.denominator:ℕ):ℤ) (by simp [gaussianAtanIntegerWork,b])
    simpa only [Int.natAbs_natCast] using h
  have w_signedTerm : (b.sign*((D*b.weight:ℕ):ℤ)).natAbs.size ≤ S :=
    get (b.sign*((D*b.weight:ℕ):ℤ)) (by simp [gaussianAtanIntegerWork,b])
  have w_scaledNum : (((D*D*(2*j+1):ℕ):ℤ)*b.numerator).natAbs.size ≤ S :=
    get (((D*D*(2*j+1):ℕ):ℤ)*b.numerator) (by simp [gaussianAtanIntegerWork,b])
  have w_newNum : (((D*D*(2*j+1):ℕ):ℤ)*b.numerator+b.sign*((D*b.weight:ℕ):ℤ)).natAbs.size ≤ S :=
    get (((D*D*(2*j+1):ℕ):ℤ)*b.numerator+b.sign*((D*b.weight:ℕ):ℤ)) (by simp [gaussianAtanIntegerWork,b])
  have hm : b.multiplications=7*j := (pb_counters D j).1
  have ha : b.additions=j := (pb_counters D j).2
  have hm1 : b.multiplications+7=7*(j+1) := by rw [hm]; omega
  have ha1 : b.additions+1=j+1 := by rw [ha]
  have hM : b.multiplications.size ≤ S := by
    rw [hm]
    exact (pb_nat_bits 7 j 3 n.size (by decide) hjSize).trans (by dsimp only [S]; omega)
  have hM1 : (b.multiplications+7).size ≤ S := by
    rw [hm1]
    exact (pb_nat_bits 7 (j+1) 3 n.size (by decide) hj1Size).trans (by dsimp only [S]; omega)
  have hA : b.additions.size ≤ S := by rw [ha]; exact hjS
  have hA1 : (b.additions+1).size ≤ S := by rw [ha1]; exact hj1S
  let op := gaussianSignedMul 2 (j:ℤ)
  let odd := op.value.natAbs+1
  let square := gaussianSignedMul (D:ℤ) (D:ℤ)
  let scale := gaussianSignedMul (square.value.natAbs:ℤ) (odd:ℤ)
  let term := gaussianSignedMul (D:ℤ) (b.weight:ℤ)
  let weight := gaussianSignedMul (odd:ℤ) (b.weight:ℤ)
  let den := gaussianSignedMul (scale.value.natAbs:ℤ) (b.denominator:ℤ)
  let signedTerm := gaussianSignedMul b.sign (term.value.natAbs:ℤ)
  let scaledNum := gaussianSignedMul (scale.value.natAbs:ℤ) b.numerator
  let num := scaledNum.value+signedTerm.value
  have vop : op.value.natAbs=2*j := pb_mul_nat 2 j
  have vo : odd=2*j+1 := by dsimp only [odd]; rw [vop]
  have vs : square.value.natAbs=D*D := pb_mul_nat D D
  have vc : scale.value.natAbs=D*D*(2*j+1) := by
    dsimp only [scale]
    rw [pb_mul_nat,vs,vo]
  have vt : term.value.natAbs=D*b.weight := pb_mul_nat D b.weight
  have vw : weight.value.natAbs=(2*j+1)*b.weight := by dsimp only [weight]; rw [pb_mul_nat,vo]
  have vd : den.value.natAbs=D*D*(2*j+1)*b.denominator := by dsimp only [den]; rw [pb_mul_nat,vc]
  have vst : signedTerm.value=b.sign*((D*b.weight:ℕ):ℤ) := by
    dsimp only [signedTerm]
    rw [(gaussian_signed_mul_certificate _ _).1,vt]
  have vsn : scaledNum.value=((D*D*(2*j+1):ℕ):ℤ)*b.numerator := by
    dsimp only [scaledNum]
    rw [(gaussian_signed_mul_certificate _ _).1,vc]
  have hOp : op.value.natAbs.size ≤ S := by
    rw [vop]
    exact (Nat.size_le_size (show 2*j ≤ 2*j+1 by omega)).trans w_odd
  have hOdd : odd.size ≤ S := by rw [vo]; exact w_odd
  have hSquare : square.value.natAbs.size ≤ S := by rw [vs]; exact w_square
  have hScale : scale.value.natAbs.size ≤ S := by rw [vc]; exact w_scale
  have hTerm : term.value.natAbs.size ≤ S := by rw [vt]; exact w_term
  have hWeight : weight.value.natAbs.size ≤ S := by rw [vw]; exact w_newWeight
  have hDen : den.value.natAbs.size ≤ S := by rw [vd]; exact w_newDen
  have hST : signedTerm.value.natAbs.size ≤ S := by rw [vst]; exact w_signedTerm
  have hSN : scaledNum.value.natAbs.size ≤ S := by rw [vsn]; exact w_scaledNum
  have hNum : num.natAbs.size ≤ S := by dsimp only [num]; rw [vsn,vst]; exact w_newNum
  have hNeg : (-b.sign).natAbs.size ≤ S := by simpa only [Int.natAbs_neg] using w_sign
  have hOne : (1:ℤ).natAbs.size ≤ S := by change 1 ≤ S; omega
  have hTwo : (2:ℤ).natAbs.size ≤ S := by change 2 ≤ S; omega
  have hSeven : (7:ℤ).natAbs.size ≤ S := by change 3 ≤ S; omega
  have DI := pb_nat_cast_bits D S hD
  have JI := pb_nat_cast_bits j S hjS
  have J1I := pb_nat_cast_bits (j+1) S hj1S
  have OI := pb_nat_cast_bits odd S hOdd
  have SQI := pb_nat_cast_bits square.value.natAbs S hSquare
  have SCI := pb_nat_cast_bits scale.value.natAbs S hScale
  have TI := pb_nat_cast_bits term.value.natAbs S hTerm
  have WI := pb_nat_cast_bits b.weight S w_weight
  have DENI := pb_nat_cast_bits b.denominator S w_den
  have MI := pb_nat_cast_bits b.multiplications S hM
  have AI := pb_nat_cast_bits b.additions S hA
  have M1I := pb_nat_cast_bits (b.multiplications+7) S hM1
  have A1I := pb_nat_cast_bits (b.additions+1) S hA1
  let xs : List ℤ :=
    [(D:ℤ),(j:ℤ),((j+1:ℕ):ℤ),2,1,7,op.value,(odd:ℤ),square.value,scale.value,
      (b.weight:ℤ),(b.denominator:ℤ),b.numerator,b.sign,
      term.value,weight.value,den.value,signedTerm.value,scaledNum.value,num,-b.sign,
      (b.multiplications:ℤ),(b.additions:ℤ),
      ((b.multiplications+7:ℕ):ℤ),((b.additions+1:ℕ):ℤ)]
  have hxs : ∀ z ∈ xs, z.natAbs.size ≤ S := by
    intro z hz
    dsimp only [xs] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hp := pb_primitive_charge xs S hxs
  norm_num only [List.length_cons,List.length_nil] at hp
  have hc1 : op.charge ≤ 64*(2*S+2)^2 := pb_mul_charge 2 (j:ℤ) S hTwo JI
  have hc2 : square.charge ≤ 64*(2*S+2)^2 := pb_mul_charge (D:ℤ) (D:ℤ) S DI DI
  have hc3 : scale.charge ≤ 64*(2*S+2)^2 := pb_mul_charge _ _ S SQI OI
  have hc4 : term.charge ≤ 64*(2*S+2)^2 := pb_mul_charge _ _ S DI WI
  have hc5 : weight.charge ≤ 64*(2*S+2)^2 := pb_mul_charge _ _ S OI WI
  have hc6 : den.charge ≤ 64*(2*S+2)^2 := pb_mul_charge _ _ S SCI DENI
  have hc7 : signedTerm.charge ≤ 64*(2*S+2)^2 := pb_mul_charge _ _ S w_sign TI
  have hc8 : scaledNum.charge ≤ 64*(2*S+2)^2 := pb_mul_charge _ _ S SCI w_num
  have hs1 : 1 ≤ S := by omega
  have hall := pb_eight_price S _ _ _ _ _ _ _ _ _ hs1 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hp
  unfold q1PiBinaryAtanStep
  simp only [q1_pi_binary_atan_value]
  change (q1PiBinaryAtan D j).charge+op.charge+square.charge+scale.charge+term.charge+
    weight.charge+den.charge+signedTerm.charge+scaledNum.charge+q1PiBinaryPrimitiveCharge xs ≤
      (q1PiBinaryAtan D j).charge+32768*S^2
  omega

theorem q1_pi_binary_atan_resources (D n : ℕ) :
    (q1PiBinaryAtan D n).charge ≤ q1PiBinaryAtanChargeBound D n := by
  let S := gaussianAtanBits D n+D.size+n.size+32
  let K := 32768*S^2
  have hs1 : 1 ≤ S := by dsimp only [S]; omega
  have hsD : D.size+1 ≤ S := by dsimp only [S]; omega
  have hs2 : S ≤ S^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left S hs1
  have hbase : 16*(D.size+1)+64 ≤ K := by
    dsimp only [K]
    nlinarith only [hs1,hsD,hs2]
  have hprefix : ∀ j : ℕ, j ≤ n → (q1PiBinaryAtan D j).charge ≤ (j+1)*K := by
    intro j
    induction j with
    | zero => intro _; unfold q1PiBinaryAtan; simpa only [zero_add,one_mul] using hbase
    | succ j ih =>
      intro hj
      have ht := pb_atan_step_charge D j n (by omega)
      have hp := ih (by omega)
      rw [q1PiBinaryAtan]
      calc
        (q1PiBinaryAtanStep D j (q1PiBinaryAtan D j)).charge ≤ (q1PiBinaryAtan D j).charge+K := ht
        _ ≤ (j+1)*K+K := Nat.add_le_add_right hp K
        _ = (j+1+1)*K := by ring
  have h := hprefix n (le_refl n)
  unfold q1PiBinaryAtanChargeBound
  dsimp only [K,S] at h
  nlinarith only [h]

private theorem pb_five_price (W a b c d e p : ℕ) (hw : 1 ≤ W)
    (ha : a ≤ 64*(2*W+2)^2) (hb : b ≤ 64*(2*W+2)^2)
    (hc : c ≤ 64*(2*W+2)^2) (hd : d ≤ 64*(2*W+2)^2)
    (he : e ≤ 64*(2*W+2)^2) (hp : p ≤ 272*(W+1)+16) :
    a+b+c+d+e+p ≤ 8192*W^2 := by
  have hw2 : W ≤ W^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left W hw
  have h12 := hw.trans hw2
  nlinarith only [ha,hb,hc,hd,he,hp,hw2,h12]

private theorem pb_pi_final_charge (q : ℕ) :
    (q1PiBinaryPrecompute q).charge ≤ (q1PiBinaryAtan 5 (q+3)).charge+
      (q1PiBinaryAtan 239 (q+3)).charge+8192*(32*(q+8)^2)^2 := by
  let U := q+8
  let W := 32*U^2
  let A := gaussianAtanIntegerRun 5 (q+3)
  let C := gaussianAtanIntegerRun 239 (q+3)
  have hu8 : 8 ≤ U := by dsimp only [U]; omega
  have hu1 : 1 ≤ U := by omega
  have hu2 : U ≤ U^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left U hu1
  have hw32 : 32 ≤ W := by dsimp only [W]; nlinarith only [hu1,hu2]
  have huW : U ≤ W := by dsimp only [W]; nlinarith only [hu2]
  have hw1 : 1 ≤ W := by omega
  have hbits := (gaussian_integer_pi_bits q).2.2.2
  have hpW : gaussianPiBits q ≤ W := hbits.trans
    (by dsimp only [W,U]; exact Nat.mul_le_mul_right ((q+8)^2) (by decide : 16 ≤ 32))
  have get (z : ℤ) (hz : z ∈ gaussianPiWork q) : z.natAbs.size ≤ W :=
    ((gaussian_integer_pi_bits q).2.2.1 z hz).trans hpW
  have wA : (A.numerator).natAbs.size ≤ W := get (A.numerator) (by simp [gaussianPiWork ,A])
  have wC : (C.numerator).natAbs.size ≤ W := get (C.numerator) (by simp [gaussianPiWork ,C])
  have wAD : A.denominator.size ≤ W := by
    have h := get (A.denominator:ℤ) (by simp [gaussianPiWork ,A])
    simpa only [Int.natAbs_natCast] using h
  have wCD : C.denominator.size ≤ W := by
    have h := get (C.denominator:ℤ) (by simp [gaussianPiWork ,C])
    simpa only [Int.natAbs_natCast] using h
  have wA16 : (16*A.numerator).natAbs.size ≤ W := get (16*A.numerator) (by simp [gaussianPiWork ,A])
  have wL : (16*A.numerator*(C.denominator:ℤ)).natAbs.size ≤ W := get (16*A.numerator*(C.denominator:ℤ)) (by simp [gaussianPiWork ,A,C])
  have wC4 : (4*C.numerator).natAbs.size ≤ W := get (4*C.numerator) (by simp [gaussianPiWork ,C])
  have wR : (4*C.numerator*(A.denominator:ℤ)).natAbs.size ≤ W := get (4*C.numerator*(A.denominator:ℤ)) (by simp [gaussianPiWork ,A,C])
  have wDen : (gaussianIntegerPi q).denominator.size ≤ W := by
    have h := get ((gaussianIntegerPi q).denominator:ℤ) (by simp [gaussianPiWork])
    simpa only [Int.natAbs_natCast] using h
  have wNum : ((gaussianIntegerPi q).numerator).natAbs.size ≤ W := get ((gaussianIntegerPi q).numerator) (by simp [gaussianPiWork])
  let a16 := gaussianSignedMul 16 A.numerator
  let left := gaussianSignedMul a16.value (C.denominator:ℤ)
  let c4 := gaussianSignedMul 4 C.numerator
  let right := gaussianSignedMul c4.value (A.denominator:ℤ)
  let den := gaussianSignedMul (A.denominator:ℤ) (C.denominator:ℤ)
  let num := left.value-right.value
  have va : a16.value=16*A.numerator := (gaussian_signed_mul_certificate _ _).1
  have vl : left.value=16*A.numerator*(C.denominator:ℤ) := by
    dsimp only [left]
    rw [(gaussian_signed_mul_certificate _ _).1,va]
  have vc : c4.value=4*C.numerator := (gaussian_signed_mul_certificate _ _).1
  have vr : right.value=4*C.numerator*(A.denominator:ℤ) := by
    dsimp only [right]
    rw [(gaussian_signed_mul_certificate _ _).1,vc]
  have vd : den.value.natAbs=A.denominator*C.denominator := pb_mul_nat _ _
  have vn : num=(gaussianIntegerPi q).numerator := by dsimp only [num]; rw [vl,vr]; rfl
  have hA16 : a16.value.natAbs.size ≤ W := by rw [va]; exact wA16
  have hL : left.value.natAbs.size ≤ W := by rw [vl]; exact wL
  have hC4 : c4.value.natAbs.size ≤ W := by rw [vc]; exact wC4
  have hR : right.value.natAbs.size ≤ W := by rw [vr]; exact wR
  have hDen : den.value.natAbs.size ≤ W := by rw [vd]; exact wDen
  have hNum : num.natAbs.size ≤ W := by rw [vn]; exact wNum
  have hqNat : q.size ≤ W := (pb_size_self q).trans ((by dsimp only [U]; omega : q ≤ U).trans huW)
  have hnNat : (q+3).size ≤ W := (pb_size_self (q+3)).trans ((by dsimp only [U]; omega : q+3 ≤ U).trans huW)
  have hq := pb_nat_cast_bits q W hqNat
  have hn := pb_nat_cast_bits (q+3) W hnNat
  have hAD := pb_nat_cast_bits A.denominator W wAD
  have hCD := pb_nat_cast_bits C.denominator W wCD
  have h3 : (3:ℤ).natAbs.size ≤ W := by change 2 ≤ W; omega
  have h5 : (5:ℤ).natAbs.size ≤ W := by change 3 ≤ W; omega
  have h239 : (239:ℤ).natAbs.size ≤ W := by change 8 ≤ W; omega
  have h16 : (16:ℤ).natAbs.size ≤ W := by change 5 ≤ W; omega
  have h4 : (4:ℤ).natAbs.size ≤ W := by change 3 ≤ W; omega
  let xs : List ℤ := [(q:ℤ),((q+3:ℕ):ℤ),3,5,239,16,4,A.numerator,C.numerator,
    (A.denominator:ℤ),(C.denominator:ℤ),a16.value,left.value,c4.value,right.value,den.value,num]
  have hxs : ∀ z ∈ xs, z.natAbs.size ≤ W := by
    intro z hz
    dsimp only [xs] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hp := pb_primitive_charge xs W hxs
  norm_num only [List.length_cons,List.length_nil] at hp
  have hc1 : a16.charge ≤ 64*(2*W+2)^2 := pb_mul_charge _ _ W h16 wA
  have hc2 : left.charge ≤ 64*(2*W+2)^2 := pb_mul_charge _ _ W hA16 hCD
  have hc3 : c4.charge ≤ 64*(2*W+2)^2 := pb_mul_charge _ _ W h4 wC
  have hc4 : right.charge ≤ 64*(2*W+2)^2 := pb_mul_charge _ _ W hC4 hAD
  have hc5 : den.charge ≤ 64*(2*W+2)^2 := pb_mul_charge _ _ W hAD hCD
  have hall := pb_five_price W _ _ _ _ _ _ hw1 hc1 hc2 hc3 hc4 hc5 hp
  unfold q1PiBinaryPrecompute
  simp only [q1_pi_binary_atan_value]
  change (q1PiBinaryAtan 5 (q+3)).charge+(q1PiBinaryAtan 239 (q+3)).charge+
    a16.charge+left.charge+c4.charge+right.charge+den.charge+q1PiBinaryPrimitiveCharge xs ≤
      (q1PiBinaryAtan 5 (q+3)).charge+(q1PiBinaryAtan 239 (q+3)).charge+8192*W^2
  omega

private theorem pb_span_bound (u a t : ℕ) (hu : 8 ≤ u) (ha : a ≤ 16*u^2) (ht : t+5 ≤ u) :
    a+8+t+32 ≤ 32*u^2 := by
  have h1 : 1 ≤ u := by omega
  have hu2 : u ≤ u^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left u h1
  nlinarith only [hu,ha,ht,hu2]

theorem q1_pi_binary_precompute_resources (q : ℕ) :
    let r := q1PiBinaryPrecompute q
    r.charge ≤ q1PiBinaryChargeBound q ∧
      r.value.numerator.natAbs.size ≤ 16*(q+8)^2 ∧
      r.value.denominator.size ≤ 16*(q+8)^2 ∧ 0<r.value.denominator := by
  dsimp only
  let U := q+8
  let W := 32*U^2
  let A := gaussianAtanBits 5 (q+3)
  let C := gaussianAtanBits 239 (q+3)
  have hu8 : 8 ≤ U := by dsimp only [U]; omega
  have hp := gaussian_integer_pi_bits q
  have hpi : gaussianPiBits q ≤ 16*U^2 := hp.2.2.2
  have ha0 : A ≤ gaussianPiBits q := by change A ≤ A+C+8; omega
  have hc0 : C ≤ gaussianPiBits q := by change C ≤ A+C+8; omega
  have ht : (q+3).size+5 ≤ U := by have h := pb_size_self (q+3); dsimp only [U]; omega
  have hs5 : A+(5:ℕ).size+(q+3).size+32 ≤ W := by
    have h := pb_span_bound U A (q+3).size hu8 (ha0.trans hpi) ht
    dsimp only [W]
    have hd : (5:ℕ).size ≤ 8 := by decide
    omega
  have hs239 : C+(239:ℕ).size+(q+3).size+32 ≤ W := by
    have h := pb_span_bound U C (q+3).size hu8 (hc0.trans hpi) ht
    dsimp only [W]
    have hd : (239:ℕ).size=8 := by decide
    omega
  have ha := q1_pi_binary_atan_resources 5 (q+3)
  have hc := q1_pi_binary_atan_resources 239 (q+3)
  unfold q1PiBinaryAtanChargeBound at ha hc
  rw [show q+3+1=q+4 by omega] at ha hc
  have hA : (q1PiBinaryAtan 5 (q+3)).charge ≤ 32768*(q+4)*W^2 :=
    ha.trans (Nat.mul_le_mul_left (32768*(q+4)) (Nat.pow_le_pow_left hs5 2))
  have hC : (q1PiBinaryAtan 239 (q+3)).charge ≤ 32768*(q+4)*W^2 :=
    hc.trans (Nat.mul_le_mul_left (32768*(q+4)) (Nat.pow_le_pow_left hs239 2))
  have hf := pb_pi_final_charge q
  have hcoef : 65536*(q+4)+8192 ≤ 73728*U := by dsimp only [U]; omega
  have hfee : (q1PiBinaryPrecompute q).charge ≤ q1PiBinaryChargeBound q := by
    calc
      (q1PiBinaryPrecompute q).charge ≤ (q1PiBinaryAtan 5 (q+3)).charge+
          (q1PiBinaryAtan 239 (q+3)).charge+8192*W^2 := hf
      _ ≤ 32768*(q+4)*W^2+32768*(q+4)*W^2+8192*W^2 :=
        Nat.add_le_add_right (Nat.add_le_add hA hC) _
      _ = (65536*(q+4)+8192)*W^2 := by ring
      _ ≤ (73728*U)*W^2 := Nat.mul_le_mul_right _ hcoef
      _ = 75497472*U^5 := by dsimp only [W]; ring
      _ ≤ 1073741824*U^5 := Nat.mul_le_mul_right _ (by decide)
  refine ⟨hfee,?_,?_,?_⟩
  · rw [q1_pi_binary_precompute_value]
    exact hp.1.trans hp.2.2.2
  · rw [q1_pi_binary_precompute_value]
    exact hp.2.1.trans hp.2.2.2
  · rw [q1_pi_binary_precompute_value]
    exact (gaussian_integer_pi_correct q).1

private theorem pb_one_price (W a p : ℕ) (hw : 1 ≤ W)
    (ha : a ≤ 64*(2*W+2)^2) (hp : p ≤ 80*(W+1)+16) : a+p ≤ 2048*W^2 := by
  have hw2 : W ≤ W^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left W hw
  have h12 := hw.trans hw2
  nlinarith only [ha,hp,hw2,h12]

theorem q1_angle_literal_binary_resources (N q : ℕ) :
    let r := q1AngleLiteralBinaryPrecompute N q
    r.charge ≤ q1AngleLiteralBinaryChargeBound N q ∧
      r.numerator.natAbs.size ≤ 16*(q+8)^2 ∧
      r.denominator.size ≤ 16*(q+8)^2+N.size := by
  dsimp only
  let p := q1PiBinaryPrecompute q
  let S := q+N.size+8
  let W := 32*S^2
  let den := gaussianSignedMul (p.value.denominator:ℤ) (N:ℤ)
  have hp := q1_pi_binary_precompute_resources q
  have hs8 : 8 ≤ S := by dsimp only [S]; omega
  have hs1 : 1 ≤ S := by omega
  have hs2 : S ≤ S^2 := by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left S hs1
  have hsW : S ≤ W := by dsimp only [W]; nlinarith only [hs2]
  have hw1 : 1 ≤ W := hs1.trans hsW
  have hqS : q+8 ≤ S := by dsimp only [S]; omega
  have hN : N.size ≤ W := (by dsimp only [S]; omega : N.size ≤ S).trans hsW
  have hq : q.size ≤ W := (pb_size_self q).trans ((by dsimp only [S]; omega : q ≤ S).trans hsW)
  have hP : 16*(q+8)^2 ≤ W :=
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hqS 2)).trans
      (Nat.mul_le_mul_right (S^2) (by decide : 16 ≤ 32))
  have hNum : p.value.numerator.natAbs.size ≤ W := hp.2.1.trans hP
  have hD : p.value.denominator.size ≤ W := hp.2.2.1.trans hP
  have hsum : 16*(q+8)^2+N.size ≤ W := by
    have hm := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hqS 2)
    have hn : N.size ≤ S := by dsimp only [S]; omega
    dsimp only [W]
    nlinarith only [hm,hn,hs2]
  have hprod : (p.value.denominator*N).size ≤ 16*(q+8)^2+N.size :=
    pb_nat_bits _ _ _ _ hp.2.2.1 (le_refl _)
  have vd : den.value.natAbs=p.value.denominator*N := pb_mul_nat _ _
  have hDen : den.value.natAbs.size ≤ W := by rw [vd]; exact hprod.trans hsum
  have hNI := pb_nat_cast_bits N W hN
  have hQI := pb_nat_cast_bits q W hq
  have hDI := pb_nat_cast_bits p.value.denominator W hD
  let xs : List ℤ := [(N:ℤ),(q:ℤ),p.value.numerator,(p.value.denominator:ℤ),den.value]
  have hxs : ∀ z ∈ xs, z.natAbs.size ≤ W := by
    intro z hz
    dsimp only [xs] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hprim := pb_primitive_charge xs W hxs
  norm_num only [List.length_cons,List.length_nil] at hprim
  have hmul : den.charge ≤ 64*(2*W+2)^2 := pb_mul_charge _ _ W hDI hNI
  have hall := pb_one_price W _ _ hw1 hmul hprim
  have hextra : (q1AngleLiteralBinaryPrecompute N q).charge ≤ p.charge+2048*W^2 := by
    unfold q1AngleLiteralBinaryPrecompute
    change p.charge+den.charge+q1PiBinaryPrimitiveCharge xs ≤ p.charge+2048*W^2
    omega
  have hfee : (q1AngleLiteralBinaryPrecompute N q).charge ≤ q1AngleLiteralBinaryChargeBound N q := by
    have h45 : S^4 ≤ S^5 := by
      calc
        S^4 = S^4*1 := by ring
        _ ≤ S^4*S := Nat.mul_le_mul_left _ hs1
        _ = S^5 := by ring
    calc
      (q1AngleLiteralBinaryPrecompute N q).charge ≤ p.charge+2048*W^2 := hextra
      _ ≤ 1073741824*(q+8)^5+2048*W^2 := Nat.add_le_add_right hp.1 _
      _ ≤ 1073741824*S^5+2048*W^2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqS 5)) _
      _ = 1073741824*S^5+2097152*S^4 := by dsimp only [W]; ring
      _ ≤ 1073741824*S^5+2097152*S^5 := Nat.add_le_add_left (Nat.mul_le_mul_left _ h45) _
      _ = (1073741824+2097152)*S^5 := by ring
      _ ≤ 4294967296*S^5 := Nat.mul_le_mul_right _ (by decide)
  refine ⟨hfee,?_,?_⟩
  · unfold q1AngleLiteralBinaryPrecompute
    dsimp only
    exact hp.2.1
  · unfold q1AngleLiteralBinaryPrecompute
    dsimp only
    rw [pb_mul_nat]
    exact hprod

end QuantumAlgorithmResearch.RitzQuantumAccess
