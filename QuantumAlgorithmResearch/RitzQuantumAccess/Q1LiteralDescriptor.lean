import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiteralDescriptorData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PiBinaryPrecompute
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Mathlib.Data.List.GetD
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Materialized signed bits and selector indices, with explicit scan costs. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1AngleLiteralBinaryPrecompute gaussianIntegerPi

private theorem ld_size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem ld_aux_length (w n : ℕ) (s : Bool) :
    (q1LiteralBitsAux w n s).value.length=w+1 := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simpa only [q1LiteralBitsAux,List.length_cons] using congrArg (·+1) (ih (n/2))

theorem q1_literal_bits_length (w : ℕ) (z : ℤ) :
    (q1LiteralBits w z).value.length=w+1 := ld_aux_length w z.natAbs _

private def ldMag (w n : ℕ) (s : Bool) : Reg w :=
  fun j => (q1LiteralBitsAux w n s).value.getD j.val false

private theorem ld_mag_succ (w n : ℕ) (s : Bool) :
    ldMag (w+1) n s=Fin.cons (decide (n%2=1)) (ldMag w (n/2) s) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private theorem ld_lsb_cons (w : ℕ) (a : Reg w) (bit : Bool) :
    booleanWordLSBValue (w+1) (Fin.cons bit a) =
      (if bit then 1 else 0)+2*booleanWordLSBValue w a := by
  simp only [boolean_word_lsb_value,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem ld_mod_split (w n : ℕ) :
    n%2^(w+1)=n%2+2*((n/2)%2^w) := by
  have hp : 0<2^w := Nat.two_pow_pos w
  have h0 := Nat.mod_lt n (by decide : 0<2)
  have h1 := Nat.mod_lt (n/2) hp
  have hn := Nat.mod_add_div n 2
  have hq := Nat.mod_add_div (n/2) (2^w)
  have he : n=(n%2+2*((n/2)%2^w))+2^(w+1)*((n/2)/2^w) := by
    rw [pow_succ]
    nlinarith only [hn,hq]
  conv_lhs => rw [he]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  rw [pow_succ]
  omega

private theorem ld_mag_value (w n : ℕ) (s : Bool) :
    booleanWordLSBValue w (ldMag w n s)=n%2^w := by
  induction w generalizing n with
  | zero => simp [boolean_word_lsb_value,Nat.mod_one]
  | succ w ih =>
    rw [ld_mag_succ,ld_lsb_cons,ih,ld_mod_split]
    have h : (if decide (n%2=1) then 1 else 0 : ℕ)=n%2 := by
      have hm := Nat.mod_lt n (by decide : 0<2)
      by_cases he : n%2=1
      · simp [he]
      · simp only [he,decide_false,Bool.false_eq_true,ite_false]
        omega
    rw [h]

private theorem ld_lsb_injective (w : ℕ) : Function.Injective (booleanWordLSBValue w) := by
  intro a b h
  unfold booleanWordLSBValue at h
  have hv : bitVecEquiv w (fun j => a (Fin.rev j))=bitVecEquiv w (fun j => b (Fin.rev j)) := Fin.ext h
  have hf := (bitVecEquiv w).injective hv
  funext j
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev j)

private theorem ld_mag_encode (w n : ℕ) (s : Bool) : ldMag w n s=booleanWordEncode w n :=
  ld_lsb_injective w ((ld_mag_value w n s).trans (boolean_word_encode_value w n).symm)

private theorem ld_aux_last (w n : ℕ) (s : Bool) :
    (q1LiteralBitsAux w n s).value.getD w false=s := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simpa only [q1LiteralBitsAux,List.getD_cons_succ] using ih (n/2)

theorem q1_literal_bits_value (w : ℕ) (z : ℤ) (k : Fin (w+1)) :
    (q1LiteralBits w z).value.getD k.val false=
      (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) k := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa only [q1LiteralBits,Fin.val_last,Fin.snoc_last] using ld_aux_last w z.natAbs (decide (z<0))
  · simpa only [ldMag,q1LiteralBits,Fin.val_castSucc,Fin.snoc_castSucc] using
      congrFun (ld_mag_encode w z.natAbs (decide (z<0))) j

private theorem ld_aux_charge (w n : ℕ) (s : Bool) :
    (q1LiteralBitsAux w n s).charge ≤ 16*(w+n.size+8)^2 := by
  induction w generalizing n with
  | zero => simp only [q1LiteralBitsAux,zero_add]; nlinarith
  | succ w ih =>
    have ht := ih (n/2)
    have hn : (n/2).size ≤ n.size := Nat.size_le_size (Nat.div_le_self n 2)
    have hsmall : 16*(w+(n/2).size+8)^2 ≤ 16*(w+n.size+8)^2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
    have hw := ld_size_self w
    simp only [q1LiteralBitsAux]
    nlinarith only [ht,hsmall,hw]

theorem q1_literal_bits_resources (w : ℕ) (z : ℤ) :
    (q1LiteralBits w z).charge ≤ q1LiteralBitsChargeBound w z := by
  have h := ld_aux_charge w z.natAbs (decide (z<0))
  unfold q1LiteralBits q1LiteralBitsChargeBound
  dsimp only
  have hs : w+z.natAbs.size+8 ≤ (w+z.natAbs.size+8)^2 := by nlinarith
  have hl : z.natAbs.size+3 ≤ w+z.natAbs.size+8 := by omega
  nlinarith only [h,hs,hl]

theorem q1_literal_pointers_value (zeroWire oneWire w : ℕ) (z : ℤ) :
    let r := q1LiteralPointers zeroWire oneWire w z
    r.value.length=w+1 ∧
      (∀ k : Fin (w+1), r.value.getD k.val zeroWire=
        if (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) k then oneWire else zeroWire) ∧
      ∀ v ∈ r.value, v=zeroWire ∨ v=oneWire := by
  dsimp only [q1LiteralPointers]
  refine ⟨?_,?_,?_⟩
  · simpa only [List.length_map] using q1_literal_bits_length w z
  · intro k
    have hm := List.getD_map (l := (q1LiteralBits w z).value) (n := k.val) (d := false)
      (fun b : Bool => if b then oneWire else zeroWire)
    simpa only [Bool.false_eq_true,ite_false,q1_literal_bits_value] using hm
  · intro v hv
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    cases b <;> simp

theorem q1_literal_pointers_resources (zeroWire oneWire w : ℕ) (z : ℤ) :
    (q1LiteralPointers zeroWire oneWire w z).charge ≤ q1LiteralPointersChargeBound zeroWire oneWire w z := by
  let S := w+z.natAbs.size+zeroWire.size+oneWire.size+16
  have hs : 16 ≤ S := by dsimp only [S]; omega
  have hb0 := q1_literal_bits_resources w z
  have hb : (q1LiteralBits w z).charge ≤ 64*S^2 := hb0.trans
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
  have hw := ld_size_self w
  have hitem : 16*(zeroWire.size+oneWire.size+2)+16*(w.size+1)+32 ≤ 16*S := by
    dsimp only [S]
    omega
  have hsetup : 16*(zeroWire.size+oneWire.size+w.size+4) ≤ 16*S := by dsimp only [S]; omega
  have hlen : (q1LiteralBits w z).value.length ≤ S := by rw [q1_literal_bits_length]; dsimp only [S]; omega
  have hm := Nat.mul_le_mul hlen hitem
  have hs2 : S ≤ S^2 := by nlinarith only [hs]
  unfold q1LiteralPointers q1LiteralPointersChargeBound
  dsimp only
  change (q1LiteralBits w z).charge+(q1LiteralBits w z).value.length*
    (16*(zeroWire.size+oneWire.size+2)+16*(w.size+1)+32)+16*(zeroWire.size+oneWire.size+w.size+4) ≤ 4096*S^2
  nlinarith only [hb,hm,hsetup,hs2]

theorem q1_angle_literal_descriptor_value (N n q : ℕ) :
    let W := q1AngleWordMagnitudeWidth N n q
    let R := q1AngleWordDivWidth N n q q
    let r := q1AngleLiteralDescriptor N n q
    r.magnitudeWidth=W ∧ r.divWidth=R ∧ r.numerator.length=W+1 ∧ r.denominator.length=R+1 ∧
      (∀ k : Fin (W+1), r.numerator.getD k.val n=(q1AngleWordLiteral n W (gaussianIntegerPi q).numerator k).val) ∧
      ∀ k : Fin (R+1), r.denominator.getD k.val n=
        (q1AngleWordLiteral n R (((gaussianIntegerPi q).denominator*N:ℕ):ℤ) k).val := by
  have hp := q1_angle_literal_binary_value N q
  dsimp only at hp
  dsimp only [q1AngleLiteralDescriptor]
  rw [hp.1,hp.2]
  let W := q1AngleWordMagnitudeWidth N n q
  let R := q1AngleWordDivWidth N n q q
  change W=W ∧ W+W+q=R ∧
    (q1LiteralPointers n (n+1) W (gaussianIntegerPi q).numerator).value.length=W+1 ∧
    (q1LiteralPointers n (n+1) (W+W+q) (((gaussianIntegerPi q).denominator*N:ℕ):ℤ)).value.length=R+1 ∧
    (∀ k : Fin (W+1), (q1LiteralPointers n (n+1) W (gaussianIntegerPi q).numerator).value.getD k.val n=
      (q1AngleWordLiteral n W (gaussianIntegerPi q).numerator k).val) ∧
    ∀ k : Fin (R+1), (q1LiteralPointers n (n+1) (W+W+q) (((gaussianIntegerPi q).denominator*N:ℕ):ℤ)).value.getD k.val n=
      (q1AngleWordLiteral n R (((gaussianIntegerPi q).denominator*N:ℕ):ℤ) k).val
  have hr : W+W+q=R := by dsimp only [R,q1AngleWordDivWidth]; omega
  rw [hr]
  have hn := q1_literal_pointers_value n (n+1) W (gaussianIntegerPi q).numerator
  have hd := q1_literal_pointers_value n (n+1) R (((gaussianIntegerPi q).denominator*N:ℕ):ℤ)
  refine ⟨rfl,rfl,hn.1,hd.1,?_,?_⟩
  · intro k
    simpa only [q1AngleWordLiteral,q1AngleWordOne,q1AngleWordZero,apply_ite] using hn.2.1 k
  · intro k
    simpa only [q1AngleWordLiteral,q1AngleWordOne,q1AngleWordZero,apply_ite] using hd.2.1 k

private theorem ld_scan_sum (xs : List ℤ) (W : ℕ) :
    (∀ z ∈ xs, z.natAbs.size ≤ W) → (xs.map (fun z => z.natAbs.size+1)).sum ≤ xs.length*(W+1) := by
  induction xs with
  | nil => intro _; simp
  | cons z zs ih =>
    intro hw
    have hz := hw z (by simp)
    have ht := ih (fun y hy => hw y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith

private theorem ld_primitive_charge (xs : List ℤ) (W : ℕ) (hw : ∀ z ∈ xs, z.natAbs.size ≤ W) :
    q1PiBinaryPrimitiveCharge xs ≤ 16*xs.length*(W+1)+16 := by
  have h := Nat.add_le_add_right (Nat.mul_le_mul_left 16 (ld_scan_sum xs W hw)) 16
  simpa only [q1PiBinaryPrimitiveCharge,mul_assoc] using h

private theorem ld_nat_bits (m W : ℕ) (h : m.size ≤ W) : (m:ℤ).natAbs.size ≤ W := by
  simpa only [Int.natAbs_natCast] using h

theorem q1_angle_literal_descriptor_resources (N n q : ℕ) :
    let S := q+N.size+n+16
    let r := q1AngleLiteralDescriptor N n q
    r.charge ≤ q1AngleLiteralDescriptorChargeBound N n q ∧
      r.magnitudeWidth ≤ 32*S^2 ∧ r.divWidth ≤ 65*S^2 := by
  let S := q+N.size+n+16
  let p := q1AngleLiteralBinaryPrecompute N q
  let w := max (max p.numerator.natAbs.size p.denominator.size) n+1
  let R := w+w+q
  have hs16 : 16 ≤ S := by dsimp only [S]; omega
  have hs1 : 1 ≤ S := by omega
  have hs2 : S ≤ S^2 := by nlinarith only [hs1]
  have h16 : 16 ≤ S^2 := hs16.trans hs2
  have hq : q ≤ S := by dsimp only [S]; omega
  have hn : n+1 ≤ S := by dsimp only [S]; omega
  have hN : N.size ≤ S := by dsimp only [S]; omega
  have hq8 : q+8 ≤ S := by dsimp only [S]; omega
  have hp := q1_angle_literal_binary_resources N q
  dsimp only at hp
  have hnum : p.numerator.natAbs.size ≤ 16*S^2 := hp.2.1.trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hq8 2))
  have hd0 : p.denominator.size ≤ 16*S^2+N.size := hp.2.2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hq8 2)) _)
  have hden : p.denominator.size ≤ 17*S^2 := by nlinarith only [hd0,hN,hs2]
  have hn2 : n+1 ≤ S^2 := hn.trans hs2
  have hw : w ≤ 32*S^2 := by
    have hm : max (max p.numerator.natAbs.size p.denominator.size) n ≤ 31*S^2 :=
      max_le (max_le (hnum.trans (by omega)) (hden.trans (by omega))) (by omega)
    dsimp only [w]
    omega
  have hr : R ≤ 65*S^2 := by dsimp only [R]; nlinarith only [hw,hq,hs2]
  have hnSize : n.size ≤ S := (ld_size_self n).trans (by omega)
  have hn1Size : (n+1).size ≤ S := (ld_size_self (n+1)).trans hn
  have hnumArg : w+p.numerator.natAbs.size+n.size+(n+1).size+16 ≤ 128*S^2 := by
    nlinarith only [hw,hnum,hnSize,hn1Size,hs2,h16]
  have hdenArg : R+(p.denominator:ℤ).natAbs.size+n.size+(n+1).size+16 ≤ 128*S^2 := by
    rw [Int.natAbs_natCast]
    nlinarith only [hr,hden,hnSize,hn1Size,hs2,h16]
  have hcnum0 := q1_literal_pointers_resources n (n+1) w p.numerator
  have hcden0 := q1_literal_pointers_resources n (n+1) R (p.denominator:ℤ)
  have hcnum : (q1LiteralPointers n (n+1) w p.numerator).charge ≤ 67108864*S^4 := by
    calc
      _ ≤ 4096*(w+p.numerator.natAbs.size+n.size+(n+1).size+16)^2 := hcnum0
      _ ≤ 4096*(128*S^2)^2 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hnumArg 2)
      _ = _ := by ring
  have hcden : (q1LiteralPointers n (n+1) R (p.denominator:ℤ)).charge ≤ 67108864*S^4 := by
    calc
      _ ≤ 4096*(R+(p.denominator:ℤ).natAbs.size+n.size+(n+1).size+16)^2 := hcden0
      _ ≤ 4096*(128*S^2)^2 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hdenArg 2)
      _ = _ := by ring
  have hcpi : p.charge ≤ 4294967296*S^5 := hp.1.trans
    (Nat.mul_le_mul_left 4294967296 (Nat.pow_le_pow_left (by dsimp only [S]; omega) 5))
  let U := 128*S^2
  have huS : S ≤ U := by dsimp only [U]; omega
  have hNI := ld_nat_bits N U (hN.trans huS)
  have hNI2 := ld_nat_bits n U (hnSize.trans huS)
  have hQI := ld_nat_bits q U ((ld_size_self q).trans (hq.trans huS))
  have hPI : p.numerator.natAbs.size ≤ U := hnum.trans (by dsimp only [U]; omega)
  have hDI := ld_nat_bits p.denominator U (hden.trans (by dsimp only [U]; omega))
  have hWI := ld_nat_bits w U ((ld_size_self w).trans (hw.trans (by dsimp only [U]; omega)))
  have hRI := ld_nat_bits R U ((ld_size_self R).trans (hr.trans (by dsimp only [U]; omega)))
  have hN1I := ld_nat_bits (n+1) U (hn1Size.trans huS)
  let xs : List ℤ := [(N:ℤ),(n:ℤ),(q:ℤ),p.numerator,(p.denominator:ℤ),(w:ℤ),(R:ℤ),((n+1:ℕ):ℤ)]
  have hxs : ∀ z ∈ xs, z.natAbs.size ≤ U := by
    intro z hz
    dsimp only [xs] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hprim := ld_primitive_charge xs U hxs
  change q1PiBinaryPrimitiveCharge xs ≤ 16*8*(U+1)+16 at hprim
  have hcprim : q1PiBinaryPrimitiveCharge xs ≤ 32768*S^2 := by
    dsimp only [U] at hprim
    nlinarith only [hprim,h16]
  have h25 : S^2 ≤ S^5 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)
  have h45 : S^4 ≤ S^5 := Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5)
  change (q1AngleLiteralDescriptor N n q).charge ≤ _ ∧ w ≤ 32*S^2 ∧ R ≤ 65*S^2
  refine ⟨?_,hw,hr⟩
  change p.charge+(q1LiteralPointers n (n+1) w p.numerator).charge+
    (q1LiteralPointers n (n+1) R (p.denominator:ℤ)).charge+q1PiBinaryPrimitiveCharge xs ≤ 1099511627776*S^5
  omega

end QuantumAlgorithmResearch.RitzQuantumAccess
