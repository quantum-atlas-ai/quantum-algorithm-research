import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PowerScaleDescriptorData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiteralDescriptor
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact emitted power/scale literals and their explicit word-scan fees. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] gaussianSignedMul q1PowerLiteralDescriptor q1TaylorScaleDescriptor
  q1CosWordControl q1PrecisionClipDivide q1FixedExpScale

private theorem ps_size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
private theorem ps_size_succ (n : ℕ) : (n+1).size ≤ n.size+1 := by
  apply Nat.size_le.mpr
  have hn := Nat.lt_size_self n
  have hp := Nat.two_pow_pos n.size
  rw [pow_succ]
  omega

theorem q1_power_two_value (e : ℕ) :
    (q1PowerTwo e).value=2^e ∧ (q1PowerTwo e).value.size=e+1 := by
  induction e with
  | zero => exact ⟨rfl,rfl⟩
  | succ e ih =>
    have hv : (q1PowerTwo (e+1)).value=2^(e+1) := by
      change (q1PowerTwo e).value+(q1PowerTwo e).value=2^(e+1)
      rw [ih.1,pow_succ]
      omega
    refine ⟨hv,?_⟩
    rw [hv,Nat.size_pow]

theorem q1_power_two_resources (e : ℕ) :
    (q1PowerTwo e).charge ≤ q1PowerTwoChargeBound e := by
  unfold q1PowerTwoChargeBound
  induction e with
  | zero => norm_num [q1PowerTwo]
  | succ e ih =>
    have hb := (q1_power_two_value e).2
    have hv : ((q1PowerTwo e).value+(q1PowerTwo e).value).size=e+2 := by
      have he : (q1PowerTwo e).value+(q1PowerTwo e).value=2^(e+1) := by
        rw [(q1_power_two_value e).1,pow_succ]
        omega
      rw [he,Nat.size_pow]
    have he := ps_size_self e
    have he1 := ps_size_self (e+1)
    change (q1PowerTwo e).charge+16*((q1PowerTwo e).value.size+
      ((q1PowerTwo e).value+(q1PowerTwo e).value).size+e.size+(e+1).size+4)+16 ≤ _
    rw [hb,hv]
    nlinarith only [ih,he,he1]

theorem q1_power_literal_descriptor_value (zeroWire oneWire w e : ℕ) :
    let r := q1PowerLiteralDescriptor zeroWire oneWire w e
    r.value.length=w+1 ∧
      (∀ k : Fin (w+1), r.value.getD k.val zeroWire=
        if (Fin.snoc (booleanWordEncode w (2^e)) false : Reg (w+1)) k then oneWire else zeroWire) ∧
      ∀ v ∈ r.value, v=zeroWire ∨ v=oneWire := by
  unfold q1PowerLiteralDescriptor
  dsimp only
  rw [(q1_power_two_value e).1]
  have h := q1_literal_pointers_value zeroWire oneWire w ((2^e:ℕ):ℤ)
  simpa only [Int.natAbs_natCast,not_lt_of_ge (Int.natCast_nonneg (2^e)),decide_false] using h

private theorem ps_scan_sum (xs : List ℤ) (W : ℕ) :
    (∀ z ∈ xs, z.natAbs.size ≤ W) → (xs.map (fun z => z.natAbs.size+1)).sum ≤ xs.length*(W+1) := by
  induction xs with
  | nil => intro _; simp
  | cons z zs ih =>
    intro hw
    have hz := hw z (by simp)
    have ht := ih (fun y hy => hw y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith
private theorem ps_primitive_charge (xs : List ℤ) (W : ℕ) (hw : ∀ z ∈ xs, z.natAbs.size ≤ W) :
    q1PiBinaryPrimitiveCharge xs ≤ 16*xs.length*(W+1)+16 := by
  have h := Nat.add_le_add_right (Nat.mul_le_mul_left 16 (ps_scan_sum xs W hw)) 16
  simpa only [q1PiBinaryPrimitiveCharge,mul_assoc] using h
private theorem ps_nat_bits (m W : ℕ) (h : m.size ≤ W) : (m:ℤ).natAbs.size ≤ W := by
  simpa only [Int.natAbs_natCast] using h

theorem q1_power_literal_descriptor_resources (zeroWire oneWire w e : ℕ) :
    (q1PowerLiteralDescriptor zeroWire oneWire w e).charge ≤
      q1PowerLiteralDescriptorChargeBound zeroWire oneWire w e := by
  let S := w+e+zeroWire.size+oneWire.size+16
  let p := q1PowerTwo e
  have hs16 : 16 ≤ S := by dsimp only [S]; omega
  have hs2 : S ≤ S^2 := by nlinarith only [hs16]
  have he8 : e+8 ≤ S := by dsimp only [S]; omega
  have hv : p.value.size=e+1 := (q1_power_two_value e).2
  have hp : p.charge ≤ 256*S^2 := (q1_power_two_resources e).trans
    (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left he8 2))
  have harg : w+(p.value:ℤ).natAbs.size+zeroWire.size+oneWire.size+16 ≤ 2*S := by
    rw [Int.natAbs_natCast,hv]
    dsimp only [S]
    omega
  have hl : (q1LiteralPointers zeroWire oneWire w (p.value:ℤ)).charge ≤ 16384*S^2 := by
    calc
      _ ≤ 4096*(w+(p.value:ℤ).natAbs.size+zeroWire.size+oneWire.size+16)^2 :=
        q1_literal_pointers_resources zeroWire oneWire w (p.value:ℤ)
      _ ≤ 4096*(2*S)^2 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left harg 2)
      _ = _ := by ring
  have hzI := ps_nat_bits zeroWire S (by dsimp only [S]; omega)
  have hoI := ps_nat_bits oneWire S (by dsimp only [S]; omega)
  have hwI := ps_nat_bits w S ((ps_size_self w).trans (by dsimp only [S]; omega))
  have heI := ps_nat_bits e S ((ps_size_self e).trans (by dsimp only [S]; omega))
  have hpI := ps_nat_bits p.value S (by rw [hv]; dsimp only [S]; omega)
  let xs : List ℤ := [(zeroWire:ℤ),(oneWire:ℤ),(w:ℤ),(e:ℤ),(p.value:ℤ)]
  have hxs : ∀ z ∈ xs, z.natAbs.size ≤ S := by
    intro z hz
    dsimp only [xs] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hprim := ps_primitive_charge xs S hxs
  change q1PiBinaryPrimitiveCharge xs ≤ 16*5*(S+1)+16 at hprim
  unfold q1PowerLiteralDescriptor
  change p.charge+(q1LiteralPointers zeroWire oneWire w (p.value:ℤ)).charge+
    q1PiBinaryPrimitiveCharge xs ≤ 1048576*S^2
  omega

theorem q1_power_literal_clip_consumer (w q : ℕ) (k : Fin (q1PrecisionClipWorkWidth w q)) :
    (q1PowerLiteralDescriptor (q1PrecisionClipDivide w).zero.val (q1PrecisionClipOne w).val
      (q1PrecisionClipWorkWidth w q) q).value.getD k.val (q1PrecisionClipDivide w).zero.val=
      (q1PrecisionClipCap w q k).val := by
  have h := (q1_power_literal_descriptor_value (q1PrecisionClipDivide w).zero.val (q1PrecisionClipOne w).val
    (q1PrecisionClipWorkWidth w q) q).2.1 k.castSucc
  simpa only [Fin.val_castSucc,Fin.snoc_castSucc,q1PrecisionClipCap,apply_ite] using h

theorem q1_power_literal_cos_consumer (N n q : ℕ) (k : Fin (q+2)) :
    (q1PowerLiteralDescriptor (q1CosWordControl N n q).zero.val ((q1CosWordControl N n q).output 1).val
      (q+1) q).value.getD k.val (q1CosWordControl N n q).zero.val=
      (q1CosWordLiteral N n q k).val := by
  refine Fin.lastCases ?_ (fun t => ?_) k
  · simpa only [Fin.val_last,Fin.snoc_last,q1CosWordLiteral,Bool.false_eq_true,ite_false] using
      (q1_power_literal_descriptor_value (q1CosWordControl N n q).zero.val
        ((q1CosWordControl N n q).output 1).val (q+1) q).2.1 (Fin.last (q+1))
  · simpa only [Fin.val_castSucc,Fin.snoc_castSucc,q1CosWordLiteral,apply_ite] using
      (q1_power_literal_descriptor_value (q1CosWordControl N n q).zero.val
        ((q1CosWordControl N n q).output 1).val (q+1) q).2.1 t.castSucc

private theorem ps_zero_wire (w : ℕ) : q1TaylorLiteralZero w=7*(w+1) := by
  unfold q1TaylorLiteralZero
  ring

private theorem ps_mul_nat (x y : ℕ) : (gaussianSignedMul (x:ℤ) (y:ℤ)).value.natAbs=x*y := by
  rw [(gaussian_signed_mul_certificate _ _).1,←Int.natCast_mul,Int.natAbs_natCast]

private theorem ps_taylor_scale (a j : ℕ) :
    (gaussianSignedMul ((j+1:ℕ):ℤ) ((q1PowerTwo (a+5)).value:ℤ)).value.natAbs=
      q1TaylorStepScale (q1FixedExpScale a) j := by
  rw [ps_mul_nat,(q1_power_two_value (a+5)).1]
  unfold q1TaylorStepScale q1FixedExpScale
  rfl

private theorem ps_taylor_source (w D j : ℕ) (k : Fin (q1TaylorStepOperandWidth w D j+1)) :
    (q1TaylorStepSource w D j (q1TaylorStepLiteralSlot w D j k)).val=
      if (Fin.snoc (booleanWordEncode (q1TaylorStepOperandWidth w D j) (q1TaylorStepScale D j)) false :
        Reg (q1TaylorStepOperandWidth w D j+1)) k then 7*(w+1)+1 else 7*(w+1) := by
  let E := q1TaylorStepOperandWidth w D j
  have hk : k.val<E+1 := k.isLt
  have hd : (7*(E+1)+k.val)/(E+1)=7 := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hk]
  have hm : (7*(E+1)+k.val)%(E+1)=k.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hk]
  unfold q1TaylorStepSource q1TaylorStepLiteralSlot
  dsimp only
  dsimp only [E] at hd hm
  simp only [hd,hm,show ¬(7<7) by omega,dite_false]
  by_cases ht : k.val<q1TaylorStepOperandWidth w D j
  all_goals simp [Fin.snoc,ht,apply_ite,Fin.castLT]

theorem q1_taylor_scale_descriptor_value (w a j : ℕ) :
    let D := q1FixedExpScale a
    let E := q1TaylorStepOperandWidth w D j
    let r := q1TaylorScaleDescriptor w a j
    r.scale=q1TaylorStepScale D j ∧ r.width=E ∧ r.value.length=E+1 ∧
      ∀ k : Fin (E+1), r.value.getD k.val (7*(w+1))=
        (q1TaylorStepSource w D j (q1TaylorStepLiteralSlot w D j k)).val := by
  dsimp only
  unfold q1TaylorScaleDescriptor
  dsimp only
  rw [ps_taylor_scale,ps_zero_wire]
  let D := q1FixedExpScale a
  let E := q1TaylorStepOperandWidth w D j
  change q1TaylorStepScale D j=q1TaylorStepScale D j ∧ E=E ∧
    (q1LiteralPointers (7*(w+1)) (7*(w+1)+1) E (q1TaylorStepScale D j:ℤ)).value.length=E+1 ∧
    ∀ k : Fin (E+1),
      (q1LiteralPointers (7*(w+1)) (7*(w+1)+1) E (q1TaylorStepScale D j:ℤ)).value.getD k.val (7*(w+1))=
        (q1TaylorStepSource w D j (q1TaylorStepLiteralSlot w D j k)).val
  have h := q1_literal_pointers_value (7*(w+1)) (7*(w+1)+1) E (q1TaylorStepScale D j:ℤ)
  refine ⟨rfl,rfl,h.1,?_⟩
  intro k
  rw [ps_taylor_source]
  simpa only [Int.natAbs_natCast,not_lt_of_ge (Int.natCast_nonneg (q1TaylorStepScale D j)),decide_false] using h.2.1 k

private theorem ps_nat_mul_bits (x y A B : ℕ) (hx : x.size ≤ A) (hy : y.size ≤ B) :
    (x*y).size ≤ A+B := by
  have h := gaussian_integer_mul_bits (x:ℤ) (y:ℤ) A B
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h

theorem q1_taylor_scale_descriptor_resources (w a j : ℕ) :
    let S := w+a+j.size+16
    let r := q1TaylorScaleDescriptor w a j
    r.charge ≤ q1TaylorScaleDescriptorChargeBound w a j ∧ r.width ≤ 2*S ∧ r.scale.size ≤ S := by
  let S := w+a+j.size+16
  let p := q1PowerTwo (a+5)
  let m := gaussianSignedMul ((j+1:ℕ):ℤ) (p.value:ℤ)
  let scale := m.value.natAbs
  let E := max w scale.size+1
  let z := q1TaylorLiteralZero w
  let u := w+1
  let twice := u+u
  let four := twice+twice
  have hs16 : 16 ≤ S := by dsimp only [S]; omega
  have hs2 : S ≤ S^2 := by nlinarith only [hs16]
  have hw : w+5 ≤ S := by dsimp only [S]; omega
  have ha : a+13 ≤ S := by dsimp only [S]; omega
  have hj : j.size+1 ≤ S := by dsimp only [S]; omega
  have hpb : p.value.size=a+6 := by have h := (q1_power_two_value (a+5)).2; dsimp only [p]; omega
  have hm : scale=(j+1)*p.value := ps_mul_nat (j+1) p.value
  have hb : scale.size ≤ S := by
    rw [hm]
    exact (ps_nat_mul_bits (j+1) p.value (j.size+1) (a+6) (ps_size_succ j) (by omega)).trans
      (by dsimp only [S]; omega)
  have hE : E ≤ 2*S := by
    have hmax : max w scale.size ≤ S := max_le (by omega) hb
    dsimp only [E]
    omega
  have hz : z=7*u := ps_zero_wire w
  have hzb : z.size ≤ w+4 := by
    rw [hz]
    have h := ps_nat_mul_bits 7 u 3 (w+1) (by decide) (ps_size_self (w+1))
    omega
  have hz1b : (z+1).size ≤ w+5 := (ps_size_succ z).trans (by omega)
  have htb : twice.size ≤ w+3 := by
    have he : twice=2*u := by dsimp only [twice]; ring
    rw [he]
    have h := ps_nat_mul_bits 2 u 2 (w+1) (by decide) (ps_size_self (w+1))
    omega
  have hfb : four.size ≤ w+4 := by
    have he : four=4*u := by dsimp only [four,twice]; ring
    rw [he]
    have h := ps_nat_mul_bits 4 u 3 (w+1) (by decide) (ps_size_self (w+1))
    omega
  have hp : p.charge ≤ 256*S^2 := (q1_power_two_resources (a+5)).trans
    (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 2))
  have hm0 := (gaussian_signed_mul_certificate ((j+1:ℕ):ℤ) (p.value:ℤ)).2.2
  have hmc : m.charge ≤ 64*S^2 := by
    have harg : ((j+1:ℕ):ℤ).natAbs.size+(p.value:ℤ).natAbs.size+2 ≤ S := by
      simp only [Int.natAbs_natCast,hpb]
      have hj1 := ps_size_succ j
      dsimp only [S]
      omega
    exact hm0.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left harg 2))
  have hlarg : E+(scale:ℤ).natAbs.size+z.size+(z+1).size+16 ≤ 8*S := by
    rw [Int.natAbs_natCast]
    omega
  have hl : (q1LiteralPointers z (z+1) E (scale:ℤ)).charge ≤ 262144*S^2 := by
    calc
      _ ≤ 4096*(E+(scale:ℤ).natAbs.size+z.size+(z+1).size+16)^2 :=
        q1_literal_pointers_resources z (z+1) E (scale:ℤ)
      _ ≤ 4096*(8*S)^2 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hlarg 2)
      _ = _ := by ring
  have hwI := ps_nat_bits w (2*S) ((ps_size_self w).trans (by omega))
  have haI := ps_nat_bits a (2*S) ((ps_size_self a).trans (by omega))
  have hjI := ps_nat_bits j (2*S) (by omega)
  have hj1I := ps_nat_bits (j+1) (2*S) ((ps_size_succ j).trans (by omega))
  have hpI := ps_nat_bits p.value (2*S) (by omega)
  have hmI : m.value.natAbs.size ≤ 2*S := hb.trans (by omega)
  have hEI := ps_nat_bits E (2*S) ((ps_size_self E).trans hE)
  have huI := ps_nat_bits u (2*S) ((ps_size_self (w+1)).trans (by omega))
  have htI := ps_nat_bits twice (2*S) (htb.trans (by omega))
  have hfI := ps_nat_bits four (2*S) (hfb.trans (by omega))
  have hzI := ps_nat_bits z (2*S) (hzb.trans (by omega))
  have hz1I := ps_nat_bits (z+1) (2*S) (hz1b.trans (by omega))
  let xs : List ℤ := [(w:ℤ),(a:ℤ),(j:ℤ),((j+1:ℕ):ℤ),(p.value:ℤ),m.value,
    (E:ℤ),(u:ℤ),(twice:ℤ),(four:ℤ),(z:ℤ),((z+1:ℕ):ℤ)]
  have hxs : ∀ x ∈ xs, x.natAbs.size ≤ 2*S := by
    intro x hx
    dsimp only [xs] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hprim := ps_primitive_charge xs (2*S) hxs
  change q1PiBinaryPrimitiveCharge xs ≤ 16*12*(2*S+1)+16 at hprim
  have hprice : q1PiBinaryPrimitiveCharge xs ≤ 1024*S^2 := by omega
  dsimp only
  unfold q1TaylorScaleDescriptor
  dsimp only
  change (p.charge+m.charge+(q1LiteralPointers z (z+1) E (scale:ℤ)).charge+
    q1PiBinaryPrimitiveCharge xs ≤ 4194304*S^2) ∧ E ≤ 2*S ∧ scale.size ≤ S
  exact ⟨by omega,hE,hb⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
