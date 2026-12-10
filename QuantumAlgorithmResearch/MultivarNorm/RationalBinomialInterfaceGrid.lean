module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceRational
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Complete floor, ceil and positive-grid interfaces in the same source tariff -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

private theorem quotient_length (ds xs : List Bool) : (divmod ds xs).value.1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [divmod]
    split <;> simp only [List.length_cons] <;> omega

private theorem division_bundle (a d w : ℕ) (ha : a.size ≤ w) (hd : d.size ≤ w) :
    let x := encode a
    let y := encode d
    let r := divmod y.value x.value
    r.value.1.length ≤ w ∧ r.value.2.length ≤ 2*w ∧
    x.cells+y.cells+r.cells ≤ x.work+y.work+r.work ∧
    x.work+y.work+r.work ≤ 1500*(w+1)^3 := by
  have ea := encode_spec a
  have ed := encode_spec d
  have r := divmod_bound d.bits a.bits
  have q := quotient_length d.bits a.bits
  have m := divmod_length d.bits a.bits
  simp only [Nat.size_eq_bits_len] at r q m
  have eg (n : ℕ) (hn : n.size ≤ w) : (encode n).work ≤ 10*(w+1)^3 := by
    calc (encode n).work ≤ 10*(n.size+1)^2 := (encode_spec n).2.2.2
         _ ≤ 10*(w+1)^2 := by gcongr
         _ ≤ 10*(w+1)^3 := by gcongr <;> omega
  have ea' := eg a ha
  have ed' := eg d hd
  have rg : (divmod d.bits a.bits).work ≤ 1200*(w+1)^3 := by
    calc (divmod d.bits a.bits).work ≤ 300*(a.size+1)*(d.size+a.size+2)^2 := r.2
         _ ≤ 300*(w+1)*(2*(w+1))^2 := by gcongr; omega
         _ = 1200*(w+1)^3 := by ring
  simp only [encode_value]
  refine ⟨by omega,by omega,by omega,by omega⟩

theorem floor_bound (q : ℚ) : (floor q).cells ≤ (floor q).work ∧
    (floor q).work ≤ 2000*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)^3 := by
  let w := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
  have qw := rational_widths q
  have hp : w+1 ≤ (w+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 3)
  simp only [floor]
  split
  · dsimp only
    dsimp only [w] at hp; constructor <;> omega
  · generalize hd : encode q.den = d
    generalize hn : encode q.num.natAbs = n
    generalize hr : divmod d.value n.value = r
    generalize hv : decode r.value.1 = v
    have h := division_bundle q.num.natAbs q.den w qw.1 qw.2
    dsimp only at h
    rw [hd,hn,hr] at h
    have v' := decode_spec r.value.1; rw [hv] at v'
    have vg : v.work ≤ 10*(w+1)^3 := by
      calc v.work ≤ 10*(r.value.1.length+1)^2 := v'.2.2
           _ ≤ 10*(w+1)^2 := by gcongr; exact h.1
           _ ≤ 10*(w+1)^3 := by gcongr <;> omega
    dsimp only [w] at h vg hp
    dsimp only
    constructor <;> omega

theorem ceil_bound (q : ℚ) :
    (ceil q).value.length ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+2 ∧
    (ceil q).cells ≤ (ceil q).work ∧ (ceil q).work ≤ 2000*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)^3 := by
  let w := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
  have qw := rational_widths q
  have hp : w+1 ≤ (w+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 3)
  simp only [ceil]
  split
  · dsimp only
    dsimp only [w] at hp; exact ⟨by simp,by omega,by omega⟩
  · generalize hd : encode q.den = d
    generalize hn : encode q.num.natAbs = n
    generalize hr : divmod d.value n.value = r
    generalize ha : any r.value.2 = a
    generalize hl : length r.value.1 = l
    generalize hc : add (max l.value 1) r.value.1 [a.value] false = c
    have h := division_bundle q.num.natAbs q.den w qw.1 qw.2
    dsimp only at h
    rw [hd,hn,hr] at h
    have ac := any_bound r.value.2; rw [ha] at ac
    have lc := length_bound r.value.1; rw [hl] at lc
    have lv : l.value = r.value.1.length := by rw [← hl,length_value]
    have cc := add_bound (max l.value 1) r.value.1 [a.value] false; rw [hc] at cc
    have cl : c.value.length = max l.value 1+1 := by rw [← hc,add_length]
    have cg : c.work ≤ 60*(w+1)^2 := by
      calc c.work ≤ 15*(max l.value 1+1)^2 := cc.2.2
           _ ≤ 15*(2*(w+1))^2 := by gcongr; omega
           _ = 60*(w+1)^2 := by ring
    have lg : l.work ≤ 3*(w+1)^2 := lc.2.trans (by gcongr; exact h.1)
    have mg := maxWork_bound l.value 1
    have h23 : (w+1)^2 ≤ (w+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    dsimp only [w] at h cg lg h23 hp
    dsimp only
    refine ⟨by omega,by omega,?_⟩
    omega

theorem grid_bound (q : ℚ) : (grid q).cells ≤ (grid q).work ∧
    (grid q).work ≤ 10000*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)^3 := by
  let w := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
  dsimp only [grid]
  generalize hc : ceil q = c
  generalize hl : length c.value = l
  generalize ha : add (max l.value 1) c.value [true] false = a
  generalize hd : decode a.value = d
  have cc := ceil_bound q; rw [hc] at cc
  have lc := length_bound c.value; rw [hl] at lc
  have lv : l.value = c.value.length := by rw [← hl,length_value]
  have ac := add_bound (max l.value 1) c.value [true] false; rw [ha] at ac
  have al : a.value.length = max l.value 1+1 := by rw [← ha,add_length]
  have dc := decode_spec a.value; rw [hd] at dc
  have lg : l.work ≤ 27*(w+1)^2 := by
    calc l.work ≤ 3*(c.value.length+1)^2 := lc.2
         _ ≤ 3*(3*(w+1))^2 := by gcongr; dsimp [w]; omega
         _ = 27*(w+1)^2 := by ring
  have ag : a.work ≤ 135*(w+1)^2 := by
    calc a.work ≤ 15*(max l.value 1+1)^2 := ac.2.2
         _ ≤ 15*(3*(w+1))^2 := by gcongr; dsimp [w]; omega
         _ = 135*(w+1)^2 := by ring
  have dg : d.work ≤ 160*(w+1)^2 := by
    calc d.work ≤ 10*(a.value.length+1)^2 := dc.2.2
         _ ≤ 10*(4*(w+1))^2 := by gcongr; dsimp [w]; omega
         _ = 160*(w+1)^2 := by ring
  have mg := maxWork_bound l.value 1
  have h23 : (w+1)^2 ≤ (w+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : w+1 ≤ (w+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ w+1) (by decide : 1 ≤ 3)
  dsimp only [w] at lg ag dg h23 hp
  constructor <;> omega

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- Every branch of floor, ceil and grid retains the original value and complete source costs. -/
theorem grid_interfaces (q : ℚ) :
    (floor q).value = BinomialErased.floor q ∧ (ceil q).value = BinomialErased.ceil q ∧
    (grid q).value = BinomialErased.grid q ∧
    ∀ c ∈ [((floor q).cells,(floor q).work),((ceil q).cells,(ceil q).work),((grid q).cells,(grid q).work)],
      c.1 ≤ c.2 ∧ c.2 ≤ 10000*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)^3 := by
  refine ⟨floor_value q,ceil_value q,grid_value q,?_⟩
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have h := floor_bound q; exact ⟨h.1,h.2.trans (by omega)⟩
  · have h := (ceil_bound q).2; exact ⟨h.1,h.2.trans (by omega)⟩
  · exact grid_bound q

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
