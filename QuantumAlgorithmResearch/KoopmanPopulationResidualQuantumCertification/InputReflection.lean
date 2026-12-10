module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.InputStart
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.SeedConversion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

On the unpacked label register the input reflection is a controlled
zero phase conjugated by a signed interval preparation. Its action on
the original input projector is independent of the phase of alpha.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputReflection

open InverseFourier FourierOutcome LCUWalk TreePreparation
open Qatlib.Concepts.MatrixAccess.RitzPipeline (booleanWordLSBValue)
open scoped BigOperators ComplexConjugate Classical

abbrev Label (L : ℕ) := (MGGSlot × Fin L) × (Bool × Bool)
abbrev labelSize (L : ℕ) := (2*(2*4)*L)*(2*2)

def labelFin (L : ℕ) : Label L ≃ Fin (labelSize L) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr
      ((Equiv.prodCongr finTwoEquiv.symm
        ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 4))).trans finProdFinEquiv)).trans
        finProdFinEquiv) (Equiv.refl (Fin L))).trans finProdFinEquiv)
    ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv

def labelWidth (L : ℕ) : ℕ := Nat.clog 2 (labelSize L)

def embed (L : ℕ) : Label L ↪ Bits (labelWidth L) :=
  (labelFin L).toEmbedding.trans ((Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2)
    (labelSize L))).trans (outputIndex (labelWidth L)).symm.toEmbedding)

theorem embed_index {L : ℕ} (v : Label L) :
    (outputIndex (labelWidth L) (embed L v)).val = (labelFin L v).val := by
  exact congrArg Fin.val ((outputIndex (labelWidth L)).apply_symm_apply
    (Fin.castLEEmb (Nat.le_pow_clog (by decide) (labelSize L)) (labelFin L v)))

theorem label_sign {L : ℕ} (v : Label L) : (labelFin L v).val % 2 = bit v.2.2 := by
  obtain ⟨u,b,c⟩ := v
  have parity (z x : ℕ) : (z+4*x)%2 = z%2 := by omega
  have parity_zero (x : ℕ) : (4*x)%2 = 0 := by omega
  cases c <;> cases b <;> simp [labelFin,finProdFinEquiv,finTwoEquiv,bit,parity,parity_zero]

/-- The original XOR oracle and the conversion circuit use the same
    mixed-radix address, with the label in the low radix. -/
theorem seed_address {n L : ℕ} (v : MGGVertex n) (a : Label L) :
    (seedFin n L (v,a)).val = (labelFin L a).val + labelSize L*(finProdFinEquiv v).val := rfl

theorem seed_quotient_remainder {n L : ℕ} (v : MGGVertex n) (a : Label L) :
    (seedFin n L (v,a)).val / labelSize L = (finProdFinEquiv v).val ∧
    (seedFin n L (v,a)).val % labelSize L = (labelFin L a).val := by
  have ha := (labelFin L a).isLt
  have hm : 0 < labelSize L := Nat.zero_lt_of_lt ha
  rw [seed_address,Nat.add_mul_div_left _ _ hm,Nat.add_mul_mod_self_left,Nat.div_eq_of_lt ha,
    Nat.zero_add,Nat.mod_eq_of_lt ha]
  exact ⟨rfl,rfl⟩

noncomputable def signAt {k : ℕ} (r : Bits k) : ℂ :=
  sign (readBit k r (k-1))

noncomputable def withSign {k : ℕ} (f : Bits k → ℂ) (r : Bits k) : ℂ :=
  signAt r * f r

private theorem sign_sq (b : Bool) : sign b*sign b = 1 := by cases b <;> simp [sign]

private theorem sign_conj (b : Bool) : conj (sign b) = sign b := by cases b <;> simp [sign]

private theorem low_sign {k : ℕ} (r : Bits k) (b : Bool) (h : k ≠ 0)
    (he : (outputIndex k r).val % 2 = bit b) : signAt r = sign b := by
  cases k with
  | zero => exact (h rfl).elim
  | succ j =>
    rw [InputStart.output_low_bit] at he
    change sign (readBit (j+1) r j) = sign b
    cases hb : readBit (j+1) r j <;> cases b <;> simp_all [bit]

private theorem embed_sign {L : ℕ} (v : Label L) : signAt (embed L v) = sign v.2.2 := by
  let k := labelWidth L
  have hL : 0 < L := Nat.zero_lt_of_lt v.1.2.isLt
  have hm : 1 < labelSize L := by dsimp [labelSize]; omega
  have hc : labelSize L ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hk : k ≠ 0 := by
    intro h
    rw [h,pow_zero] at hc
    exact hm.not_ge hc
  have he : (outputIndex k (embed L v)).val % 2 = bit v.2.2 := by
    rw [embed_index,label_sign]
  exact low_sign _ _ hk he

noncomputable def prepared (L : ℕ) : Bits (labelWidth L) → ℂ :=
  withSign (TreePreparation.execute (emit (rangeTree (labelWidth L) (labelSize L)))
    (zeroAmplitude (labelWidth L)))

noncomputable def labelReflection (L : ℕ) (f : Bits (labelWidth L) → ℂ) : Bits (labelWidth L) → ℂ :=
  withSign (PreparedReflection.reflect (emit (rangeTree (labelWidth L) (labelSize L))) (withSign f))

/-- The signed preparation and its adjoint conjugate the zero phase to
    the desired rank-one reflection on all padded label coordinates. -/
theorem labelReflection_eq (L : ℕ) (f : Bits (labelWidth L) → ℂ) (r : Bits (labelWidth L)) :
    labelReflection L f r = f r - 2*TreePreparation.inner (prepared L) f*prepared L r := by
  let t := rangeTree (labelWidth L) (labelSize L)
  let p := TreePreparation.execute (emit t) (zeroAmplitude (labelWidth L))
  have hi : TreePreparation.inner p (withSign f) = TreePreparation.inner (withSign p) f := by
    unfold TreePreparation.inner
    apply Finset.sum_congr rfl
    intro a _
    simp only [withSign,signAt,map_mul,sign_conj]
    ring
  have hs : signAt r*signAt r = 1 := sign_sq _
  have h := PreparedReflection.reflect_eq (emit t) (emit_valid t (range_valid _ _)) (withSign f) r
  change PreparedReflection.reflect (emit t) (withSign f) r =
    withSign f r - 2*TreePreparation.inner p (withSign f)*p r at h
  change signAt r * PreparedReflection.reflect (emit t) (withSign f) r =
    f r - 2 * TreePreparation.inner (withSign p) f * (signAt r * p r)
  rw [h,hi,withSign]
  linear_combination (f r)*hs

noncomputable def padded {L : ℕ} (f : Label L → ℂ) : Bits (labelWidth L) → ℂ :=
  fun r => ∑ a, if embed L a = r then f a else 0

private theorem padded_embed {L : ℕ} (f : Label L → ℂ) (a : Label L) :
    padded f (embed L a) = f a := by
  simp [padded,(embed L).injective.eq_iff]

private theorem norm_label_card (L : ℕ) : Fintype.card (Label L) = labelSize L :=
  (Fintype.card_congr (labelFin L)).trans (Fintype.card_fin _)

private theorem prepared_embed {L : ℕ} (a : Label L) :
    prepared L (embed L a) =
      sign a.2.2 * ((1 / Real.sqrt (labelSize L : ℝ) : ℝ) : ℂ) := by
  unfold prepared withSign
  have hn : 0 < labelSize L := Nat.zero_lt_of_lt (labelFin L a).isLt
  have hw : labelSize L ≤ 2^(labelWidth L) := Nat.le_pow_clog (by decide) _
  rw [execute_zero,range_amplitude _ _ hn hw,embed_index,ite_eq_left (labelFin L a).isLt,embed_sign]

/-- The reflection leaves the padding amplitudes zero whenever they
    were zero on input. This permits clean repacking after mixing. -/
theorem reflection_padding (L : ℕ) (hL : 0 < L) (f : Label L → ℂ)
    (r : Bits (labelWidth L)) (hr : labelSize L ≤ (outputIndex (labelWidth L) r).val) :
    labelReflection L (padded f) r = 0 := by
  have hzero : padded f r = 0 := by
    unfold padded
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right]
    intro hh
    have he := embed_index a
    rw [hh] at he
    exact ((labelFin L a).isLt.not_ge (he ▸ hr))
  have hprep : prepared L r = 0 := by
    have hn : 0 < labelSize L := by dsimp [labelSize]; omega
    have hw : labelSize L ≤ 2^(labelWidth L) := Nat.le_pow_clog (by decide) _
    unfold prepared withSign
    rw [execute_zero,range_amplitude _ _ hn hw,ite_eq_right hr.not_gt,mul_zero]
  rw [labelReflection_eq,hzero,hprep,mul_zero,sub_zero]

private theorem prepared_coeff {L : ℕ} (a : Label L) (α : ℂ)
    (hα : (Fintype.card (Label L) : ℝ)*Complex.normSq α = 1) (b : Label L) :
    conj (prepared L (embed L b)) * prepared L (embed L a) =
      α * sign a.2.2 * conj (α * sign b.2.2) := by
  have hpos : (0 : ℝ) < labelSize L := by exact_mod_cast Nat.zero_lt_of_lt (labelFin L a).isLt
  let h : ℝ := 1 / Real.sqrt (labelSize L : ℝ)
  have hsq : h*h = Complex.normSq α := by
    rw [norm_label_card] at hα
    dsimp [h]
    rw [one_div_mul_one_div, ← pow_two, Real.sq_sqrt hpos.le]
    exact (div_eq_iff (ne_of_gt hpos)).2 (by linarith only [hα])
  rw [prepared_embed,prepared_embed]
  change conj (sign b.2.2 * (h : ℂ)) * (sign a.2.2 * (h : ℂ)) = _
  simp only [map_mul,sign_conj,Complex.conj_ofReal]
  have hs : (h : ℂ)*(h : ℂ) = α*conj α := by
    rw [← Complex.ofReal_mul,hsq,Complex.normSq_eq_conj_mul_self,mul_comm]
  linear_combination (sign a.2.2*sign b.2.2)*hs

/-- For each fixed vertex the conjugated phase gives the original
    signed label reflection on the same amplitudes. -/
theorem labelProjection {n L : ℕ} (α : ℂ)
    (hα : (Fintype.card (Label L) : ℝ)*Complex.normSq α = 1)
    (f : Joint (Seed (MGGVertex n) (MGGSlot × Fin L))) (v : MGGVertex n) (a : Label L) :
    labelReflection L (padded (fun t => f 0 (v,t))) (embed L a) =
      inputReflect α f 0 (v,a) := by
  rw [labelReflection_eq,padded_embed]
  have hsum : TreePreparation.inner (prepared L) (padded (fun t => f 0 (v,t))) =
      ∑ t : Label L, conj (prepared L (embed L t)) * f 0 (v,t) := by
    unfold TreePreparation.inner padded
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [mul_ite,mul_zero]
    simp [Finset.sum_ite_eq]
  rw [hsum]
  have hc : coordinate (0 : Fin 8) 0 = 1 := by simp [coordinate]
  simp only [inputReflect,inputProject,zeroSeed,embedding,hc,one_mul,adjointSeed]
  congr 1
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h := prepared_coeff a α hα t
  linear_combination (2*f 0 (v,t))*h

/-- The original clock condition controls exactly the original
    selector-zero input reflection. -/
noncomputable def onInput {n L : ℕ} (clock : Bool)
    (f : Joint (Seed (MGGVertex n) (MGGSlot × Fin L))) :
    Joint (Seed (MGGVertex n) (MGGSlot × Fin L)) :=
  fun j (v,a) =>
    if clock && decide (j = 0) then
      labelReflection L (padded (fun t => f 0 (v,t))) (embed L a)
    else f j (v,a)

theorem onInput_eq {n L : ℕ} (α : ℂ)
    (hα : (Fintype.card (Label L) : ℝ)*Complex.normSq α = 1)
    (f : Joint (Seed (MGGVertex n) (MGGSlot × Fin L))) (clock : Bool) :
    onInput clock f = if clock then inputReflect α f else f := by
  funext j s
  obtain ⟨v,a⟩ := s
  cases clock
  · rfl
  · by_cases hj : j = 0
    · subst j
      exact labelProjection α hα f v a
    · simp [onInput,hj,inputReflect,inputProject,zeroSeed,coordinate]

inductive Opcode
  | arithmetic (gate : BooleanNative.Gate)
  | labelPrep (gate : PreparationNative.Opcode)
  | labelSign (gate : PhaseMark.Gate)
  | center (gate : PhaseMark.Gate)

/-- XOR-load the binary public divisor into the reserved divisor bank. -/
def loadDivisor (w d : ℕ) : List BooleanNative.Gate :=
  (List.range w).filterMap fun i => if d.testBit i then some (.x (w+i)) else none

private theorem load_bits (w d : ℕ) (s : PrefixControl.WireValues) (j : ℕ) :
    BooleanNative.run (loadDivisor w d) s j =
      (s j ^^ (decide (w ≤ j ∧ j < 2*w) && d.testBit (j-w))) := by
  let g := fun i => if d.testBit i then some (BooleanNative.Gate.x (w+i)) else none
  have h (l : List ℕ) (hn : l.Nodup) (s : PrefixControl.WireValues) :
      BooleanNative.run (l.filterMap g) s j =
        (s j ^^ (decide (∃ i ∈ l, j = w+i) && d.testBit (j-w))) := by
    induction l generalizing s with
    | nil => simp [BooleanNative.run]
    | cons i l ih =>
      have hn' := List.nodup_cons.mp hn
      by_cases hj : j = w+i
      · subst j
        cases hd : d.testBit i
        · rw [List.filterMap_cons_none (show g i = none by simp [g,hd]),ih hn'.2]
          simp [hd]
        · rw [List.filterMap_cons_some (show g i = some (.x (w+i)) by simp [g,hd])]
          change BooleanNative.run (l.filterMap g) (BooleanNative.applyGate s (.x (w+i))) (w+i) = _
          rw [ih hn'.2]
          simp [hn'.1,hd,BooleanNative.applyGate,BooleanNative.Gate.target,BooleanNative.Gate.enable]
      · cases hd : d.testBit i
        · rw [List.filterMap_cons_none (show g i = none by simp [g,hd]), ih hn'.2]
          simp [hj]
        · rw [List.filterMap_cons_some (show g i = some (.x (w+i)) by simp [g,hd])]
          change BooleanNative.run (l.filterMap g) (BooleanNative.applyGate s (.x (w+i))) j = _
          rw [ih hn'.2]
          simp [hj,BooleanNative.applyGate,BooleanNative.Gate.target,BooleanNative.Gate.enable]
  rw [loadDivisor,h _ (List.nodup_range)]
  have he : (∃ i ∈ List.range w, j = w+i) ↔ w ≤ j ∧ j < 2*w := by
    simp only [List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h
      exact ⟨j-w,by omega,by omega⟩
  simp only [he]

/-- The packed register is loaded from the existing oracle address.
    Every other wire, including the shared arithmetic scratch, starts zero. -/
def packedSeed (w address : ℕ) (i : ℕ) : Bool := decide (i < w) && address.testBit i

/-- The real conversion reconstructs the vertex and label
    coordinates of every seed and erases the transport address. -/
theorem packedSeed_conversion {n L : ℕ} (hn : 3 ≤ n) (v : MGGVertex n) (a : Label L) :
    let w := seedWidth n L
    let p := (seedFin n L (v,a)).val
    let s := packedSeed w p
    let u := BooleanNative.run (SeedConversion.convert w)
      (BooleanNative.run (loadDivisor w (labelSize L)) s)
    booleanWordLSBValue w (SeedConversion.bank w (2*w) u) = (finProdFinEquiv v).val ∧
      booleanWordLSBValue w (SeedConversion.bank w (3*w) u) = (labelFin L a).val ∧
      SeedConversion.bank w 0 u = fun _ => false := by
  let w := seedWidth n L
  let p := (seedFin n L (v,a)).val
  let s := packedSeed w p
  let x := BooleanNative.run (loadDivisor w (labelSize L)) s
  have ht : n*n*labelSize L ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hp : p < 2^w := (seedFin n L (v,a)).isLt.trans_le ht
  have hd : labelSize L < 2^w := by
    have hh : 1 < n*n := by nlinarith
    have hL : 0 < labelSize L := Nat.zero_lt_of_lt (labelFin L a).isLt
    exact (by nlinarith : labelSize L < n*n*labelSize L).trans_le ht
  have hdata : SeedConversion.bank w 0 x = fun i => p.testBit i.val := by
    funext i
    simp only [SeedConversion.bank,Nat.zero_add]
    dsimp only [x]
    rw [load_bits]
    simp [s,packedSeed,i.isLt,Nat.not_le_of_lt i.isLt]
  have hdiv : SeedConversion.bank w w x = fun i => (labelSize L).testBit i.val := by
    funext i
    change x (w+i.val) = _
    dsimp only [x]
    rw [load_bits]
    have hi := i.isLt
    simp [s,packedSeed,show ¬w+i.val < w by omega,show w+i.val < 2*w by omega]
  have hz (i : ℕ) (hi : 2*w ≤ i) : x i = false := by
    dsimp only [x]
    rw [load_bits]
    simp [s,packedSeed,show ¬i < w by omega,show ¬i < 2*w by omega]
  have h := SeedConversion.conversion_clean_address w x (fun i hi _ => hz i (by omega))
    (fun i hi _ => hz i hi)
  rw [hdata,hdiv,PackedArithmetic.value_testBit,PackedArithmetic.value_testBit,
    Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hd] at h
  obtain ⟨hq,hr⟩ := seed_quotient_remainder v a
  exact ⟨h.1.trans hq,h.2.1.trans hr,h.2.2⟩

/-- Phase controls 0 through 3 are the clock bit and selector. The
    contiguous suffix addresses the unpacked label in big-endian order. -/
def centerTests (d : ℕ) : List PrefixControl.Condition :=
  [⟨0,true⟩,⟨1,false⟩,⟨2,false⟩,⟨3,false⟩] ++
    (List.range d).map (fun j => ⟨j+4,false⟩)

/-- Emit one controlled packed input reflection, including the two
    basis conversions and the loading and clearing of the divisor.
    The middle mark has the only dependence on clock and selector. -/
def nativeWord (rotations : PreparationNative.RotationWords) (w L : ℕ) : List Opcode :=
  let d := labelWidth L
  let arith := (loadDivisor w (labelSize L) ++ SeedConversion.convert w).map Opcode.arithmetic
  let p := PreparationNative.emitNative rotations (emit (rangeTree d (labelSize L)))
  let z := (InputStart.signMark d).map Opcode.labelSign
  let middle := (PhaseMark.compile (centerTests d) .z).map Opcode.center
  arith ++ z ++ p.reverse.map (fun g => .labelPrep g.adjoint) ++ middle ++
    p.map .labelPrep ++ z ++ arith.reverse

/-- The bound counts every gate of the emitted reflection, including
    both passes of the arithmetic and both flag ladders. -/
theorem nativeWord_length (rotations : PreparationNative.RotationWords) (w L units : ℕ)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    let d := labelWidth L
    (nativeWord rotations w L).length ≤
      248*w^2+104*w+45+2*d+d*(d+1)*(2*d+max 1 units) := by
  let d := labelWidth L
  let t := rangeTree d (labelSize L)
  have hload : (loadDivisor w (labelSize L)).length ≤ w := by
    exact (List.length_filterMap_le _ _).trans (by simp)
  have harith := (SeedConversion.conversion_ledger w).1
  have hp := PreparationNative.native_length rotations d units (emit t) (fun g hg =>
    ⟨emit_valid t (range_valid d (labelSize L)) g hg,PreparationNative.depth_tree t g hg⟩) hr
  have ht : 2*(PreparationNative.emitNative rotations (emit t)).length ≤
      d*(d+1)*(2*d+max 1 units) := calc
    _ ≤ 2*((emit t).length*(2*d+max 1 units)) := Nat.mul_le_mul_left 2 hp
    _ = (2*(emit t).length)*(2*d+max 1 units) := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (range_length d (labelSize L))
  simp only [nativeWord,List.length_append,List.length_map,List.length_reverse,InputStart.signMark,
    PhaseMark.compile_length,List.length_cons,List.length_nil,centerTests,List.length_range]
  change _ ≤ 248*w^2+104*w+45+2*d+d*(d+1)*(2*d+max 1 units)
  have he : (PreparationNative.emitNative rotations (emit (rangeTree (labelWidth L) (labelSize L)))).length =
      (PreparationNative.emitNative rotations (emit t)).length := rfl
  rw [he]
  change _ ≤ _
  omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputReflection
