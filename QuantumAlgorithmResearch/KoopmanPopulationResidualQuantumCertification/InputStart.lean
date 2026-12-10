module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ClockCircuit
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparationNative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The original mixed-radix seed fills an initial interval of the padded
register. The sign is its lowest bit. One range preparation followed by
one Pauli Z therefore supplies the original initial state, up to its
scalar phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputStart

open InverseFourier LCUWalk TreePreparation FourierOutcome
open scoped Classical

abbrev SeedSize (n L : ℕ) := n*n * ((2*(2*4)*L)*(2*2))

def address {n L : ℕ} (v : Seed (MGGVertex n) (MGGSlot × Fin L)) : Bits (seedWidth n L) :=
  (outputIndex (seedWidth n L)).symm
    (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) _) (seedFin n L v))

theorem address_value {n L : ℕ} (v : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    (outputIndex (seedWidth n L) (address v)).val = (seedFin n L v).val := by
  let a : Fin (2^(seedWidth n L)) :=
    Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) _) (seedFin n L v)
  exact congrArg Fin.val ((outputIndex (seedWidth n L)).apply_symm_apply a)

theorem seed_sign {n L : ℕ} (v : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    (seedFin n L v).val % 2 = bit v.2.2.2 := by
  obtain ⟨p,u,b,c⟩ := v
  have parity (z x y : ℕ) : (z+4*x+16*L*4*y)%2 = z%2 := by
    rw [show z+4*x+16*L*4*y = z+2*(2*x+32*L*y) by ring]
    omega
  have parity_zero (x y : ℕ) : (4*x+16*L*4*y)%2 = 0 := by simpa using parity 0 x y
  cases c <;> cases b <;>
    simp [seedFin, finProdFinEquiv, finTwoEquiv, bit, parity, parity_zero]

theorem output_low_bit (k : ℕ) (r : Bits (k+1)) :
    (outputIndex (k+1) r).val % 2 = bit (readBit (k+1) r k) := by
  induction k with
  | zero =>
    obtain ⟨p,⟨⟩⟩ := r
    cases p <;> decide
  | succ k ih =>
    obtain ⟨p,r⟩ := r
    rw [outputIndex_succ]
    change ((outputIndex (k+1) r).val + 2^(k+1) * bit p) % 2 =
      bit (readBit (k+1) r k)
    rw [← ih r, show 2^(k+1) * bit p = 2*(2^k * bit p) by rw [pow_succ]; ac_rfl]
    omega

/-- The padding bit layout and the sign are exactly those of the
    reversible seed oracle. -/
def signMark (w : ℕ) : List PhaseMark.Gate :=
  PhaseMark.compile [⟨w-1,true⟩] .z

/-- The seed initializer uses the same gate alphabet as the selector,
    on the packed seed register. -/
def nativeWord (rotations : PreparationNative.RotationWords) (n L : ℕ) :
    List PreparationNative.PreparedOpcode :=
  let w := seedWidth n L
  let prep := PreparationNative.emitNative rotations (emit (rangeTree w (SeedSize n L)))
  prep.map .prepare ++ (signMark w).map .mark

theorem nativeWord_length (rotations : PreparationNative.RotationWords) (n L units : ℕ)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    let w := seedWidth n L
    2*(nativeWord rotations n L).length ≤ w*(w+1)*(2*w+max 1 units) + 10 := by
  let w := seedWidth n L
  let t := rangeTree w (SeedSize n L)
  have ht := range_valid w (SeedSize n L)
  have hlen := PreparationNative.native_length rotations w units (emit t)
    (fun g hg => ⟨emit_valid t ht g hg, PreparationNative.depth_tree t g hg⟩) hr
  have hp : 2*(PreparationNative.emitNative rotations (emit t)).length ≤
      w*(w+1)*(2*w+max 1 units) := calc
    _ ≤ 2*((emit t).length*(2*w+max 1 units)) := Nat.mul_le_mul_left 2 hlen
    _ = (2*(emit t).length)*(2*w+max 1 units) := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (range_length w (SeedSize n L))
  simp only [nativeWord, List.length_append, List.length_map, signMark, PhaseMark.compile_length,
    List.length_cons, List.length_nil]
  change 2*((PreparationNative.emitNative rotations (emit t)).length+5) ≤
    w*(w+1)*(2*w+max 1 units)+10
  omega

noncomputable def prepare (n L : ℕ) (r : Bits (seedWidth n L)) : ℂ :=
  PhaseMark.run (readBit (seedWidth n L) r) [⟨seedWidth n L-1,true⟩] .z
    (TreePreparation.execute (emit (rangeTree (seedWidth n L) (SeedSize n L)))
      (zeroAmplitude (seedWidth n L)) r)

private theorem signed_coordinate (k : ℕ) (r : Bits (k+1)) (a : ℂ) :
    PhaseMark.run (readBit (k+1) r) [⟨k,true⟩] .z a = sign (readBit (k+1) r k)*a := by
  rw [PhaseMark.run_eq]
  cases h : readBit (k+1) r k <;> simp [h, PrefixControl.Condition.holds, PhaseMark.Phase.value, sign]

/-- Exact intermediate amplitude on every real seed, including
    non-power-of-two grid and assignment dimensions. -/
theorem prepare_eq {n L : ℕ} (h : 0 < seedWidth n L)
    (v : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    prepare n L (address v) =
      sign v.2.2.2 * (↑((1 : ℝ)/Real.sqrt (SeedSize n L : ℝ)) : ℂ) := by
  unfold prepare
  have ht : SeedSize n L ≤ 2^(seedWidth n L) := Nat.le_pow_clog (by decide) _
  rw [execute_zero, range_amplitude (seedWidth n L) (SeedSize n L)
    (Nat.zero_lt_of_lt (seedFin n L v).isLt) ht (address v),
    address_value, ite_eq_left (seedFin n L v).isLt]
  have hh {w : ℕ} (a : ℂ) (r : Bits w) (hw : 0 < w) (b : Bool)
      (hb : (outputIndex w r).val % 2 = bit b) :
      PhaseMark.run (readBit w r) [⟨w-1,true⟩] .z a = sign b*a := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hw)
    have he : readBit (j+1) r j = b := by
      have hm := (output_low_bit j r).symm.trans hb
      cases hq : readBit (j+1) r j <;> cases b <;> simp_all [bit]
    exact (signed_coordinate j r a).trans (congrArg (fun v => sign v*a) he)
  exact hh _ _ h _ ((congrArg (· % 2) (address_value v)).trans (seed_sign v))

/-- The actual range-prepared seed, before the first scheduled clock gate. -/
noncomputable def start (b n L : ℕ) :
    ClockCircuit.State b (Seed (MGGVertex n) (MGGSlot × Fin L)) :=
  fun r => zeroAmplitude b r • zeroSeed (fun v => prepare n L (address v))

noncomputable def phase (L : ℕ) (α : ℂ) : ℂ :=
  α * (Real.sqrt (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ) : ℂ)

theorem phase_unit (L : ℕ) (α : ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    Complex.normSq (phase L α) = 1 := by
  rw [phase, map_mul, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by positivity), mul_comm]
  exact hα

private theorem width_pos {n L : ℕ} (v : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    0 < seedWidth n L := by
  have hn : 0 < n := Nat.zero_lt_of_lt v.1.1.isLt
  have hL : 0 < L := Nat.zero_lt_of_lt v.2.1.2.isLt
  have hsize : 1 < SeedSize n L := by
    have hn' : 1 ≤ n*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn.ne' hn.ne')
    have hh := Nat.mul_le_mul hn' (show 64 ≤ (2*(2*4)*L)*(2*2) by omega)
    exact (by decide : 1 < 1*64).trans_le hh
  have hcap : SeedSize n L ≤ 2^(seedWidth n L) := Nat.le_pow_clog (by decide) _
  by_contra h
  rw [show seedWidth n L = 0 from Nat.eq_zero_of_not_pos h, pow_zero] at hcap
  exact hsize.not_ge hcap

/-- The range circuit realizes the original normalized start vector up
    to the same scalar on every clock, selector and seed coordinate. -/
theorem start_eq (b n L : ℕ) (α : ℂ) :
    ClockCircuit.start (b := b) (V := MGGVertex n) (A := MGGSlot × Fin L) α =
      phase L α • start b n L := by
  funext r j v
  change zeroAmplitude b r * (coordinate 0 j * (α * sign v.2.2.2 * uniform v.1)) =
    phase L α * (zeroAmplitude b r * (coordinate 0 j * prepare n L (address v)))
  simp only [prepare_eq (width_pos v), phase, uniform]
  let P := Fintype.card (MGGVertex n)
  let Q := Fintype.card ((MGGSlot × Fin L) × (Bool × Bool))
  have hcard : SeedSize n L = P*Q :=
    (Fintype.card_fin _).symm.trans ((Fintype.card_congr (seedFin n L)).symm.trans (Fintype.card_prod _ _))
  have hQ : 0 < (Q : ℝ) := by
    let _ : Nonempty ((MGGSlot × Fin L) × (Bool × Bool)) := ⟨v.2⟩
    exact_mod_cast Fintype.card_pos (α := (MGGSlot × Fin L) × (Bool × Bool))
  have hP : 0 < (P : ℝ) := by
    let _ : Nonempty (MGGVertex n) := ⟨v.1⟩
    exact_mod_cast Fintype.card_pos (α := MGGVertex n)
  have hh : ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
      (↑((1 : ℝ)/Real.sqrt (SeedSize n L : ℝ)) : ℂ) = (↑((1 : ℝ)/Real.sqrt (P : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, hcard, Nat.cast_mul, Real.sqrt_mul hP.le]
    congr 1
    field_simp [ne_of_gt (Real.sqrt_pos.2 hQ), ne_of_gt (Real.sqrt_pos.2 hP)]
  rw [← hh]
  ring

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputStart
