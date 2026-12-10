import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantCayley
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridDataSize
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordEmitterDefs
import Mathlib.Data.Nat.Size
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# An unreduced four-natural implementation of the same certified grid

Pointwise rational semantics are exactly the original table. The actual
redundant data have a q-only polynomial bit bound. This removes a semantic
need for gcd from this backend, but does not supply its composed TM0 machine.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley PellGateParameters PellRationalSelection

def scale (a : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (z : Gaussian) : Gaussian := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul a z.1, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul a z.2)
def conj (z : Gaussian) : Gaussian := (z.1, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg z.2)
def negate (z : Gaussian) : Gaussian := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg z.1, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg z.2)

def table (k d : ℕ) (i : Triple k) (u v : Fin 2) : Gaussian :=
  let z := phaseData (denominator k) (i.2.1 : ℤ) d
  let a := scale z.1 (phaseData (denominator k) ((i.1 : ℤ) + i.2.2) d)
  let b := scale z.2 (phaseData (denominator k) ((i.1 : ℤ) - i.2.2) d)
  if u = 0 then (if v = 0 then a else b) else if v = 0 then negate (conj b) else conj a

def certifiedTable (k : ℕ) (i : Triple k) (u v : Fin 2) : Gaussian := table k (PellGridTable.tablePrecision k) i u v

theorem scale_values (a : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (z : Gaussian) : values (scale a z) = PellGridTable.scalePair (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value a) (values z) := by
  simp only [values, scale, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul, PellGridTable.scalePair]
theorem conj_values (z : Gaussian) : values (conj z) = PellGridTable.conjPair (values z) := by
  simp only [values, conj, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg, PellGridTable.conjPair]
theorem negate_values (z : Gaussian) : values (negate z) = -values z := by
  simp only [values, negate, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg, Prod.neg_mk]

theorem phase_real (q : ℕ) (j : ℤ) (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (phaseData q j d).1 = (PellGridTable.phaseData q j d).1 :=
  congrArg Prod.fst (phaseData_values q j d)
theorem phase_imag (q : ℕ) (j : ℤ) (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (phaseData q j d).2 = (PellGridTable.phaseData q j d).2 :=
  congrArg Prod.snd (phaseData_values q j d)

theorem table_values (k d : ℕ) (i : Triple k) (u v : Fin 2) :
    values (table k d i u v) = PellGridTable.table k d i u v := by
  dsimp only [table, PellGridTable.table]
  split_ifs <;> simp only [negate_values, conj_values, scale_values, phaseData_values, phase_real, phase_imag]

theorem certified_values (k : ℕ) (i : Triple k) (u v : Fin 2) :
    values (certifiedTable k i u v) = PellGridTable.certifiedTable k i u v := table_values k _ i u v

theorem scale_bound {b : ℕ} {a : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} {z : Gaussian} (ha : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b a) (hz : PairBound b z) :
    PairBound (2 * b + 1) (scale a z) :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound ha hz.1) (by omega), Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound ha hz.2) (by omega)⟩
theorem conj_bound {b : ℕ} {z : Gaussian} (h : PairBound b z) : PairBound b (conj z) := ⟨h.1, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound h.2⟩
theorem negate_bound {b : ℕ} {z : Gaussian} (h : PairBound b z) : PairBound b (negate z) := ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound h.1, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound h.2⟩

theorem table_bound (k d : ℕ) (i : Triple k) (u v : Fin 2) :
    PairBound (2 * phaseBudget (denominator k) d + 1) (table k d i u v) := by
  have hj : (i.2.1 : ℤ).natAbs ≤ 2 * denominator k := by
    simp only [Int.natAbs_natCast]
    have h := i.2.1.isLt
    omega
  have hp : ((i.1 : ℤ) + i.2.2).natAbs ≤ 2 * denominator k := by
    have h := Int.natAbs_add_le (i.1 : ℤ) (i.2.2 : ℤ)
    simp only [Int.natAbs_natCast] at h
    have h1 := i.1.isLt
    have h2 := i.2.2.isLt
    omega
  have hm : ((i.1 : ℤ) - i.2.2).natAbs ≤ 2 * denominator k := by
    have h := Int.natAbs_add_le (i.1 : ℤ) (-(i.2.2 : ℤ))
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at h
    have h1 := i.1.isLt
    have h2 := i.2.2.isLt
    simpa only [sub_eq_add_neg] using
      (show ((i.1 : ℤ) + -(i.2.2 : ℤ)).natAbs ≤ 2 * denominator k by omega)
  have hz := phaseData_bound (denominator k) (i.2.1 : ℤ) d hj
  have ha := scale_bound hz.1 (phaseData_bound (denominator k) _ d hp)
  have hb := scale_bound hz.2 (phaseData_bound (denominator k) _ d hm)
  dsimp only [table]
  split_ifs
  · exact ha
  · exact hb
  · exact negate_bound (conj_bound hb)
  · exact conj_bound ha

def gridBudget (q d : ℕ) : ℕ :=
  1024 * ((4 * (angleBudget q d + d + 4) + 1) * (36000 * q ^ 2) ^ 3 + 1) + 1

def gridPolynomial (q : ℕ) : ℕ := gridBudget q (36000 * q ^ 2)

theorem piBudget_mono {d e : ℕ} (h : d ≤ e) : piBudget d ≤ piBudget e := by
  have hs := Nat.mul_le_mul (Nat.add_le_add_right h 3) (Nat.add_le_add_right h 3)
  dsimp [piBudget]
  nlinarith

theorem gridBudget_mono (q : ℕ) {d e : ℕ} (h : d ≤ e) : gridBudget q d ≤ gridBudget q e := by
  have hp := piBudget_mono h
  have hc : 4 * (angleBudget q d + d + 4) + 1 ≤ 4 * (angleBudget q e + e + 4) + 1 := by unfold angleBudget; omega
  have hm := Nat.mul_le_mul_right ((36000 * q ^ 2) ^ 3) hc
  unfold gridBudget
  nlinarith only [hm]

/-- Bounds every actual stored natural field, with no cancellation credit. -/
theorem certified_bound (k : ℕ) (i : Triple k) (u v : Fin 2) :
    PairBound (gridPolynomial (denominator k)) (certifiedTable k i u v) := by
  let q := denominator k
  let d := PellGridTable.tablePrecision k
  have hdy := (PellGridTable.tablePrecision_scale k).2
  have h8 : 8 ^ d ≤ (36000 * q ^ 2) ^ 3 := by
    have he : (8 : ℕ) ^ d = (2 ^ d) ^ 3 := by
      change (2 ^ 3) ^ d = (2 ^ d) ^ 3
      rw [← pow_mul, Nat.mul_comm 3 d, pow_mul]
    rw [he]
    exact Nat.pow_le_pow_left hdy.le 3
  have hp := Nat.mul_le_mul_left (4 * (angleBudget q d + d + 4) + 1) h8
  have hb : 2 * phaseBudget q d + 1 ≤ gridBudget q d := by
    unfold phaseBudget gridBudget
    nlinarith only [hp]
  have hd : d ≤ 36000 * q ^ 2 := (Nat.lt_two_pow_self (n := d)).le.trans hdy.le
  exact pair_mono (table_bound k d i u v) (hb.trans (gridBudget_mono q hd))

/-- Four original natural fields; this does not canonicalize the rational value. -/
def encode (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  natBits x.num.1 ++ natBits x.num.2 ++ natBits x.den.1 ++ natBits x.den.2

theorem encode_length {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) : (encode x).length ≤ 8 * b + 12 := by
  have hs {n : ℕ} (hn : n ≤ 2 ^ b) : n.bits.length ≤ b + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size hn).trans_eq Nat.size_pow
  have h1 := hs h.1.1
  have h2 := hs h.1.2
  have h3 := hs h.2.1
  have h4 := hs h.2.2
  simp only [encode, List.length_append, natBits]
  simp only [List.length_replicate, List.length_singleton]
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
