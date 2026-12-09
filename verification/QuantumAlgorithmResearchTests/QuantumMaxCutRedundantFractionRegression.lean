import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPrimitiveCosts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Every denominator has nonzero difference, but need not be positive or reduced.
-- Zero inversion is total and requires only equality of numerator components.
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x) = (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)⁻¹ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv x
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x + Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add x y
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x y) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x * Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul x y
example {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    Bound (b + c + 2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (b + c + 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x y) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x) :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound hx hy, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx hy, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hx⟩

-- The actual pinned numeric backend is preserved; this is not a new ideal target.
example (x : ℚ) (d : ℕ) : RedundantCayley.values (RedundantCayley.phase (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat x) d) =
    (countedCayleyPhase x d).1 := by rw [RedundantCayley.phase_values, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat]
example (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (RedundantCayley.pi d) = piRatApprox d := RedundantCayley.pi_value d
example (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    RedundantCayley.values (RedundantGridTable.certifiedTable k i u v) = PellGridTable.certifiedTable k i u v :=
  RedundantGridTable.certified_values k i u v

-- Literal q-only polynomial budget on all eight actual stored naturals of a
-- complex entry, including redundant canceling components. No caller size witness.
example (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    let q := PellGateParameters.denominator k
    let C := 36000 * q ^ 2
    let B := 1024 * ((4 * (24 * (C + 3) ^ 2 + 6 * (C + 3) + 10 + 3 * q + 5 + C + 4) + 1) * C ^ 3 + 1) + 1
    let z := RedundantGridTable.certifiedTable k i u v
    z.1.num.1 ≤ 2 ^ B ∧ z.1.num.2 ≤ 2 ^ B ∧ z.1.den.1 ≤ 2 ^ B ∧ z.1.den.2 ≤ 2 ^ B ∧
    z.2.num.1 ≤ 2 ^ B ∧ z.2.num.2 ≤ 2 ^ B ∧ z.2.den.1 ≤ 2 ^ B ∧ z.2.den.2 ≤ 2 ^ B := by
  intro q C B z
  have h := RedundantGridTable.certified_bound k i u v
  exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

-- Encoded data size only: no claim that the whole backend machine is paid.
example (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    let z := RedundantGridTable.certifiedTable k i u v
    (RedundantGridTable.encode z.1).length ≤ 8 * RedundantGridTable.gridPolynomial (PellGateParameters.denominator k) + 12 ∧
    (RedundantGridTable.encode z.2).length ≤ 8 * RedundantGridTable.gridPolynomial (PellGateParameters.denominator k) + 12 :=
  ⟨RedundantGridTable.encode_length (RedundantGridTable.certified_bound k i u v).1,
    RedundantGridTable.encode_length (RedundantGridTable.certified_bound k i u v).2⟩

private def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(9, 4), (1, 3), by decide⟩
private def redundantZero : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(9, 9), (2, 1), by decide⟩
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value negativeDen = -5 / 2 ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv negativeDen) = -2 / 5 := by decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul negativeDen (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv negativeDen)).num = (21, 31) ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul negativeDen (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv negativeDen)).den = (21, 31) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul negativeDen (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv negativeDen)) = 1 := by decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv redundantZero).num = (0, 0) ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv redundantZero).den = (1, 0) := by decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5))).num = (15, 15) ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5))).den = (25, 0) ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5))) = 0 := by decide +kernel
example : RedundantCayley.values (RedundantCayley.loop (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (3 / 5), Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (4 / 5)) 2) =
    (-527 / 625, -336 / 625) := by decide +kernel
example : (RedundantCayley.pi 0).num.2 > 0 ∧ (RedundantCayley.pi 0).den.1 > (piRatApprox 0).den := by decide +kernel

-- Real paid multiplication is available on any two actual stored redundant
-- fields; this is not the whole field circuit or table-generation machine.
example : ∃ (q c : ℕ) (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (s s' : Fin 4),
    let z := RedundantGridTable.certifiedTable k i u v
    let B := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
    Runs M (natBits (RedundantPrimitiveCosts.field z r s) ++ natBits (RedundantPrimitiveCosts.field z r' s'))
      (natBits (RedundantPrimitiveCosts.field z r s * RedundantPrimitiveCosts.field z r' s'))
      (c * (4 * B + 7) ^ 3) (c * (4 * B + 7) ^ 3) := RedundantPrimitiveCosts.multiply_fields
