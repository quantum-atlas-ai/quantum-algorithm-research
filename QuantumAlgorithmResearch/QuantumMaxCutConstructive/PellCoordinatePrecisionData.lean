import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRuntimeData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalFrameCoordinates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Stored, unreduced coordinate precision at an original runtime Pell index.
This is data and its exact interpretation, not a machine implementation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def q (k : ℕ) := PellGateParameters.denominator k
def square (k : ℕ) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (q k*q k)
def scaled (k : ℕ) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (square k) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000)
def delta (k : ℕ) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv (scaled k)
def width (k : ℕ) := 10000*(1+k)

theorem q_pos (k : ℕ) : 0<q k := (PellGateParameters.positive_and_range k).1
theorem qPos (k : ℕ) : 0<q k := q_pos k

theorem delta_value (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta k)=1/(1000*(q k:ℚ)^2) := by
 simp only [delta,scaled,square,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,Nat.cast_mul]
 ring

theorem delta_pos (k : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta k) := by
 rw [delta_value]
 have hq : (0:ℚ)<q k := by exact_mod_cast q_pos k
 positivity

theorem cast_scoreTolerance (k : ℕ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta k):ℝ)=PellRationalSelection.scoreTolerance k := by
 rw [delta_value]
 simp [PellRationalSelection.scoreTolerance,q]

theorem delta_at_precision (ζ : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta (PellGateParameters.precisionIndex ζ))=
 RationalFrameCoordinates.coordinatePrecision ζ := delta_value _

theorem square_bound (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*k) (square k) := by
 have hq : q k≤2^(2*k) := (PellRuntimeData.pair_bound k).2
 have h:=Nat.mul_le_mul hq hq
 have hp : (2:ℕ)^(2*k)*(2:ℕ)^(2*k)=2^(4*k) := by rw [← pow_add]; congr 1; omega
 exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (h.trans_eq hp)

theorem literal_bound : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound 10 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide)
theorem scaled_bound (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*k+11) (scaled k) :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (square_bound k) literal_bound
theorem delta_bound (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*k+11) (delta k) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound (scaled_bound k)
theorem literal_length : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000)).length=26 := by decide

theorem q_nat_length (k : ℕ) : (natBits (q k)).length≤width k := by
 have hb : (q k).bits.length≤2*k+1 := by
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size (PellRuntimeData.pair_bound k).2).trans_eq Nat.size_pow
 rw [natBits_length]
 unfold width
 omega

theorem square_length (k : ℕ) : (RedundantGridTable.encode (square k)).length≤width k := by
 have h:=RedundantGridTable.encode_length (square_bound k)
 unfold width
 omega

theorem scaled_input_length (k : ℕ) :
 (RedundantGridTable.encode (square k)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000)).length≤width k := by
 have h:=RedundantGridTable.encode_length (square_bound k)
 simp only [List.length_append,literal_length]
 unfold width
 omega

theorem scaled_length (k : ℕ) : (RedundantGridTable.encode (scaled k)).length≤width k := by
 have h:=RedundantGridTable.encode_length (scaled_bound k)
 unfold width
 omega

theorem delta_length (k : ℕ) : (RedundantGridTable.encode (delta k)).length≤width k := by
 have h:=RedundantGridTable.encode_length (delta_bound k)
 unfold width
 omega

theorem width_mono {k l : ℕ} (h:k≤l) : width k≤width l := by unfold width; omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionData
