import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual natural-codec to squared natural fraction. The fraction emitter
and the already paid square perform all literal emission, copying and cleanup.
This is a body leaf for dyadic comparison, not a square-root algorithm. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquare
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

theorem square_ofNat (n : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (n*n) := by
 simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_one]

theorem fraction_length (n : ℕ) :
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)).length=(natBits n).length+5 := by
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat,List.length_append,h0,h1]

/-- A single actual machine precedes all runtime naturals. -/
theorem raw_fraction_square :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n : ℕ, Runs M (natBits n) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (n*n)))
  (coef*(1+(natBits n).length)^3) (coef*(1+(natBits n).length)^3) := by
 obtain ⟨qF,CF,F,hCF,hF⟩:=PaidNaturalFraction.raw_scaled 1
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidFractionSquareRaw.raw_square
 let ES:=343*CS
 let coef:=CF+ES+1
 refine ⟨(qF+1)+qS,coef,@composeMachine qF qS F S,by dsimp [coef];omega,?_⟩
 intro n
 let P:=1+(natBits n).length
 have hP:0<P:=by dsimp [P];omega
 have h13:1≤P^3:=Nat.one_le_pow 3 P hP
 have hn:1+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)).length≤7*P:=by
  rw [fraction_length]
  dsimp [P]
  omega
 have hsfee:CS*(1+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)).length)^3≤ES*P^3:=by
  calc
   _≤CS*(7*P)^3:=Nat.mul_le_mul_left CS (Nat.pow_le_pow_left hn 3)
   _=ES*P^3:=by dsimp [ES];ring
 have hf:Runs F (natBits n) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)) (CF*P^3) (CF*P^3):=by
  simpa only [Nat.one_mul] using hF n
 have hs:=runs_mono (hS (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)) hsfee hsfee
 rw [square_ofNat] at hs
 have ht:CF*P^3+ES*P^3+1≤coef*P^3:=by
  dsimp [coef]
  simp only [Nat.add_mul,Nat.one_mul]
  omega
 have hfspace:CF*P^3≤coef*P^3:=by omega
 have hsspace:ES*P^3≤coef*P^3:=by omega
 exact compose_runs F S _ _ _ _ _ _ _ _ _ hf hs ht hfspace hsspace

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquare
