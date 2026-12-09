import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual fixed affine natural arithmetic. Both constants are physically
appended, and the original multiplication and addition machines consume them.
The runtime natural is the sole input; time and space are cubic in its codec length. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine

theorem output_length (scale offset n : ℕ) :
 (natBits (scale*n+offset)).length ≤
 (natBits n).length+2*(natBits scale).length+(natBits offset).length+2 := by
 have hm:=PaidNaturalFraction.product_length_bound scale n
 have ha:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length (n*scale) offset
 rw [Nat.mul_comm scale n]
 simp only [natBits_length] at hm ⊢
 omega

/-- The fixed machine and coefficient precede the sole runtime field. -/
theorem raw_affine (scale offset : ℕ) :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n : ℕ, Runs M (natBits n) (natBits (scale*n+offset))
  (coef*(1+(natBits n).length)^3) (coef*(1+(natBits n).length)^3) := by
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidFixedSuffix.raw_append (natBits scale)
 obtain ⟨qM,CM,M,hCM,hM⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.raw_multiplier
 obtain ⟨qO,CO,O,hCO,hO⟩:=PaidFixedSuffix.raw_append (natBits offset)
 obtain ⟨qA,CA,A,hCA,hA⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder
 let ks:=(natBits scale).length
 let ko:=(natBits offset).length
 let EM:=CM*(1+ks)^3
 let EO:=CO*(1+2*ks)^2
 let EA:=CA*(1+2*ks+ko)^2
 let coef:=CS+EM+EO+EA+3
 let SM:=@composeMachine qS qM S M
 let SMO:=@composeMachine ((qS+1)+qM) qO SM O
 let W:=@composeMachine ((((qS+1)+qM)+1)+qO) qA SMO A
 refine ⟨(((((qS+1)+qM)+1)+qO)+1)+qA,coef,W,by dsimp [coef];omega,?_⟩
 intro n
 let P:=1+(natBits n).length
 have hP:0<P:=by dsimp [P];omega
 have h23:P^2≤P^3:=Nat.pow_le_pow_right hP (by decide:2≤3)
 have h13:1≤P^3:=Nat.one_le_pow 3 P hP
 have hmul:1+(natBits n++natBits scale).length≤(1+ks)*P:=by
  simp only [List.length_append]
  dsimp [P,ks]
  nlinarith [Nat.zero_le ((natBits scale).length*(natBits n).length)]
 have hprod:1+(natBits (n*scale)).length≤(1+2*ks)*P:=by
  have h:=PaidNaturalFraction.product_length_bound scale n
  dsimp [P,ks]
  nlinarith [Nat.zero_le ((natBits scale).length*(natBits n).length)]
 have hadd:1+(natBits (n*scale)++natBits offset).length≤(1+2*ks+ko)*P:=by
  have h:=PaidNaturalFraction.product_length_bound scale n
  simp only [List.length_append]
  dsimp [P,ks,ko]
  nlinarith [Nat.zero_le ((natBits scale).length*(natBits n).length),
   Nat.zero_le ((natBits offset).length*(natBits n).length)]
 have hs:=runs_mono (hS (natBits n)) (Nat.mul_le_mul_left CS h23) (Nat.mul_le_mul_left CS h23)
 have hmfee:CM*(1+(natBits n++natBits scale).length)^3≤EM*P^3:=by
  have h:=Nat.mul_le_mul_left CM (Nat.pow_le_pow_left hmul 3)
  simpa only [EM,Nat.mul_pow,Nat.mul_assoc] using h
 have ho2:CO*(1+(natBits (n*scale)).length)^2≤EO*P^2:=by
  have h:=Nat.mul_le_mul_left CO (Nat.pow_le_pow_left hprod 2)
  simpa only [EO,Nat.mul_pow,Nat.mul_assoc] using h
 have hofee:CO*(1+(natBits (n*scale)).length)^2≤EO*P^3:=
  ho2.trans (Nat.mul_le_mul_left EO h23)
 have ha2:CA*(1+(natBits (n*scale)++natBits offset).length)^2≤EA*P^2:=by
  have h:=Nat.mul_le_mul_left CA (Nat.pow_le_pow_left hadd 2)
  simpa only [EA,Nat.mul_pow,Nat.mul_assoc] using h
 have hafee:CA*(1+(natBits (n*scale)++natBits offset).length)^2≤EA*P^3:=
  ha2.trans (Nat.mul_le_mul_left EA h23)
 have hm:=runs_mono (hM n scale) hmfee hmfee
 have ho:=runs_mono (hO (natBits (n*scale))) hofee hofee
 have ha:=runs_mono (hA (n*scale) offset) hafee hafee
 have hSM:Runs SM (natBits n) (natBits (n*scale))
  (CS*P^3+EM*P^3+1) (CS*P^3+EM*P^3+1):=
  compose_runs S M _ _ _ _ _ _ _ _ _ hs hm (by omega) (by omega) (by omega)
 have hSMO:Runs SMO (natBits n) (natBits (n*scale)++natBits offset)
  (CS*P^3+EM*P^3+1+EO*P^3+1) (CS*P^3+EM*P^3+1+EO*P^3+1):=
  compose_runs SM O _ _ _ _ _ _ _ _ _ hSM ho (by omega) (by omega) (by omega)
 have ht:CS*P^3+EM*P^3+1+EO*P^3+1+EA*P^3+1≤coef*P^3:=by
  dsimp only [coef]
  simp only [Nat.add_mul]
  omega
 have hout:Runs W (natBits n) (natBits (n*scale+offset)) (coef*P^3) (coef*P^3):=
  compose_runs SMO A _ _ _ _ _ _ _ _ _ hSMO ha ht (by omega) (by omega)
 simpa only [Nat.mul_comm n scale] using hout

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
