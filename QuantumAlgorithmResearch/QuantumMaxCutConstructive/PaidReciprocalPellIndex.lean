import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellFirstIndex
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Actual precision-index preparation for reciprocal accuracy. The fixed 32
field is physically appended, multiplied by the original runtime N, and sent
to the actual first-crossing search. Costs are numerical in N. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalPellIndex

def index (N : ℕ) := PellGateParameters.firstIndex (32*N)
def sizeBudget (N : ℕ) := (1+N)^4+(1+32*N)^10+1

theorem threshold_eq (N : ℕ) : PellGateParameters.precisionThreshold (1/(N:ℚ))=32*N := by
 have he:(32:ℚ)/(1/(N:ℚ))=((32*N:ℕ):ℚ):=by push_cast;simp
 rw [PellGateParameters.precisionThreshold,he,Nat.ceil_natCast]
theorem precisionIndex_eq (N : ℕ) : PellGateParameters.precisionIndex (1/(N:ℚ))=index N := by
 rw [PellGateParameters.precisionIndex,threshold_eq];rfl
theorem index_le (N : ℕ) : index N≤32*N:=PellGateParameters.firstIndex_le _
theorem denominator_bounds (N : ℕ) (hN:0<N) :
 32*N≤PellGateParameters.denominator (index N) ∧ PellGateParameters.denominator (index N)<96*N := by
 have h:=PellGateParameters.firstIndex_size (32*N) (by omega)
 change 32*N≤PellGateParameters.denominator (index N) ∧ PellGateParameters.denominator (index N)<3*(32*N) at h
 omega
theorem output_length (N : ℕ) : (natBits (index N)).length≤64*N+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (index N)
 have hi:=index_le N
 rw [natBits_length]
 omega

private theorem raw_threshold :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ N : ℕ,
 Runs M (natBits N) (natBits (32*N)) (coef*(1+N)^4) (coef*(1+N)^4) := by
 obtain ⟨qF,CF,F,hCF,hF⟩:=PaidFixedSuffix.raw_append (natBits 32)
 obtain ⟨qM,CM,M,hCM,hM⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.raw_multiplier
 let coef:=4*CF+3375*CM+1
 refine ⟨(qF+1)+qM,coef,@composeMachine qF qM F M,by dsimp [coef];omega,?_⟩
 intro N
 let u:=1+N
 have hu:1≤u:=by dsimp [u];omega
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le N
 have hf:1+(natBits N).length≤2*u:=by rw [natBits_length];dsimp [u];omega
 have hm:1+(natBits N++natBits 32).length≤15*u:=by
  have h32:(natBits 32).length=13:=by decide
  simp only [List.length_append,h32,natBits_length]
  dsimp [u];omega
 have hu2:u^2≤u^4:=Nat.pow_le_pow_right hu (by decide:2≤4)
 have hu3:u^3≤u^4:=Nat.pow_le_pow_right hu (by decide:3≤4)
 have hu4:1≤u^4:=Nat.one_le_pow 4 u hu
 have hf2:(1+(natBits N).length)^2≤4*u^4:=by
  calc
   _≤(2*u)^2:=Nat.pow_le_pow_left hf 2
   _=4*u^2:=by ring
   _≤_:=Nat.mul_le_mul_left 4 hu2
 have hm3:(1+(natBits N++natBits 32).length)^3≤3375*u^4:=by
  calc
   _≤(15*u)^3:=Nat.pow_le_pow_left hm 3
   _=3375*u^3:=by ring
   _≤_:=Nat.mul_le_mul_left 3375 hu3
 have hrF:=runs_mono (hF (natBits N)) (Nat.mul_le_mul_left CF hf2) (Nat.mul_le_mul_left CF hf2)
 have hrM:=runs_mono (hM N 32) (Nat.mul_le_mul_left CM hm3) (Nat.mul_le_mul_left CM hm3)
 rw [Nat.mul_comm N 32] at hrM
 have ht:CF*(4*u^4)+CM*(3375*u^4)+1≤coef*u^4:=by dsimp [coef];nlinarith only [hu4]
 have hsF:CF*(4*u^4)≤coef*u^4:=by
  calc
   _=(4*CF)*u^4:=by ring
   _≤_:=Nat.mul_le_mul_right _ (by dsimp [coef];omega)
 have hsM:CM*(3375*u^4)≤coef*u^4:=by
  calc
   _=(3375*CM)*u^4:=by ring
   _≤_:=Nat.mul_le_mul_right _ (by dsimp [coef];omega)
 exact compose_runs F M (natBits N) (natBits N++natBits 32) (natBits (32*N)) _ _ _ _ _ _ hrF hrM ht hsF hsM

/-- All actual child machines are fixed before N; the threshold and first
crossing are produced during this run rather than supplied as premises. -/
theorem raw_index :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ N : ℕ,
 Runs M (natBits N) (natBits (index N)) (coef*sizeBudget N) (coef*sizeBudget N) := by
 obtain ⟨qT,CT,T,hCT,hT⟩:=raw_threshold
 obtain ⟨qI,CI,I,hCI,hI⟩:=PaidPellFirstIndex.raw_firstIndex_polynomial
 let coef:=CT+CI+1
 refine ⟨(qT+1)+qI,coef,@composeMachine qT qI T I,by dsimp [coef];omega,?_⟩
 intro N
 let U:=(1+N)^4
 let V:=(1+32*N)^10
 let D:=sizeBudget N
 have hU:U≤D:=by dsimp [D,sizeBudget,U,V];omega
 have hV:V≤D:=by dsimp [D,sizeBudget,U,V];omega
 have hD:1≤D:=by dsimp [D,sizeBudget];omega
 have ht:CT*U+CI*V+1≤coef*D:=by
  calc
   _≤CT*D+CI*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CT hU) (Nat.mul_le_mul_left CI hV)) hD
   _=coef*D:=by dsimp [coef];ring
 exact compose_runs T I (natBits N) (natBits (32*N)) (natBits (index N)) _ _ _ _ _ _
  (hT N) (hI (32*N)) ht (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalPellIndex
