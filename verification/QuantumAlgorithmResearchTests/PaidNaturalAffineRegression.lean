import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffineRegression

-- A single fixed machine precedes all runtime n; no prepared operands or run premise.
example (scale offset : ℕ) :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n : ℕ, Runs M (natBits n) (natBits (scale*n+offset))
  (coef*(1+(natBits n).length)^3) (coef*(1+(natBits n).length)^3) :=
 PaidNaturalAffine.raw_affine scale offset

-- The two dyadic branch candidates use the actual same ABI.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n : ℕ, Runs M (natBits n) (natBits (2*n+1))
  (coef*(1+(natBits n).length)^3) (coef*(1+(natBits n).length)^3) :=
 PaidNaturalAffine.raw_affine 2 1

-- The generic producer also handles zero scale and zero input.
example (offset : ℕ) :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n : ℕ, Runs M (natBits n) (natBits offset)
  (coef*(1+(natBits n).length)^3) (coef*(1+(natBits n).length)^3) := by
 simpa only [Nat.zero_mul,Nat.zero_add] using PaidNaturalAffine.raw_affine 0 offset

example (scale offset : ℕ) :
 (natBits (scale*0+offset)).length ≤ 1+2*(natBits scale).length+(natBits offset).length+2 := by
 simpa only [show (natBits 0).length=1 from rfl,Nat.mul_zero,Nat.zero_add]
  using PaidNaturalAffine.output_length scale offset 0

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffineRegression
