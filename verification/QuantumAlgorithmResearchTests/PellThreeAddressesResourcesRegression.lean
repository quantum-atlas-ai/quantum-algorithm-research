import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Exact original t/s/r addresses, with no address or run supplied.
example : ∃ (states : ℕ) (P : PellThreeAddressesBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r s t : ℕ,
 Runs M (natBits k++(natBits r++(natBits s++natBits t)))
  (natBits (PellGateParameters.meshIndex k t)++
   (natBits (PellGateParameters.meshIndex k s)++natBits (PellGateParameters.meshIndex k r)))
  (coef*PellThreeAddressesBounds.sizeBudget P (natBits k++(natBits r++(natBits s++natBits t))).length
   (PellGateParameters.denominator k) (r+s+t))
  (coef*PellThreeAddressesBounds.sizeBudget P (natBits k++(natBits r++(natBits s++natBits t))).length
   (PellGateParameters.denominator k) (r+s+t)) := PellThreeAddressesResources.raw_addresses

example (P : PellThreeAddressesBounds.Constants) (q : ℕ) {n N a b : ℕ} (hn:n ≤ N) (ha:a ≤ b) :
 PellThreeAddressesBounds.sizeBudget P n q a ≤ PellThreeAddressesBounds.sizeBudget P N q b :=
 PellThreeAddressesBounds.sizeBudget_mono P q hn ha
