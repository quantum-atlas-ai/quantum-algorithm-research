import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshWordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Original four fields to the original R05 byte codec of the original mesh
-- word. Neither a Frozen LegalWord header nor prepared addresses are inputs.
example : ∃ (states : ℕ) (P : PellMeshWordResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r s t : ℕ,
 Runs M (natBits k++(natBits r++(natBits s++natBits t)))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (PellGateParameters.meshCodes k r s t)))
  (coef*PellMeshWordResources.budget P (natBits k++(natBits r++(natBits s++natBits t))).length
   (PellGateParameters.denominator k) (r+s+t))
  (coef*PellMeshWordResources.budget P (natBits k++(natBits r++(natBits s++natBits t))).length
   (PellGateParameters.denominator k) (r+s+t)) := PellMeshWordResources.raw_word

example (k r s t : ℕ) : PaidPellR05Word.word (PellGateParameters.meshIndex k t)
 (PellGateParameters.meshIndex k s) (PellGateParameters.meshIndex k r)=
 LocalMacroCompiler.onWire (0 : Fin 1) (PellGateParameters.meshCodes k r s t) :=
 PellMeshWordResources.word_eq_meshCodes k r s t

example : PellGateParameters.meshCodes 2 1 2 3=
 List.replicate 4 FixedGateExecution.OneQubitOpcode.rz++(List.replicate 1 .ry++List.replicate 3 .rz) := by
 simp only [PellGateParameters.meshCodes,PellMeshAddressRecurrence.meshIndex_eq_mod,
  PellGateParameters.zCodes,PellGateParameters.yCodes]
 norm_num [PellMeshAddressRecurrence.coefficient,PellGateParameters.denominator,
  PellGateParameters.numerator,PellGateParameters.pair]
