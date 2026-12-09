import QuantumAlgorithmResearch.CouplingCPCharacterization.Implementation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Whole-prefix comparison for the SAME contextual program

The five finite scaffolds are slices of the actual frozen program, not supplied
unitary oracles. Only its four literal trine-word occurrences are replaced in
the ideal comparison. No source-channel equivalence is assumed or asserted here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false

/-- Slice the five unchanged, paid finite scaffolds from the actual branch. -/
def prefixPart (site : Bool) (i : Fin 5) : List FiniteGateCode :=
  match i.val with
  | 0 => (contextualWord site).take 319
  | 1 => ((contextualWord site).drop 411).take 77
  | 2 => ((contextualWord site).drop 580).take 79
  | 3 => ((contextualWord site).drop 751).take 77
  | _ => (contextualWord site).drop 920

/-- Reverse chronological factors: only the four trine occurrences vary with U. -/
noncomputable def prefixFactors (site : Bool) (U : Matrix Bool Bool ℂ) :
    List (Matrix (Reg 11) (Reg 11) ℂ) :=
  [finiteCodeWordMatrix 11 (prefixPart site 4), wireGate 11 5 U,
   finiteCodeWordMatrix 11 (prefixPart site 3), (wireGate 11 5 U).conjTranspose,
   finiteCodeWordMatrix 11 (prefixPart site 2), (wireGate 11 5 U).conjTranspose,
   finiteCodeWordMatrix 11 (prefixPart site 1), wireGate 11 5 U,
   finiteCodeWordMatrix 11 (prefixPart site 0)]

/-- The actual finite-code unitary prefix; no macro gate is counted instead. -/
noncomputable def actualPrefix (site : Bool) : Matrix (Reg 11) (Reg 11) ℂ :=
  finiteCodeWordMatrix 11 (contextualWord site)

/-- Ideal comparison on the entire physical register, including all padding. -/
noncomputable def idealPrefix (site : Bool) : Matrix (Reg 11) (Reg 11) ℂ :=
  (prefixFactors site trineTarget).prod

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
