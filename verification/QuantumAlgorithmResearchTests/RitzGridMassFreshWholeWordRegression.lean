import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshWholeWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeAccessSteps
  q1MassAmplitudeAccessWidth q1MassFreshAux q1MassFreshWidth q1MassFreshMassMap
private theorem check_q1_mass_fresh_whole_word :
∀ (N r W0 banks : ℕ) (h0 : 2*N.size+4 ≤ W0) (bank : Fin banks),
  let e := q1MassFreshMassMap N r W0 banks h0 bank
  let gs := (q1MassAmplitudeAccessSteps N r).map (knownWireGateMap e)
  (∀ x y : Reg (q1MassFreshWidth N r W0 banks),
    reflectionProgramMatrix gs x y =
      (if ∀ j : Fin (q1MassFreshWidth N r W0 banks),
        (¬ ∃ i, e i=j) → x j=y j then (1:ℂ) else 0) *
      reflectionProgramMatrix (q1MassAmplitudeAccessSteps N r)
        (fun i => x (e i)) (fun i => y (e i))) ∧
  (∀ x y : Reg (q1MassFreshWidth N r W0 banks),
    (∃ i : Fin (q1MassAmplitudeAccessWidth N r),
      i.val<2*N.size+2 ∧ x (e i) ≠ y (e i)) → reflectionProgramMatrix gs x y=0) ∧
  (∀ i : Fin (q1MassAmplitudeAccessWidth N r),
    (e i).val ≠ 2*N.size ∧ (e i).val ≠ 2*N.size+1) ∧
  (∀ (j : Fin W0), 2*N.size+4 ≤ j.val →
    ¬ ∃ i : Fin (q1MassAmplitudeAccessWidth N r), (e i).val=j.val) ∧
  (∀ (other : Fin banks), bank ≠ other →
    ∀ i j : Fin (q1MassAmplitudeAccessWidth N r),
      2*N.size+2 ≤ i.val → 2*N.size+2 ≤ j.val →
      e i ≠ q1MassFreshMassMap N r W0 banks h0 other j) :=
  q1_mass_fresh_whole_word

-- A changed old row flag gives zero matrix coefficient for arbitrary dirty states.
example (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin banks)
    (j : Fin (q1MassFreshWidth N r W0 banks)) (hj : j.val=2*N.size)
    (x y : Reg (q1MassFreshWidth N r W0 banks)) (hxy : x j≠y j) :
    reflectionProgramMatrix ((q1MassAmplitudeAccessSteps N r).map
      (knownWireGateMap (q1MassFreshMassMap N r W0 banks h0 bank))) x y=0 := by
  have hs := q1_mass_fresh_whole_word N r W0 banks h0 bank
  rw [hs.1 x y]
  have ho : ¬ (∀ k : Fin (q1MassFreshWidth N r W0 banks),
      (¬ ∃ i, q1MassFreshMassMap N r W0 banks h0 bank i=k) → x k=y k) := by
    intro h
    apply hxy
    apply h j
    rintro ⟨i,hi⟩
    have hv := congrArg Fin.val hi
    exact (hs.2.2.1 i).1 (hv.trans hj)
  rw [ite_eq_right ho,zero_mul]

-- A flipped raw wire is forbidden even when its arithmetic work is dirty.
example (N r W0 banks : ℕ) (h0 : 2*N.size+4≤W0) (bank : Fin banks)
    (i : Fin (q1MassAmplitudeAccessWidth N r)) (hi : i.val<2*N.size+2)
    (x y : Reg (q1MassFreshWidth N r W0 banks))
    (hxy : x (q1MassFreshMassMap N r W0 banks h0 bank i)≠
      y (q1MassFreshMassMap N r W0 banks h0 bank i)) :
    reflectionProgramMatrix ((q1MassAmplitudeAccessSteps N r).map
      (knownWireGateMap (q1MassFreshMassMap N r W0 banks h0 bank))) x y=0 :=
  (q1_mass_fresh_whole_word N r W0 banks h0 bank).2.1 x y ⟨i,hi,hxy⟩

#print axioms q1_mass_fresh_whole_word
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
