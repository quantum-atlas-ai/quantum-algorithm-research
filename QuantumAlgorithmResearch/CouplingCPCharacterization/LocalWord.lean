import QuantumAlgorithmResearch.CouplingCPCharacterization.ScaffoldSemantics
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Literal fixed-angle local word

The recipe is a finite proof normal form for the candidate emitter. `ccx`
and `ch` expand to their paid 15/17-letter words, never unit-cost gates.
The nine local positions are low/high, three environment bits, free flag,
and three clean AND work bits. A wire injection places them in any register.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

inductive Atom where
  | x (t : Fin 9)
  | h (t : Fin 9)
  | t (t : Fin 9)
  | tdg (t : Fin 9)
  | cx (c t : Fin 9)
  | ccx (a b t : Fin 9) (inverse : Bool := false)
  | ch (c t : Fin 9)
  deriving DecidableEq

def atomCode {N : ℕ} (wire : Fin 9 → Fin N) : Atom → List FiniteGateCode
  | .x t => [.x (wire t).val]
  | .h t => [.h (wire t).val]
  | .t t => [.t (wire t).val]
  | .tdg t => [.tdg (wire t).val]
  | .cx c t => [.cx (wire c).val (wire t).val]
  | .ccx a b t inverse =>
      let word := toffoliCode (wire a).val (wire b).val (wire t).val
      if inverse then finiteWordAdjoint word else word
  | .ch c t => controlledHCode (wire c).val (wire t).val

def atomLegal : Atom → Bool
  | .cx c t | .ch c t => decide (c ≠ t)
  | .ccx a b t _ => decide (a ≠ b ∧ a ≠ t ∧ b ≠ t)
  | _ => true

private def reverseLadder (pre : List Atom) : List Atom :=
  pre.reverse.map (fun g => match g with
    | .ccx a b t inverse => .ccx a b t (!inverse)
    | _ => g)

private def ladderMore (flag : Fin 9) : List (Fin 9) → List (Fin 9) → List Atom × Fin 9
  | [], _ => ([], flag)
  | c :: cs, w :: ws =>
      let next := ladderMore w cs ws
      (.ccx flag c w :: next.1, next.2)
  | _ :: _, [] => ([], flag)

private def andLadder : List (Fin 9) → List (Fin 9) → List Atom × Fin 9
  | [c], _ => ([], c)
  | a :: b :: cs, w :: ws =>
      let next := ladderMore w cs ws
      (.ccx a b w :: next.1, next.2)
  | _, _ => ([], 5)

private inductive Kind where
  | x | h | t | tdg

private def primitive (kind : Kind) (target : Fin 9) : Atom :=
  match kind with
  | .x => .x target
  | .h => .h target
  | .t => .t target
  | .tdg => .tdg target

private def controlled (kind : Kind) (target : Fin 9) (controls : List (Fin 9)) : List Atom :=
  match controls, kind with
  | [], _ => [primitive kind target]
  | [c], .x => [.cx c target]
  | [a, b], .x => [.ccx a b target]
  | _, _ =>
      let pre := andLadder controls [6, 7, 8]
      let middle := match kind with
        | .h => [.ch pre.2 target]
        | .x => [.cx pre.2 target]
        | .t | .tdg =>
            let anc := ([6, 7, 8] : List (Fin 9)).getD (controls.length - 1) 6
            Atom.ccx pre.2 target anc false :: primitive kind anc :: Atom.ccx pre.2 target anc true :: []
      pre.1 ++ middle ++ reverseLadder pre.1

private def controlledWord (word : List Atom) (controls : List (Fin 9)) : List Atom :=
  word.flatMap (fun g => match g with
    | .x t => controlled .x t controls
    | .h t => controlled .h t controls
    | .t t => controlled .t t controls
    | .tdg t => controlled .tdg t controls
    | .cx c t => controlled .x t (controls ++ [c])
    | _ => [])

private def negative (word : List Atom) (wires : List (Fin 9)) : List Atom :=
  wires.map Atom.x ++ word ++ wires.reverse.map Atom.x

private def quarter (t : Fin 9) : List Atom := [.tdg t, .tdg t, .h t, .t t, .h t, .t t, .t t]

/-- The exact local recipe, in head-first order, with paid controls and inverses. -/
def atoms : List Atom :=
  let low : Fin 9 := 0
  let high : Fin 9 := 1
  let a : Fin 9 := 2
  let b : Fin 9 := 3
  let c : Fin 9 := 4
  let free : Fin 9 := 5
  negative (controlled .h low [free, high]) [high] ++
  ([(low, a), (high, b), (b, c)] : List (Fin 9 × Fin 9)).flatMap (fun uv =>
    controlledWord [.cx uv.1 uv.2, .cx uv.2 uv.1, .cx uv.1 uv.2] [free]) ++
  controlledWord (quarter high ++ [.x high]) [free] ++
  negative (controlled .h low [free, high]) [high] ++
  controlledWord ([.t a, .t a, .t a, .t a, .h b, .cx a b, .h b, .cx a b]) [free] ++
  controlled .h a [free, b] ++ controlledWord [.cx a b] [free] ++
  ([1, 2] : List ℕ).flatMap (fun symbol =>
    let neg := ([low, high].zip ([0, 1] : List ℕ)).filterMap (fun wi =>
      if symbol.testBit wi.2 then none else some wi.1)
    negative (controlledWord (List.replicate symbol [.cx a b, .cx b a]).flatten
      [free, low, high]) neg) ++
  negative (controlledWord (quarter c ++ [.x c]) [free]) [free]

def word {N : ℕ} (wire : Fin 9 → Fin N) : List FiniteGateCode := atoms.flatMap (atomCode wire)

theorem atoms_legal : atoms.all atomLegal = true := by decide +kernel

theorem word_length {N : ℕ} (wire : Fin 9 → Fin N) : (word wire).length = 1415 := by
  simp only [word, List.length_flatMap]
  have hlen (g : Atom) : (atomCode wire g).length = (atomCode id g).length := by
    cases g <;> simp [atomCode, controlledHCode_length, finiteWordAdjoint]
    split <;> simp [toffoliCode_length]
  simp_rw [hlen]
  decide +kernel

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
