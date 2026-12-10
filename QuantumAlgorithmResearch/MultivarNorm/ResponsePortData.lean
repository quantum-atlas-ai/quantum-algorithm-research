module

public import QuantumAlgorithmResearch.MultivarNorm.TailGradeFrameData
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackLayersData
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackPathData
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.EquivFin
/-! # Coefficient-defined feedback ports for every signal dimension

Column flattening only relabels coordinates. Active and saved frames use the
same relabeling, so their actual swaps remain numerical tensor signal identity.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {X J Aux : Type} [Fintype X]

/-- The same finite column address map is used on the active and saved bank. -/
noncomputable def responseSignalIndex (S : Type) [Fintype S] (r : ℕ) :
    (Fin r × S) ≃ Fin (r * Fintype.card S) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Lift a known numerical grade and flatten only its input column addresses. -/
noncomputable def responsePortFrame (S : Type) [Fintype S] [DecidableEq S]
    (Jst : Matrix Aux X ℂ) (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    Matrix (Aux × S) (Fin (responseGradeRank H s * Fintype.card S)) ℂ :=
  (Matrix.kronecker (Jst * responseGradeFrame H s) (1 : Matrix S S ℂ)).submatrix
    id (responseSignalIndex S (responseGradeRank H s)).symm

/-- A real feedback port obtained from one known grade and two known banks. -/
noncomputable def responseFeedbackPort (S : Type) [Fintype S] [DecidableEq S]
    (Jst Jsave : Matrix Aux X ℂ) (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    FeedbackPort (Aux × S) where
  rank := responseGradeRank H s * Fintype.card S
  active := responsePortFrame S Jst H s
  saved := responsePortFrame S Jsave H s

/-- Close all D known grades in ascending order, retaining zero-rank grades. -/
noncomputable def responseFeedbackPorts (S : Type) [Fintype S] [DecidableEq S]
    (Jst Jsave : Matrix Aux X ℂ) (H : List J → EuclideanSpace ℂ X) (D : ℕ) :
    List (FeedbackPort (Aux × S)) :=
  List.ofFn (fun s : Fin D => responseFeedbackPort S Jst Jsave H (s : ℕ))

/-- The numerical projector that covers the entire response span. -/
noncomputable def responseGradeProjector (H : List J → EuclideanSpace ℂ X) (D : ℕ) :
    Matrix X X ℂ :=
  ∑ s : Fin D, responseGradeFrame H (s : ℕ) * (responseGradeFrame H (s : ℕ))ᴴ

end QuantumAlgorithmResearch.MultivarNorm
