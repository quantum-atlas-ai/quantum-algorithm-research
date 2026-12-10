import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSourceCore
import QuantumAlgorithmResearch.CouplingCPCharacterization.Classical
set_option backward.isDefEq.respectTransparency false
/-! # Shared-random-map obstruction for the SAME local/tagged source

The grand representation ranges over arbitrary finite random-map families.
The two-outcome cut functional is the existing three-input binary witness,
transported to selected inputs and outputs of the actual source alphabet.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstruction

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

/-- Same classical notion, without fixing a particular alphabet size or atom count. -/
def HasGrand {I : Type*} (C : I → I → I → I → ℝ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (f : Fin r → I → I),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
    ∀ a b x y, C a b x y =
      ∑ k, p k * (if f k x = a ∧ f k y = b then 1 else 0)

/-- Select three input points and two output symbols, not a full quotient channel. -/
def cut {I : Type*} (C : I → I → I → I → ℝ) (a b x y z : I) : ℝ :=
  2 * (C a a x x + C b b x x + C a a y y + C b b y y + C a a z z + C b b z z) -
  3 * (C a b x y + C b a x y + C a b x z + C b a x z + C a b y z + C b a y z)

end
end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstruction
