import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
/-!
# Actual hard-core bit updates

Frozen supporting interface SW-HC-RAW: graph vertices are `Fin n`, a configuration
is an n-bit function, and the update tests only the selected vertex's neighbors.
These definitions do not enumerate independent sets, use stationary weights,
or define a different coupling. A shared pair of vertex and coin is used for
both trajectories. Real Hamming distance is a finite sum of disagreements.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart

open scoped BigOperators
set_option autoImplicit false

variable {n : ℕ}

/-- Every occupied vertex has empty neighbors. -/
def hcLegal (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ v u, G.Adj v u → x v = true → x u = false

instance hcLegal_decidable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) : Decidable (hcLegal G x) :=
  inferInstanceAs (Decidable (∀ v u, G.Adj v u → x v = true → x u = false))

/-- All neighbors of the selected vertex are empty. -/
def hcFree (G : SimpleGraph (Fin n)) (v : Fin n) (x : Fin n → Bool) : Prop :=
  ∀ u, G.Adj v u → x u = false

instance hcFree_decidable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (x : Fin n → Bool) : Decidable (hcFree G v x) :=
  inferInstanceAs (Decidable (∀ u, G.Adj v u → x u = false))

def hcFreeBit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (x : Fin n → Bool) : Bool := decide (hcFree G v x)

/-- Literal shared-Bernoulli heat-bath update; no state-space lookup occurs. -/
def hcRawUpdate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x v (b && hcFreeBit G v x)

/-- A proof-level real potential for the actual pair of n-bit configurations. -/
noncomputable def hcDistance (x y : Fin n → Bool) : ℝ :=
  ∑ i, if x i = y i then 0 else 1

end QuantumAlgorithmResearch.CouplingWarmStart
