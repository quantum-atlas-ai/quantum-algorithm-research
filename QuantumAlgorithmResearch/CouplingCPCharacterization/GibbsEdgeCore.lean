import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-! # The prescribed source of the SAME one-edge, fugacity-one update

Configurations are 0=(2,2), 1=(0,2), 2=(1,2), 3=(2,0), 4=(2,1).
The two occupied colours have weight 1/2, vacancy has weight 1. Site kernels
are literal conditional heat baths. Coupling and Kraus data are independently
defined; no positivity, normalization, or channel property is a model field.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdge

set_option autoImplicit false
noncomputable section
open scoped BigOperators

abbrev State := Fin 5

/-- Swap the two physical sites, preserving the vacancy configuration. -/
def swapSite (x : State) : State :=
  if x = 1 then 3 else if x = 2 then 4 else
  if x = 3 then 1 else if x = 4 then 2 else 0

/-- Express the chosen update in the site-zero configuration ordering. -/
def atSite (site : Bool) (x : State) : State := if site then swapSite x else x

/-- Conditional free-site law in order vacancy, colour zero, colour one. -/
def freeProbability (a : State) : ℝ := if a = 0 then 1 / 2 else 1 / 4

/-- Literal heat bath: preserve the outside configuration, or retain a blocked site. -/
def baseKernel (a x : State) : ℝ :=
  if x < 3 then (if a < 3 then freeProbability a else 0)
  else if a = x then 1 else 0

def kernel (site : Bool) (a x : State) : ℝ :=
  baseKernel (atSite site a) (atSite site x)

/-- The free/free trine pair law, including the common vacancy sector. -/
def freeCoupling (a b x y : State) : ℝ :=
  if a = 0 ∧ b = 0 then 1 / 2
  else if a ≠ 0 ∧ b ≠ 0 then
    (1 + (if a = b then 1 else -1) * (if x = y then 1 else -(1 / 2))) / 8
  else 0

/-- All four context blocks, with the SAME environment across them. -/
def baseCoupling (a b x y : State) : ℝ :=
  if x < 3 then
    if y < 3 then
      if a < 3 ∧ b < 3 then freeCoupling a b x y else 0
    else if a < 3 ∧ b = y then freeProbability a else 0
  else if y < 3 then
    if a = x ∧ b < 3 then freeProbability b else 0
  else if a = x ∧ b = y then 1 else 0

def coupling (site : Bool) (a b x y : State) : ℝ :=
  baseCoupling (atSite site a) (atSite site b) (atSite site x) (atSite site y)

/-- The normalized Gibbs law: vacuum 1/3, each occupied configuration 1/6. -/
def stationary (x : State) : ℝ := if x = 0 then 1 / 3 else 1 / 6

/-- Unnormalized stationary amplitudes; the global partition function cancels. -/
noncomputable def rootWeight (x : State) : ℝ := if x = 0 then 1 else Real.sqrt 2 / 2

/-- The literally weighted Definition-6 source, before cancelling normalization. -/
noncomputable def weightedLift (site : Bool) (A : Operator 5) : Operator 5 := fun x y =>
  ∑ a : State, ∑ b : State,
    (((Real.sqrt (stationary x) * Real.sqrt (stationary y)) /
      (Real.sqrt (stationary a) * Real.sqrt (stationary b)) *
        coupling site a b x y : ℝ) : ℂ) * A a b

/-- Same source with the common stationary normalization cancelled. -/
noncomputable def sourceLift (site : Bool) (A : Operator 5) : Operator 5 := fun x y =>
  ∑ a : State, ∑ b : State,
    ((rootWeight x * rootWeight y / (rootWeight a * rootWeight b) *
      coupling site a b x y : ℝ) : ℂ) * A a b

noncomputable def sourceMap (site : Bool) : Operator 5 →ₗ[ℂ] Operator 5 where
  toFun := sourceLift site
  map_add' := by
    intro A B
    ext x y
    simp [sourceLift, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z A
    ext x y
    simp [sourceLift, Finset.mul_sum, mul_left_comm]

/-- Real local constants in configuration order vacancy, colour zero, colour one. -/
noncomputable def small : ℝ := Real.sqrt 2 / 2
noncomputable def psi (x : State) : ℝ := if x = 0 then small else 1 / 2
noncomputable def planeOne (x : State) : ℝ :=
  if x = 0 then -small / 2 else if x = 1 then 1 / 2 else -(1 / 4)
noncomputable def planeTwo (x : State) : ℝ :=
  if x = 0 then -small * Real.sqrt 3 / 2
  else if x = 1 then 0 else Real.sqrt 3 / 4
noncomputable def minus (a : State) : ℝ :=
  if a = 1 then small else if a = 2 then -small else 0

/-- The four physical Kraus coordinates; blocked inputs share coordinates 0 and 3. -/
noncomputable def baseKraus (r : Fin 4) : Operator 5 := fun x a =>
  if x < 3 ∧ a < 3 then
    if r = 0 then (psi x * (if a = 0 then 0 else small) : ℝ)
    else if r = 1 then (planeOne x * minus a : ℝ)
    else if r = 2 then (planeTwo x * minus a : ℝ)
    else (if a = 0 then psi x else 0 : ℝ)
  else if x = a ∧ ¬x < 3 ∧ (r = 0 ∨ r = 3) then (small : ℝ) else 0

noncomputable def kraus (site : Bool) (r : Fin 4) : Operator 5 := fun x a =>
  baseKraus r (atSite site x) (atSite site a)

/-- Exact classical coupling requirements, with independently specified heat-bath marginals. -/
def IsLegal (site : Bool) : Prop :=
  (∀ a b x y, 0 ≤ coupling site a b x y) ∧
  (∀ a x y, ∑ b, coupling site a b x y = kernel site a x) ∧
  (∀ b x y, ∑ a, coupling site a b x y = kernel site b y) ∧
  (∀ a b x, coupling site a b x x = if a = b then kernel site a x else 0) ∧
  (∀ a b x y, coupling site a b x y = coupling site b a y x)

end
end QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdge
