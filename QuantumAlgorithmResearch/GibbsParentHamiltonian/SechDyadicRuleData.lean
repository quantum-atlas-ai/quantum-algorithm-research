module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Rational atoms of the three finite sech-time rules

These are the named cases of `experiments/certified_barycentric_rule.json`.
Each positive cell supplies its dyadic centroid node `t` and one-sided
mass `wflo`. The mass at zero is the stored tail weight. Physical time is
`β * t` (the positive and negative signs receive the same mass). The
`budget` field is the original exact sum of mesh, tail and rounding
bounds, in units of the plain energy of the matching parent family.

The statements below verify the finite probability data and the rational
conversion of the stored budget by 40/37. They do not prove the analytical
quadrature remainder, identify an exact Gaussian frame with a finite rule,
or establish a physical approximation or gate-cost theorem by themselves.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open scoped BigOperators

/-- Positive half of a symmetric time rule, with a separate atom at zero. -/
structure SechDyadicRule (N : ℕ) where
  positive : Fin N → ℚ × ℚ
  tailMass : ℚ
  budget : ℚ

namespace SechDyadicRule

variable {N : ℕ}

/-- The zero atom and both signed copies of each positive cell. -/
abbrev Atom (N : ℕ) := Option (Fin N × Bool)

/-- Dimensionless signed time. In the stored cells all positive times are dyadic. -/
def timeQ (r : SechDyadicRule N) : Atom N → ℚ
  | none => 0
  | some (i, true) => (r.positive i).1
  | some (i, false) => -(r.positive i).1

/-- Mass of one atom; the listed mass is paid separately at each sign. -/
def weightQ (r : SechDyadicRule N) : Atom N → ℚ
  | none => r.tailMass
  | some (i, _) => (r.positive i).2

/-- Signed physical time for a model at inverse temperature β. -/
noncomputable def physicalTime (r : SechDyadicRule N) (β : ℝ) (j : Atom N) : ℝ :=
  β * (r.timeQ j : ℝ)

/-- The same rational atom mass, embedded in the reals. -/
noncomputable def weight (r : SechDyadicRule N) (j : Atom N) : ℝ :=
  (r.weightQ j : ℝ)

end SechDyadicRule

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- caseA-H0-eps1-4: the original 9-node sech rule, in positive-cell order. -/
def sechRule9 : SechDyadicRule 4 where
  positive := fun i =>
    ([
      (1739 / 16384, 1513 / 4096),
      (705 / 2048, 421 / 4096),
      (19 / 32, 89 / 4096),
      (27 / 32, 9 / 2048)
    ] : List (ℚ × ℚ)).get i
  tailMass := 7 / 2048
  budget := 3101033912437824442529031110199271698916577957527761818762851807162894545695845223780950204700506361842010593457 / 25395665578570410613794932097449798182913738785260959338656634051151241081523536360011919840490641315077082316800

/-- Every signed atom and the zero atom have positive mass, and the mass sums to one. -/
theorem sechRule9_probabilityQ :
    (∀ j, 0 < sechRule9.weightQ j) ∧ (∑ j, sechRule9.weightQ j) = 1 := by
  decide +kernel

/-- All the stored positive nodes are strictly positive. -/
theorem sechRule9_times_pos : ∀ i, 0 < (sechRule9.positive i).1 := by
  decide +kernel

/-- Exact rational threshold, in units of the damped energy after matching-family conversion. -/
theorem sechRule9_relative_budget :
    (40 / 37 : ℚ) * sechRule9.budget ≤ 1 / 7 := by
  decide +kernel

/-- caseB-H0-eps1-10: the original 17-node sech rule, in positive-cell order. -/
def sechRule17 : SechDyadicRule 8 where
  positive := fun i =>
    ([
      (61 / 1024, 7459 / 32768),
      (741 / 4096, 581 / 4096),
      (39 / 128, 9 / 128),
      (1759 / 4096, 535 / 16384),
      (71 / 128, 489 / 32768),
      (2783 / 4096, 223 / 32768),
      (1647 / 2048, 101 / 32768),
      (119 / 128, 23 / 16384)
    ] : List (ℚ × ℚ)).get i
  tailMass := 11 / 4096
  budget := 591031913895950690756374583057020299139759820236237669512744333404355803167714723704393241609983301767379364898257 / 10374174368100903556378469575552010618122171684317899914909263978878339790580927680257519201410110988318220966952960

/-- Every signed atom and the zero atom have positive mass, and the mass sums to one. -/
theorem sechRule17_probabilityQ :
    (∀ j, 0 < sechRule17.weightQ j) ∧ (∑ j, sechRule17.weightQ j) = 1 := by
  decide +kernel

/-- All the stored positive nodes are strictly positive. -/
theorem sechRule17_times_pos : ∀ i, 0 < (sechRule17.positive i).1 := by
  decide +kernel

/-- Exact rational threshold, in units of the damped energy after matching-family conversion. -/
theorem sechRule17_relative_budget :
    (40 / 37 : ℚ) * sechRule17.budget ≤ 1 / 16 := by
  decide +kernel

/-- caseC-Hg-eps1-4: the original 33-node sech rule, in positive-cell order. -/
def sechRule33 : SechDyadicRule 16 where
  positive := fun i =>
    ([
      (191227 / 4194304, 46533 / 262144),
      (144097 / 1048576, 4337 / 32768),
      (241461 / 1048576, 10803 / 131072),
      (169713 / 524288, 779 / 16384),
      (109405 / 262144, 3501 / 131072),
      (33493 / 65536, 975 / 65536),
      (9909 / 16384, 1083 / 131072),
      (11445 / 16384, 601 / 131072),
      (6491 / 8192, 667 / 262144),
      (14517 / 16384, 185 / 131072),
      (16053 / 16384, 205 / 262144),
      (17589 / 16384, 113 / 262144),
      (19125 / 16384, 63 / 262144),
      (20661 / 16384, 35 / 262144),
      (22197 / 16384, 19 / 262144),
      (23733 / 16384, 5 / 131072)
    ] : List (ℚ × ℚ)).get i
  tailMass := 21 / 131072
  budget := 5626274320966609439685409771376765146069814574559439152220047478510480438686339146476437358257455310193161134573311 / 529400214340204003453879384092022434799146044446137484424020903006076777353931212166898558668268373477864614395904000

/-- Every signed atom and the zero atom have positive mass, and the mass sums to one. -/
theorem sechRule33_probabilityQ :
    (∀ j, 0 < sechRule33.weightQ j) ∧ (∑ j, sechRule33.weightQ j) = 1 := by
  decide +kernel

/-- All the stored positive nodes are strictly positive. -/
theorem sechRule33_times_pos : ∀ i, 0 < (sechRule33.positive i).1 := by
  decide +kernel

/-- Exact rational threshold, in units of the damped energy after matching-family conversion. -/
theorem sechRule33_relative_budget :
    (40 / 37 : ℚ) * sechRule33.budget ≤ 1 / 80 := by
  decide +kernel

end QuantumAlgorithmResearch.GibbsParentHamiltonian
