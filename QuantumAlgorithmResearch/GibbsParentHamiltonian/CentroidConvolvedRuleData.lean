module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Literal positive convolved centroid time rules

The atoms and budgets below are exact rationals from
`experiments/certified_centroid_convolved.json`. Times are dimensionless;
the physical time is `β * u`. The displayed atom weights form a probability
law. In the physical operator each atom is a plain **DLL** time parent
(which already includes the physical half mass), summed with the common
multiplier C₀. The original Gaussian proposal filter is still required.

The absolute budget is in units of C₀ times the plain DLL energy. Its
relative budget is in units of the true continuous damped CKG energy,
using the 259/320 coercivity. Lean checks these literal rational budgets,
normalization and positivity. Directed integration of the convolved
density and the analytic remainder bounds are separate certificate inputs.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open scoped BigOperators

/-- Each positive node has one weight at each sign; a separate atom holds all residual mass. -/
structure CentroidConvolvedRule (N : ℕ) where
  positive : Fin N → ℚ × ℚ
  zeroMass : ℚ
  absoluteBudget : ℚ
  relativeBudget : ℚ

namespace CentroidConvolvedRule

variable {N : ℕ}

abbrev Atom (N : ℕ) := Option (Fin N × Bool)

def timeQ (r : CentroidConvolvedRule N) : Atom N → ℚ
  | none => 0
  | some (i, true) => (r.positive i).1
  | some (i, false) => -(r.positive i).1

def weightQ (r : CentroidConvolvedRule N) : Atom N → ℚ
  | none => r.zeroMass
  | some (i, _) => (r.positive i).2

noncomputable def physicalTime (r : CentroidConvolvedRule N) (β : ℝ) (j : Atom N) : ℝ :=
  β * (r.timeQ j : ℝ)

noncomputable def weight (r : CentroidConvolvedRule N) (j : Atom N) : ℝ :=
  (r.weightQ j : ℝ)

end CentroidConvolvedRule

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The 9-atom positive convolved centroid rule; one-sided literal nodes and masses. -/
def centroidConvolvedRule9 : CentroidConvolvedRule 4 where
  positive := fun i =>
    ([
      (18170847 / 134217728, 69251726506507 / 281474976710656),
      (1770952421 / 4294967296, 23259072559525 / 140737488355328),
      (3141260303 / 4294967296, 21738860584389 / 281474976710656),
      (629810289 / 536870912, 1614301176693 / 140737488355328)
    ] : List (ℚ × ℚ)).get i
  zeroMass := 38447999 / 35184372088832
  absoluteBudget := 1398412119696262972581063046671130365455528555612990365905376887219200306513480300401135932556845960809776475737189400265348247719 / 129246595305014238819673969794591054129142979922694382877001289628736250013148638328401774406493435689657287922164263391626002432000
  relativeBudget := 37794922153953053313001703964084604471771042043594334213658834789708116392256224335165836015049890832696661506410524331495898587 / 2827269272297186474180368089256679309075002685808939625434403210628605469037626463433788815142043905711253173297343261691818803200

theorem centroidConvolvedRule9_probabilityQ :
    (∀ j, 0 < centroidConvolvedRule9.weightQ j) ∧ (∑ j, centroidConvolvedRule9.weightQ j) = 1 := by
  decide +kernel

theorem centroidConvolvedRule9_times_pos : ∀ i, 0 < (centroidConvolvedRule9.positive i).1 := by
  decide +kernel

theorem centroidConvolvedRule9_relative_budget :
    0 ≤ centroidConvolvedRule9.absoluteBudget ∧
    (320 / 259 : ℚ) * centroidConvolvedRule9.absoluteBudget = centroidConvolvedRule9.relativeBudget ∧
    centroidConvolvedRule9.relativeBudget ≤ 1 / 70 := by
  decide +kernel

/-- The 17-atom positive convolved centroid rule; one-sided literal nodes and masses. -/
def centroidConvolvedRule17 : CentroidConvolvedRule 8 where
  positive := fun i =>
    ([
      (149570227 / 2147483648, 36574351955909 / 281474976710656),
      (897462933 / 4294967296, 16338687275299 / 140737488355328),
      (373978027 / 1073741824, 1632740336849 / 17592186044416),
      (33175971 / 67108864, 20394299729465 / 281474976710656),
      (1420136853 / 2147483648, 14161827953025 / 281474976710656),
      (1851908999 / 2147483648, 7577032631363 / 281474976710656),
      (4828315977 / 4294967296, 1415336603293 / 140737488355328),
      (816667801 / 536870912, 397929146799 / 281474976710656)
    ] : List (ℚ × ℚ)).get i
  zeroMass := 153791999 / 140737488355328
  absoluteBudget := 17100264625172585433852953485017655533596528267537175714809776714590631861620760361384806995873588798321399618721176593416987784273 / 6333083169945697702164024519934961652328006016212024760973063191808076250644283278091686945918178348793207108186048906189674119168000
  relativeBudget := 17100264625172585433852953485017655533596528267537175714809776714590631861620760361384806995873588798321399618721176593416987784273 / 5125839190674799077689007345822359587352979869371607540912573020869661715365216778205459121852525601054502003188083333447267490201600

theorem centroidConvolvedRule17_probabilityQ :
    (∀ j, 0 < centroidConvolvedRule17.weightQ j) ∧ (∑ j, centroidConvolvedRule17.weightQ j) = 1 := by
  decide +kernel

theorem centroidConvolvedRule17_times_pos : ∀ i, 0 < (centroidConvolvedRule17.positive i).1 := by
  decide +kernel

theorem centroidConvolvedRule17_relative_budget :
    0 ≤ centroidConvolvedRule17.absoluteBudget ∧
    (320 / 259 : ℚ) * centroidConvolvedRule17.absoluteBudget = centroidConvolvedRule17.relativeBudget ∧
    centroidConvolvedRule17.relativeBudget ≤ 1 / 275 := by
  decide +kernel

/-- The 33-atom positive convolved centroid rule; one-sided literal nodes and masses. -/
def centroidConvolvedRule33 : CentroidConvolvedRule 16 where
  positive := fun i =>
    ([
      (133969775 / 4294967296, 4125694863905 / 70368744177664),
      (401909989 / 4294967296, 4033967348793 / 70368744177664),
      (669852207 / 4294967296, 7713626381469 / 140737488355328),
      (29306181 / 134217728, 14424390283541 / 281474976710656),
      (618973117 / 2147483648, 8138462700073 / 140737488355328),
      (1572554269 / 4294967296, 14070890308639 / 281474976710656),
      (14899867 / 33554432, 2940907202383 / 70368744177664),
      (280229681 / 536870912, 9518860923179 / 281474976710656),
      (1303390495 / 2147483648, 4365534738433 / 140737488355328),
      (3008027035 / 4294967296, 3122015383205 / 140737488355328),
      (3438010317 / 4294967296, 4845888968735 / 281474976710656),
      (491648345 / 536870912, 1639834955649 / 140737488355328),
      (4518409121 / 4294967296, 1027295876429 / 140737488355328),
      (5253132941 / 4294967296, 511967275625 / 140737488355328),
      (3128127621 / 2147483648, 380016439933 / 281474976710656),
      (3930411945 / 2147483648, 57535357209 / 281474976710656)
    ] : List (ℚ × ℚ)).get i
  zeroMass := 76896001 / 70368744177664
  absoluteBudget := 1759215153553867639905153488822442165984724292364480044971752981037793013251536152286104642995294476252993486844344183034154286609 / 2326438715490256298754131456302638974324573638608498891786023213317252500236675489911231939316881842413831182598956741049268043776000
  relativeBudget := 1759215153553867639905153488822442165984724292364480044971752981037793013251536152286104642995294476252993486844344183034154286609 / 1882961335349926191804125147444948419843951788748753790539312538278651242379059224646903350884601241203694613416030612286751322931200

theorem centroidConvolvedRule33_probabilityQ :
    (∀ j, 0 < centroidConvolvedRule33.weightQ j) ∧ (∑ j, centroidConvolvedRule33.weightQ j) = 1 := by
  decide +kernel

theorem centroidConvolvedRule33_times_pos : ∀ i, 0 < (centroidConvolvedRule33.positive i).1 := by
  decide +kernel

theorem centroidConvolvedRule33_relative_budget :
    0 ≤ centroidConvolvedRule33.absoluteBudget ∧
    (320 / 259 : ℚ) * centroidConvolvedRule33.absoluteBudget = centroidConvolvedRule33.relativeBudget ∧
    centroidConvolvedRule33.relativeBudget ≤ 1 / 1000 := by
  decide +kernel

end QuantumAlgorithmResearch.GibbsParentHamiltonian
