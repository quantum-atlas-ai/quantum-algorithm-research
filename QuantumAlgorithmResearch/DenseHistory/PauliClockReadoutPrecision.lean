import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeReadout
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
A finite acyclic precision schedule for the actual three Born readouts.
First s is selected from the three retained descriptor counts and bw from
the existing threshold schedule. Only after fixing these two values are
the three real environment-prefix words inspected for their rotation
counts. Finally br is selected from those exact counts. Neither the words
whose rotations are counted nor their widths depend on br.

The resulting evolution and readout-controller contributions each spend
epsilon/16; their sum is epsilon/8. Actual threshold approximation adds at
most epsilon/16. The final consumer uses the same legal finite Pprep and
Odd d, with no signal-success, free density, or reset premise. Zero weights
and zero clock width do not delete any actual word or descriptor. This
does not select q, the polynomial/clock parameters, or AE sample counts.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockReadoutPrecision

open Matrix TaylorFiniteInstructions
open DyadicClockPulses FilteredEvolution
open scoped Classical Matrix.Norms.L2Operator

def staticTerms (q : ℕ) : ℕ := q+1
def primitiveTerms (q : ℕ) : ℕ := (q+1)^2
def shiftedTerms (q : ℕ) : ℕ := (q+1)^2+1

def lengthWeight (q : ℕ) (g S T : ℚ) : ℚ :=
  g*(T*(staticTerms q : ℚ)+S*((shiftedTerms q : ℚ)+(primitiveTerms q : ℚ)))

def evolutionBits (q : ℕ) (g S T ε : ℚ) : ℕ :=
  Clock.dyadicBits (32*lengthWeight q g S T/ε)

def weightBits (g S T ε : ℚ) : ℕ := Clock.thresholdPrecision g T S ε

structure RotationCounts where
  staticCount : ℕ
  primitiveCount : ℕ
  shiftedCount : ℕ

/-- These are actual finite list reads, all at the already chosen s and bw.
Pprep and br do not occur in the signal-word constructor. -/
def rotationCounts (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ) (h J : ℕ → ℚ)
    (g S T ε : ℚ) : RotationCounts :=
  let s := evolutionBits q g S T ε
  let bw := weightBits g S T ε
  { staticCount := FiniteKnownControlWhole.rotationCount
      (PaidPauliClockReadout.signal n R hRn q s m d bw e h J (staticPulses q S) false)
    primitiveCount := FiniteKnownControlWhole.rotationCount
      (PaidPauliClockReadout.signal n R hRn q s m d bw e h J (primitivePulses q S) true)
    shiftedCount := FiniteKnownControlWhole.rotationCount
      (PaidPauliClockReadout.signal n R hRn q s m d bw e h J (shiftedPulses q S T) true) }

def rotationWeight (r : RotationCounts) (g S T : ℚ) : ℚ :=
  g*(T*(r.staticCount : ℚ)+S*((r.shiftedCount : ℚ)+(r.primitiveCount : ℚ)))

/-- The last schedule entry reads the three counts once and performs finite
rational arithmetic. It does not recursively choose s, bw, or a new word. -/
def readoutBits (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ) (h J : ℕ → ℚ)
    (g S T ε : ℚ) : ℕ :=
  let r := rotationCounts n R hRn q m d e h J g S T ε
  Clock.dyadicBits (256*rotationWeight r g S T/ε)

private theorem scaled_sixteenth_budget_rat (a ε c : ℚ) (hε : 0<ε) :
    c*a/(2 : ℚ)^(Clock.dyadicBits (16*c*a/ε))≤ε/16 := by
  have hb := Clock.dyadicBits_bound (16*c*a/ε)
  have hh := (div_le_iff₀ hε).mp hb
  have hp : (0 : ℚ)<(2 : ℚ)^(Clock.dyadicBits (16*c*a/ε)) := by positivity
  apply (div_le_iff₀ hp).mpr
  nlinarith

theorem evolution_budget_rat (q : ℕ) (g S T ε : ℚ) (hε : 0<ε) :
    2*lengthWeight q g S T/(2 : ℚ)^(evolutionBits q g S T ε)≤ε/16 := by
  simpa only [evolutionBits,show (16 : ℚ)*2=32 by norm_num] using
    scaled_sixteenth_budget_rat (lengthWeight q g S T) ε 2 hε

theorem evolution_budget (q : ℕ) (g S T ε : ℚ) (hε : 0<ε) :
    2*(lengthWeight q g S T : ℝ)/(2 : ℝ)^(evolutionBits q g S T ε)≤(ε : ℝ)/16 := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr (evolution_budget_rat q g S T ε hε)
  push_cast at hh
  exact hh

theorem readout_budget_rat (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ) (h J : ℕ → ℚ)
    (g S T ε : ℚ) (hε : 0<ε) :
    16*rotationWeight (rotationCounts n R hRn q m d e h J g S T ε) g S T/
        (2 : ℚ)^(readoutBits n R hRn q m d e h J g S T ε)≤ε/16 := by
  simpa only [readoutBits,show (16 : ℚ)*16=256 by norm_num] using
    scaled_sixteenth_budget_rat
      (rotationWeight (rotationCounts n R hRn q m d e h J g S T ε) g S T) ε 16 hε

theorem readout_budget (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ) (h J : ℕ → ℚ)
    (g S T ε : ℚ) (hε : 0<ε) :
    16*(rotationWeight (rotationCounts n R hRn q m d e h J g S T ε) g S T : ℝ)/
        (2 : ℝ)^(readoutBits n R hRn q m d e h J g S T ε)≤(ε : ℝ)/16 := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr (readout_budget_rat n R hRn q m d e h J g S T ε hε)
  push_cast at hh
  exact hh

/-- This is the existing actual error ledger at the selected finite precisions. -/
noncomputable def selectedError (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (g S T ε : ℚ) : ℝ :=
  PauliClockThreeReadout.combinationError n R hRn q (evolutionBits q g S T ε) m d
    (weightBits g S T ε) e (readoutBits n R hRn q m d e h J g S T ε) h J (g : ℝ) S T

/-- The split uses actual list lengths and the three exact counted words.
In particular no count at a different precision is silently substituted. -/
theorem selectedError_split (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (g S T ε : ℚ) :
    selectedError n R hRn q m d e h J g S T ε=
      2*(lengthWeight q g S T : ℝ)/(2 : ℝ)^(evolutionBits q g S T ε)+
      16*(rotationWeight (rotationCounts n R hRn q m d e h J g S T ε) g S T : ℝ)/
        (2 : ℝ)^(readoutBits n R hRn q m d e h J g S T ε) := by
  simp only [selectedError,PauliClockThreeReadout.combinationError,PauliClockThreeReadout.pulseError,
    staticPulses_length,primitivePulses_length,shiftedPulses_length,
    lengthWeight,rotationWeight,rotationCounts,staticTerms,primitiveTerms,shiftedTerms]
  push_cast
  ring

theorem selectedError_budget (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (g S T ε : ℚ) (hε : 0<ε) :
    selectedError n R hRn q m d e h J g S T ε≤(ε : ℝ)/8 := by
  rw [selectedError_split]
  calc
    _ ≤ (ε : ℝ)/16+(ε : ℝ)/16 := add_le_add
      (evolution_budget q g S T ε hε) (readout_budget n R hRn q m d e h J g S T ε hε)
    _ = _ := by ring

noncomputable def selectedActual (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e))) (g S T ε : ℚ) : ℝ :=
  PauliClockThreeReadout.actualCombination n R hRn q (evolutionBits q g S T ε) m d
    (weightBits g S T ε) e (readoutBits n R hRn q m d e h J g S T ε) h J Pprep (g : ℝ) S T

/-- All physical signal premises are discharged by the same legal Pprep.
No Odd d hypothesis is needed to compare to actual clipped coefficients. -/
theorem actual_clipped_selected (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (g S T ε : ℚ)
    (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) (hε : 0<ε) :
    |selectedActual n R hRn q m d e h J Pprep g S T ε-
      PauliClockThreeReadout.clippedCombination R q m d (weightBits g S T ε)
        h J Pprep (g : ℝ) S T|≤(ε : ℝ)/8 := by
  have hgr : (0 : ℝ)≤(g : ℝ) := by exact_mod_cast hg
  have hh := PauliClockThreeReadout.actual_clipped_error n R hRn q (evolutionBits q g S T ε)
    m d (weightBits g S T ε) e (readoutBits n R hRn q m d e h J g S T ε)
    h J Pprep hP (g : ℝ) S T hgr hS hT
  exact hh.trans (selectedError_budget n R hRn q m d e h J g S T ε hε)

/-- The additional epsilon/16 is exactly the pre-existing actual threshold
budget at bw; its signal-unit premises were proved by ThreeReadout. -/
theorem actual_ideal_selected (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (hd : Odd d) (g S T ε : ℚ)
    (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) (hε : 0<ε) :
    |selectedActual n R hRn q m d e h J Pprep g S T ε-
      PauliClockThreeReadout.idealCombination R q m d h J Pprep (g : ℝ) S T|≤
        3*(ε : ℝ)/16 := by
  have hgr : (0 : ℝ)≤(g : ℝ) := by exact_mod_cast hg
  have hh := PauliClockThreeReadout.actual_ideal_error n R hRn q (evolutionBits q g S T ε)
    m d (weightBits g S T ε) e (readoutBits n R hRn q m d e h J g S T ε)
    h J Pprep hP hd (g : ℝ) S T hgr hS hT
  have ht : (g : ℝ)*((T : ℝ)+2*(S : ℝ))*(2/(2 : ℝ)^(weightBits g S T ε))≤
      (ε : ℝ)/16 := Clock.thresholdPrecision_budget g T S ε hε
  calc
    _ ≤ selectedError n R hRn q m d e h J g S T ε+
        (g : ℝ)*((T : ℝ)+2*(S : ℝ))*(2/(2 : ℝ)^(weightBits g S T ε)) := hh
    _ ≤ (ε : ℝ)/8+(ε : ℝ)/16 := add_le_add
      (selectedError_budget n R hRn q m d e h J g S T ε hε) ht
    _ = _ := by ring

theorem actual_ideal_quarter (n R : ℕ) (hRn : R ≤ n) (q m d e : ℕ)
    (h J : ℕ → ℚ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (hd : Odd d) (g S T ε : ℚ)
    (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) (hε : 0<ε) :
    |selectedActual n R hRn q m d e h J Pprep g S T ε-
      PauliClockThreeReadout.idealCombination R q m d h J Pprep (g : ℝ) S T|≤(ε : ℝ)/4 := by
  have hh := actual_ideal_selected n R hRn q m d e h J Pprep hP hd g S T ε hg hS hT hε
  have he : (0 : ℝ)<(ε : ℝ) := by exact_mod_cast hε
  linarith

end QuantumAlgorithmResearch.DenseHistory.PauliClockReadoutPrecision
