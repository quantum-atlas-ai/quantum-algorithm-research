import QuantumAlgorithmResearch.DenseHistory.PauliClockAEParameters
import QuantumAlgorithmResearch.DenseHistory.PauliClockReadoutPrecision
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
Three actual AE inputs from the same finite original-cut/preparation data.
Their evolution and coefficient precisions are selected first; the actual
three Cenv words are then counted to select the shared readout precision.
The resulting Input records retain each real pulse list, physical layout,
and own counted signal word. All three contain exactly the supplied Pprep.

This module proves deterministic bias and statistical-radius ledgers, and
the exact clipped threshold target identity. It neither concatenates three
AE runs nor asserts joint success, independent fresh samples, or a median
bound. No density matrix or successful signal law is supplied by a caller.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEInputs

open Matrix TaylorFiniteInstructions
open DyadicClockPulses FilteredEvolution
open scoped Classical Matrix.Norms.L2Operator

/-- Only the original finite inputs; no matrix, density, or output certificate. -/
structure Parameters where
  n : ℕ
  R : ℕ
  hRn : R ≤ n
  q : ℕ
  m : ℕ
  d : ℕ
  e : ℕ
  h : ℕ → ℚ
  J : ℕ → ℚ
  g : ℚ
  S : ℚ
  T : ℚ
  ε : ℚ
  Pprep : List (Instruction (n+e))

def evolutionBits (p : Parameters) : ℕ :=
  PauliClockReadoutPrecision.evolutionBits p.q p.g p.S p.T p.ε

def weightBits (p : Parameters) : ℕ :=
  PauliClockReadoutPrecision.weightBits p.g p.S p.T p.ε

def readoutBits (p : Parameters) : ℕ :=
  PauliClockReadoutPrecision.readoutBits p.n p.R p.hRn p.q p.m p.d p.e p.h p.J p.g p.S p.T p.ε

def mkClockInput (p : Parameters) (ps : List (Pulse p.q)) (primitive : Bool) :
    PauliClockAEStatistics.Input where
  n:=p.n
  R:=p.R
  hRn:=p.hRn
  q:=p.q
  s:=evolutionBits p
  m:=p.m
  d:=p.d
  bw:=weightBits p
  e:=p.e
  br:=readoutBits p
  h:=p.h
  J:=p.J
  ps:=ps
  primitive:=primitive
  Pprep:=p.Pprep

def xD (p : Parameters) : PauliClockAEStatistics.Input :=
  mkClockInput p (staticPulses p.q p.S) false

def xP (p : Parameters) : PauliClockAEStatistics.Input :=
  mkClockInput p (primitivePulses p.q p.S) true

def xQ (p : Parameters) : PauliClockAEStatistics.Input :=
  mkClockInput p (shiftedPulses p.q p.S p.T) true

/-- The shared br producer counts these actual three environment-prefix words. -/
theorem actual_rotationCounts (p : Parameters) :
    (PauliClockReadoutPrecision.rotationCounts p.n p.R p.hRn p.q p.m p.d p.e
      p.h p.J p.g p.S p.T p.ε).staticCount=
        FiniteKnownControlWhole.rotationCount (PauliClockAEStatistics.signal (xD p)) ∧
    (PauliClockReadoutPrecision.rotationCounts p.n p.R p.hRn p.q p.m p.d p.e
      p.h p.J p.g p.S p.T p.ε).primitiveCount=
        FiniteKnownControlWhole.rotationCount (PauliClockAEStatistics.signal (xP p)) ∧
    (PauliClockReadoutPrecision.rotationCounts p.n p.R p.hRn p.q p.m p.d p.e
      p.h p.J p.g p.S p.T p.ε).shiftedCount=
        FiniteKnownControlWhole.rotationCount (PauliClockAEStatistics.signal (xQ p)) :=
  ⟨rfl,rfl,rfl⟩

/-- Definitional agreement with each actual per-table native error ledger. -/
theorem signalBias_input (p : Parameters) (ps : List (Pulse p.q)) (primitive : Bool) :
    PauliClockAEStatistics.signalBias (mkClockInput p ps primitive)=
      PauliClockThreeReadout.pulseError p.n p.R p.hRn p.q (evolutionBits p) p.m p.d
        (weightBits p) p.e (readoutBits p) p.h p.J ps primitive := rfl

noncomputable def biasCombination (p : Parameters) : ℝ :=
  (p.g:ℝ)*((p.T:ℝ)*PauliClockAEStatistics.signalBias (xD p)+
    (p.S:ℝ)*(PauliClockAEStatistics.signalBias (xQ p)+PauliClockAEStatistics.signalBias (xP p)))

/-- The counts are at these very s/bw values, not an earlier source packet. -/
theorem biasCombination_eq_selectedError (p : Parameters) :
    biasCombination p=PauliClockReadoutPrecision.selectedError p.n p.R p.hRn p.q p.m p.d
      p.e p.h p.J p.g p.S p.T p.ε := rfl

theorem bias_budget (p : Parameters) (hε : 0<p.ε) : biasCombination p ≤ (p.ε:ℝ)/8 := by
  rw [biasCombination_eq_selectedError]
  exact PauliClockReadoutPrecision.selectedError_budget p.n p.R p.hRn p.q p.m p.d
    p.e p.h p.J p.g p.S p.T p.ε hε

/-- The same Pprep's marginal and the same exact original-cut expectation. -/
theorem clockSignal_input (p : Parameters) (ps : List (Pulse p.q)) (primitive : Bool) :
    PauliClockAEStatistics.clockSignal (mkClockInput p ps primitive)=
      PauliClockThreeSignal.logicalMean p.R p.q p.m p.d (weightBits p) p.h p.J p.Pprep ps primitive :=
  (PauliClockAEStatistics.targetMean_eq_clockSignal (mkClockInput p ps primitive)).symm

noncomputable def clockCombination (p : Parameters) : ℝ :=
  (p.g:ℝ)*((p.T:ℝ)*PauliClockAEStatistics.clockSignal (xD p)+
    (p.S:ℝ)*(PauliClockAEStatistics.clockSignal (xQ p)-PauliClockAEStatistics.clockSignal (xP p)))

theorem clockCombination_eq_thresholdActualCombination (p : Parameters) :
    clockCombination p=
      Clock.thresholdActualCombination p.q p.m p.d (weightBits p) (p.g:ℝ) (p.T:ℝ) (p.S:ℝ)
        (PauliClockThreeSignal.staticFamily p.R p.q p.h p.J p.Pprep p.S)
        (PauliClockThreeSignal.primitiveFamily p.R p.q p.h p.J p.Pprep p.S)
        (PauliClockThreeSignal.shiftedFamily p.R p.q p.h p.J p.Pprep p.S p.T) := by
  unfold clockCombination xD xQ xP
  rw [clockSignal_input,clockSignal_input,clockSignal_input]
  exact PauliClockThreeSignal.logicalCombination_eq_thresholdActualCombination
    p.R p.q p.m p.d (weightBits p) p.h p.J p.Pprep (p.g:ℝ) p.S p.T

theorem clockCombination_eq_clipped (p : Parameters) :
    clockCombination p=PauliClockThreeReadout.clippedCombination p.R p.q p.m p.d
      (weightBits p) p.h p.J p.Pprep (p.g:ℝ) p.S p.T :=
  clockCombination_eq_thresholdActualCombination p

noncomputable def radiusSum (p : Parameters) : ℝ :=
  PauliClockAEParameters.threeWeightedRadius (xD p) (xP p) (xQ p) p.g p.T p.S p.ε

/-- Three actual single-route radii, without a three-route probability claim. -/
theorem radius_budget (p : Parameters) (hP : reflectionLegal (p.Pprep.map interpret))
    (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T) (hε : 0<p.ε) :
    radiusSum p ≤ 5*(p.ε:ℝ)/16 := by
  have hh:=PauliClockAEParameters.three_weighted_radius_le (xD p) (xP p) (xQ p)
    hP hP hP p.g p.T p.S p.ε hg hT hS hε
  change radiusSum p ≤ 3*(p.ε:ℝ)/16+biasCombination p at hh
  have hb:=bias_budget p hε
  linarith

/-- The additional coefficient error uses actual same-Pprep unit bounds. -/
theorem threshold_error (p : Parameters) (hP : reflectionLegal (p.Pprep.map interpret))
    (hd : Odd p.d) (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T) (hε : 0<p.ε) :
    |clockCombination p-PauliClockThreeReadout.idealCombination p.R p.q p.m p.d
      p.h p.J p.Pprep (p.g:ℝ) p.S p.T| ≤ (p.ε:ℝ)/16 := by
  have hgR : (0:ℝ) ≤ p.g:=by exact_mod_cast hg
  have hh:=PauliClockThreeReadout.ideal_clipped_error p.R p.q p.m p.d (weightBits p)
    p.h p.J p.Pprep hP hd (p.g:ℝ) p.S p.T hgR hS hT
  have hb:=Clock.thresholdPrecision_budget p.g p.T p.S p.ε hε
  rw [clockCombination_eq_clipped,abs_sub_comm]
  exact hh.trans hb

/-- A deterministic ledger for a later three-record estimator consumer.
It retains the primitive subtraction and pays threshold error exactly once. -/
theorem radius_plus_threshold_budget (p : Parameters)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hd : Odd p.d)
    (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T) (hε : 0<p.ε) :
    radiusSum p+|clockCombination p-PauliClockThreeReadout.idealCombination p.R p.q p.m p.d
      p.h p.J p.Pprep (p.g:ℝ) p.S p.T| ≤ 3*(p.ε:ℝ)/8 := by
  have hr:=radius_budget p hP hg hS hT hε
  have ht:=threshold_error p hP hd hg hS hT hε
  linarith

end QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEInputs
