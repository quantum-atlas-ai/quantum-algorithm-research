import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEInputs
import QuantumAlgorithmResearch.DenseHistory.PaidAEMedian
import QuantumAlgorithmResearch.DenseHistory.PaidThreeWordProduct
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
One actual all-zero execution of three complete paid AE-median words.
Each route retains its own physical width and original finite preparation;
the two primitive routes share precision values, not a preparation oracle.
The estimator reads the three actual disjoint blocks and computes a rational
g[T medianD+S(medianQ-medianP)]. Its target is the existing same-Pprep
rational-weight idealCombination. No independent-sampling law is a premise.

Three true physical marginals and a finite union bound give failure at most
eta for radius 3 epsilon/8. This does not include spatial, quadrature,
polynomial-kernel or full-Hamiltonian tail errors. No unmeasured work is
postselected; physical width and gate budgets include all three fresh words.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEMedian

open Matrix TaylorFiniteInstructions
open PauliClockThreeAEInputs
open scoped Classical BigOperators Matrix.Norms.L2Operator

def rounds (η : ℚ) : ℕ := PaidAEMedian.confidenceRounds (η/3)

def routeWidth (x : PauliClockAEStatistics.Input) (w ε η : ℚ) : ℕ :=
  PaidAEMedian.width x (PauliClockAEParameters.counterBits w ε) (rounds η)

def routeWord (x : PauliClockAEStatistics.Input) (w ε η : ℚ) :
    List (Instruction (routeWidth x w ε η)) :=
  PaidAEMedian.instructions x (PauliClockAEParameters.counterBits w ε) (rounds η)

def routeEstimate (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (z : Reg (routeWidth x w ε η)) : ℚ :=
  PaidAEMedian.estimate x (PauliClockAEParameters.counterBits w ε)
    (PauliClockAEParameters.decoderBits w ε) (rounds η) z

noncomputable def routeRadius (x : PauliClockAEStatistics.Input) (w ε : ℚ) : ℝ :=
  PauliClockAEStatistics.radius x (2^(PauliClockAEParameters.counterBits w ε))
    (PauliClockAEParameters.decoderBits w ε)

noncomputable def routeFailure (x : PauliClockAEStatistics.Input) (w ε η : ℚ) :
    Finset (Reg (routeWidth x w ε η)) :=
  PaidAEMedian.failureEvent x (PauliClockAEParameters.counterBits w ε)
    (PauliClockAEParameters.decoderBits w ε) (rounds η)

theorem mem_routeFailure (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (z : Reg (routeWidth x w ε η)) : z∈routeFailure x w ε η ↔
      routeRadius x w ε < |(routeEstimate x w ε η z:ℝ)-PauliClockAEStatistics.clockSignal x| := by
  constructor
  · intro hz
    exact (Finset.mem_filter.mp hz).2
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,hz⟩

private theorem good_of_not_routeFailure (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (z : Reg (routeWidth x w ε η)) (hz : z∉routeFailure x w ε η) :
    |(routeEstimate x w ε η z:ℝ)-PauliClockAEStatistics.clockSignal x| ≤ routeRadius x w ε :=
  le_of_not_gt (fun h => hz ((mem_routeFailure x w ε η z).mpr h))

theorem routeWord_legal (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((routeWord x w ε η).map interpret) :=
  (PaidAEMedian.resources x (PauliClockAEParameters.counterBits w ε) (rounds η) hP).1

/-- The marginal law is that of this actual fresh word, not a supplied iid law. -/
theorem route_failure_probability (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) (hη : 0<η) :
    MeasureProb (PaidFreshWordProduct.singleOutput (routeWord x w ε η))
      (routeFailure x w ε η) ≤ (η:ℝ)/3 := by
  have hthird : 0<η/3:=by positivity
  have hh:=PaidAEMedian.confidence_failure x (PauliClockAEParameters.counterBits w ε)
    (PauliClockAEParameters.decoderBits w ε) (PauliClockAEParameters.counterBits_positive w ε)
    hP (η/3) hthird
  simpa only [routeWord,routeFailure,rounds,PaidAEMedian.failureEvent,
    PaidAEMedian.confidenceEstimate,PaidAEMedian.instructions,PaidAEMedian.output,
    PaidFreshWordProduct.singleOutput,PaidFreshWordProduct.output,routeWidth,
    PaidAEMedian.width,Rat.cast_div,Rat.cast_ofNat] using hh

def widthD (p : Parameters) (η : ℚ) : ℕ := routeWidth (xD p) (p.g*p.T) p.ε η
def widthP (p : Parameters) (η : ℚ) : ℕ := routeWidth (xP p) (p.g*p.S) p.ε η
def widthQ (p : Parameters) (η : ℚ) : ℕ := routeWidth (xQ p) (p.g*p.S) p.ε η
def width (p : Parameters) (η : ℚ) : ℕ := widthD p η+(widthP p η+widthQ p η)

theorem width_eq_fresh (p : Parameters) (η : ℚ) :
    width p η=
      (2*rounds η+1)*PaidAEMedian.singleWidth (xD p)
        (PauliClockAEParameters.counterBits (p.g*p.T) p.ε)+
      ((2*rounds η+1)*PaidAEMedian.singleWidth (xP p)
        (PauliClockAEParameters.counterBits (p.g*p.S) p.ε)+
       (2*rounds η+1)*PaidAEMedian.singleWidth (xQ p)
        (PauliClockAEParameters.counterBits (p.g*p.S) p.ε)) := rfl

def wordD (p : Parameters) (η : ℚ) := routeWord (xD p) (p.g*p.T) p.ε η
def wordP (p : Parameters) (η : ℚ) := routeWord (xP p) (p.g*p.S) p.ε η
def wordQ (p : Parameters) (η : ℚ) := routeWord (xQ p) (p.g*p.S) p.ε η

def instructions (p : Parameters) (η : ℚ) : List (Instruction (width p η)) :=
  PaidThreeWordProduct.instructions (wordD p η) (wordP p η) (wordQ p η)

noncomputable def output (p : Parameters) (η : ℚ) : QState (Reg (width p η)) :=
  PaidThreeWordProduct.output (wordD p η) (wordP p η) (wordQ p η)

theorem output_eq_run (p : Parameters) (η : ℚ) :
    output p η=Run 1 (reflectionCompile ((instructions p η).map interpret))
      (Ket (ZeroStr (width p η))) := rfl

def readD (p : Parameters) (η : ℚ) := PaidThreeWordProduct.read0 (widthD p η) (widthP p η) (widthQ p η)
def readP (p : Parameters) (η : ℚ) := PaidThreeWordProduct.read1 (widthD p η) (widthP p η) (widthQ p η)
def readQ (p : Parameters) (η : ℚ) := PaidThreeWordProduct.read2 (widthD p η) (widthP p η) (widthQ p η)

def estimate (p : Parameters) (η : ℚ) (z : Reg (width p η)) : ℚ :=
  p.g*(p.T*routeEstimate (xD p) (p.g*p.T) p.ε η (readD p η z)+
    p.S*(routeEstimate (xQ p) (p.g*p.S) p.ε η (readQ p η z)-
      routeEstimate (xP p) (p.g*p.S) p.ε η (readP p η z)))

noncomputable def target (p : Parameters) : ℝ :=
  PauliClockThreeReadout.idealCombination p.R p.q p.m p.d p.h p.J p.Pprep (p.g:ℝ) p.S p.T

noncomputable def failureEvent (p : Parameters) (η : ℚ) : Finset (Reg (width p η)) :=
  Finset.univ.filter (fun z => 3*(p.ε:ℝ)/8 < |(estimate p η z:ℝ)-target p|)

noncomputable def badD (p : Parameters) (η : ℚ) : Finset (Reg (width p η)) :=
  PaidThreeWordProduct.event (widthD p η) (widthP p η) (widthQ p η)
    (routeFailure (xD p) (p.g*p.T) p.ε η ×ˢ (Finset.univ ×ˢ Finset.univ))

noncomputable def badP (p : Parameters) (η : ℚ) : Finset (Reg (width p η)) :=
  PaidThreeWordProduct.event (widthD p η) (widthP p η) (widthQ p η)
    (Finset.univ ×ˢ (routeFailure (xP p) (p.g*p.S) p.ε η ×ˢ Finset.univ))

noncomputable def badQ (p : Parameters) (η : ℚ) : Finset (Reg (width p η)) :=
  PaidThreeWordProduct.event (widthD p η) (widthP p η) (widthQ p η)
    (Finset.univ ×ˢ (Finset.univ ×ˢ routeFailure (xQ p) (p.g*p.S) p.ε η))

private theorem mem_triple0 (N0 N1 N2 : ℕ) (S0 : Finset (Reg N0))
    (z : Reg (N0+(N1+N2))) :
    z∈PaidThreeWordProduct.event N0 N1 N2 (S0 ×ˢ (Finset.univ ×ˢ Finset.univ)) ↔
      PaidThreeWordProduct.read0 N0 N1 N2 z∈S0 := by
  constructor
  · intro hz
    exact (Finset.mem_product.mp ((PaidThreeWordProduct.mem_event N0 N1 N2 _ z).mp hz)).1
  · intro hz
    apply (PaidThreeWordProduct.mem_event N0 N1 N2 _ z).mpr
    exact Finset.mem_product.mpr ⟨hz,Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩

private theorem mem_triple1 (N0 N1 N2 : ℕ) (S1 : Finset (Reg N1))
    (z : Reg (N0+(N1+N2))) :
    z∈PaidThreeWordProduct.event N0 N1 N2 (Finset.univ ×ˢ (S1 ×ˢ Finset.univ)) ↔
      PaidThreeWordProduct.read1 N0 N1 N2 z∈S1 := by
  constructor
  · intro hz
    exact (Finset.mem_product.mp
      (Finset.mem_product.mp ((PaidThreeWordProduct.mem_event N0 N1 N2 _ z).mp hz)).2).1
  · intro hz
    apply (PaidThreeWordProduct.mem_event N0 N1 N2 _ z).mpr
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩⟩

private theorem mem_triple2 (N0 N1 N2 : ℕ) (S2 : Finset (Reg N2))
    (z : Reg (N0+(N1+N2))) :
    z∈PaidThreeWordProduct.event N0 N1 N2 (Finset.univ ×ˢ (Finset.univ ×ˢ S2)) ↔
      PaidThreeWordProduct.read2 N0 N1 N2 z∈S2 := by
  constructor
  · intro hz
    exact (Finset.mem_product.mp
      (Finset.mem_product.mp ((PaidThreeWordProduct.mem_event N0 N1 N2 _ z).mp hz)).2).2
  · intro hz
    apply (PaidThreeWordProduct.mem_event N0 N1 N2 _ z).mpr
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hz⟩⟩

theorem mem_badD (p : Parameters) (η : ℚ) (z : Reg (width p η)) :
    z∈badD p η ↔ readD p η z∈routeFailure (xD p) (p.g*p.T) p.ε η := by
  exact mem_triple0 (widthD p η) (widthP p η) (widthQ p η) _ z

theorem mem_badP (p : Parameters) (η : ℚ) (z : Reg (width p η)) :
    z∈badP p η ↔ readP p η z∈routeFailure (xP p) (p.g*p.S) p.ε η := by
  exact mem_triple1 (widthD p η) (widthP p η) (widthQ p η) _ z

theorem mem_badQ (p : Parameters) (η : ℚ) (z : Reg (width p η)) :
    z∈badQ p η ↔ readQ p η z∈routeFailure (xQ p) (p.g*p.S) p.ε η := by
  exact mem_triple2 (widthD p η) (widthP p η) (widthQ p η) _ z

theorem badD_probability (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hη : 0<η) :
    MeasureProb (output p η) (badD p η) ≤ (η:ℝ)/3 := by
  have hm : MeasureProb (output p η) (badD p η)=
      MeasureProb (PaidFreshWordProduct.singleOutput (wordD p η))
        (routeFailure (xD p) (p.g*p.T) p.ε η) :=
    PaidThreeWordProduct.output_marginal0
      (N0:=widthD p η) (N1:=widthP p η) (N2:=widthQ p η)
      (wordD p η) (wordP p η) (wordQ p η)
      (routeWord_legal (xD p) (p.g*p.T) p.ε η hP)
      (routeWord_legal (xP p) (p.g*p.S) p.ε η hP)
      (routeWord_legal (xQ p) (p.g*p.S) p.ε η hP) _
  exact hm.trans_le (route_failure_probability (xD p) (p.g*p.T) p.ε η hP hη)

theorem badP_probability (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hη : 0<η) :
    MeasureProb (output p η) (badP p η) ≤ (η:ℝ)/3 := by
  have hm : MeasureProb (output p η) (badP p η)=
      MeasureProb (PaidFreshWordProduct.singleOutput (wordP p η))
        (routeFailure (xP p) (p.g*p.S) p.ε η) :=
    PaidThreeWordProduct.output_marginal1
      (N0:=widthD p η) (N1:=widthP p η) (N2:=widthQ p η)
      (wordD p η) (wordP p η) (wordQ p η)
      (routeWord_legal (xD p) (p.g*p.T) p.ε η hP)
      (routeWord_legal (xP p) (p.g*p.S) p.ε η hP)
      (routeWord_legal (xQ p) (p.g*p.S) p.ε η hP) _
  exact hm.trans_le (route_failure_probability (xP p) (p.g*p.S) p.ε η hP hη)

theorem badQ_probability (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hη : 0<η) :
    MeasureProb (output p η) (badQ p η) ≤ (η:ℝ)/3 := by
  have hm : MeasureProb (output p η) (badQ p η)=
      MeasureProb (PaidFreshWordProduct.singleOutput (wordQ p η))
        (routeFailure (xQ p) (p.g*p.S) p.ε η) :=
    PaidThreeWordProduct.output_marginal2
      (N0:=widthD p η) (N1:=widthP p η) (N2:=widthQ p η)
      (wordD p η) (wordP p η) (wordQ p η)
      (routeWord_legal (xD p) (p.g*p.T) p.ε η hP)
      (routeWord_legal (xP p) (p.g*p.S) p.ε η hP)
      (routeWord_legal (xQ p) (p.g*p.S) p.ε η hP) _
  exact hm.trans_le (route_failure_probability (xQ p) (p.g*p.S) p.ε η hP hη)

private theorem radiusSum_eq (p : Parameters) :
    radiusSum p=(p.g:ℝ)*((p.T:ℝ)*routeRadius (xD p) (p.g*p.T) p.ε+
      (p.S:ℝ)*(routeRadius (xQ p) (p.g*p.S) p.ε+routeRadius (xP p) (p.g*p.S) p.ε)) := by
  unfold radiusSum PauliClockAEParameters.threeWeightedRadius PauliClockAEParameters.weightedRadius routeRadius
  push_cast
  ring

private theorem estimate_error_of_good (p : Parameters) (η : ℚ) (z : Reg (width p η))
    (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T)
    (hD : |(routeEstimate (xD p) (p.g*p.T) p.ε η (readD p η z):ℝ)-
      PauliClockAEStatistics.clockSignal (xD p)| ≤ routeRadius (xD p) (p.g*p.T) p.ε)
    (hP : |(routeEstimate (xP p) (p.g*p.S) p.ε η (readP p η z):ℝ)-
      PauliClockAEStatistics.clockSignal (xP p)| ≤ routeRadius (xP p) (p.g*p.S) p.ε)
    (hQ : |(routeEstimate (xQ p) (p.g*p.S) p.ε η (readQ p η z):ℝ)-
      PauliClockAEStatistics.clockSignal (xQ p)| ≤ routeRadius (xQ p) (p.g*p.S) p.ε) :
    |(estimate p η z:ℝ)-clockCombination p| ≤ radiusSum p := by
  have hgR : (0:ℝ) ≤ p.g:=by exact_mod_cast hg
  have hSR : (0:ℝ) ≤ p.S:=by exact_mod_cast hS
  have hTR : (0:ℝ) ≤ p.T:=by exact_mod_cast hT
  have hh:=PauliClockThreeReadout.combination_abs_error (p.g:ℝ) (p.T:ℝ) (p.S:ℝ)
    (routeEstimate (xD p) (p.g*p.T) p.ε η (readD p η z):ℝ)
    (routeEstimate (xP p) (p.g*p.S) p.ε η (readP p η z):ℝ)
    (routeEstimate (xQ p) (p.g*p.S) p.ε η (readQ p η z):ℝ)
    (PauliClockAEStatistics.clockSignal (xD p)) (PauliClockAEStatistics.clockSignal (xP p))
    (PauliClockAEStatistics.clockSignal (xQ p))
    (routeRadius (xD p) (p.g*p.T) p.ε) (routeRadius (xP p) (p.g*p.S) p.ε)
    (routeRadius (xQ p) (p.g*p.S) p.ε) hgR hTR hSR hD hP hQ
  rw [← radiusSum_eq] at hh
  simpa only [estimate,clockCombination,Rat.cast_mul,Rat.cast_add,Rat.cast_sub] using hh

theorem failure_subset (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hd : Odd p.d)
    (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T) (hε : 0<p.ε) :
    failureEvent p η ⊆ badD p η ∪ badP p η ∪ badQ p η := by
  intro z hz
  by_cases hD : z∈badD p η
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hD)
  by_cases hPbad : z∈badP p η
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hPbad)
  by_cases hQ : z∈badQ p η
  · exact Finset.mem_union_right _ hQ
  have hdlocal : readD p η z∉routeFailure (xD p) (p.g*p.T) p.ε η :=
    fun hz => hD ((mem_badD p η z).mpr hz)
  have hplocal : readP p η z∉routeFailure (xP p) (p.g*p.S) p.ε η :=
    fun hz => hPbad ((mem_badP p η z).mpr hz)
  have hqlocal : readQ p η z∉routeFailure (xQ p) (p.g*p.S) p.ε η :=
    fun hz => hQ ((mem_badQ p η z).mpr hz)
  have he:=estimate_error_of_good p η z hg hS hT
    (good_of_not_routeFailure _ _ _ _ _ hdlocal)
    (good_of_not_routeFailure _ _ _ _ _ hplocal)
    (good_of_not_routeFailure _ _ _ _ _ hqlocal)
  have ht:=radius_plus_threshold_budget p hP hd hg hS hT hε
  have hall : |(estimate p η z:ℝ)-target p| ≤ 3*(p.ε:ℝ)/8 := by
    calc
      _ ≤ |(estimate p η z:ℝ)-clockCombination p|+|clockCombination p-target p| := abs_sub_le _ _ _
      _ ≤ radiusSum p+|clockCombination p-target p| := add_le_add he le_rfl
      _ ≤ _ := ht
  exact False.elim ((not_lt_of_ge hall) (Finset.mem_filter.mp hz).2)

private theorem measureProb_union_le {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : QState I) (S T : Finset I) :
    MeasureProb ψ (S ∪ T) ≤ MeasureProb ψ S+MeasureProb ψ T := by
  have hh : MeasureProb ψ (S ∪ T)+MeasureProb ψ (S ∩ T)=
      MeasureProb ψ S+MeasureProb ψ T := Finset.sum_union_inter
  have hn:=measureProb_nonneg ψ (S ∩ T)
  linarith

private theorem three_event_bound {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : QState I) (F S0 S1 S2 : Finset I) (η : ℝ)
    (hf : F ⊆ S0 ∪ S1 ∪ S2)
    (h0 : MeasureProb ψ S0 ≤ η/3) (h1 : MeasureProb ψ S1 ≤ η/3)
    (h2 : MeasureProb ψ S2 ≤ η/3) : MeasureProb ψ F ≤ η := by
  calc
    _ ≤ MeasureProb ψ (S0 ∪ S1 ∪ S2) := measureProb_mono ψ hf
    _ ≤ MeasureProb ψ S0+MeasureProb ψ S1+MeasureProb ψ S2 :=
      (measureProb_union_le ψ (S0 ∪ S1) S2).trans
        (add_le_add (measureProb_union_le ψ S0 S1) le_rfl)
    _ ≤ _ := by linarith

/-- Three real marginals and a union bound; no independence premise. -/
theorem failure_probability (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hd : Odd p.d)
    (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T) (hε : 0<p.ε) (hη : 0<η) :
    MeasureProb (output p η) (failureEvent p η) ≤ (η:ℝ) := by
  exact three_event_bound (I:=Reg (width p η)) (output p η) (failureEvent p η)
    (badD p η) (badP p η) (badQ p η) (η:ℝ)
    (failure_subset p η hP hd hg hS hT hε)
    (badD_probability p η hP hη) (badP_probability p η hP hη) (badQ_probability p η hP hη)

def routeBudget (x : PauliClockAEStatistics.Input) (w ε η : ℚ) : ℕ :=
  (2*rounds η+1)*PaidAEProgram.gateBudget (PauliClockAEParameters.counterBits w ε)
    (PauliClockAEStatistics.width x) (PauliClockAEStatistics.Aword x)

def gateBudget (p : Parameters) (η : ℚ) : ℕ :=
  routeBudget (xD p) (p.g*p.T) p.ε η+
    (routeBudget (xP p) (p.g*p.S) p.ε η+routeBudget (xQ p) (p.g*p.S) p.ε η)

theorem routeWord_length_le (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    (routeWord x w ε η).length ≤ routeBudget x w ε η := by
  have hh:=(PaidAEMedian.resources x (PauliClockAEParameters.counterBits w ε) (rounds η) hP).2.2.2
  simpa only [routeWord,routeBudget,gateCount_reflectionCompile,List.length_map] using hh

/-- Exact complete length sum and the paid sum of all three fresh-word fees. -/
theorem resources (p : Parameters) (η : ℚ) (hP : reflectionLegal (p.Pprep.map interpret)) :
    reflectionLegal ((instructions p η).map interpret) ∧
      (instructions p η).length=(wordD p η).length+((wordP p η).length+(wordQ p η).length) ∧
      QueryCount (reflectionCompile ((instructions p η).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions p η).map interpret)) ≤ gateBudget p η := by
  have hh:=PaidThreeWordProduct.instructions_resources (wordD p η) (wordP p η) (wordQ p η)
    (routeWord_legal _ _ _ _ hP) (routeWord_legal _ _ _ _ hP) (routeWord_legal _ _ _ _ hP)
  refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
  rw [show GateCount (reflectionCompile ((instructions p η).map interpret))=
    (wordD p η).length+((wordP p η).length+(wordQ p η).length) from hh.2.2.2]
  exact Nat.add_le_add (routeWord_length_le _ _ _ _ hP)
    (Nat.add_le_add (routeWord_length_le _ _ _ _ hP) (routeWord_length_le _ _ _ _ hP))

theorem output_normalized (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) : Normalized (output p η) :=
  PaidThreeWordProduct.output_normalized (wordD p η) (wordP p η) (wordQ p η)
    (routeWord_legal _ _ _ _ hP) (routeWord_legal _ _ _ _ hP) (routeWord_legal _ _ _ _ hP)

/-- Literal inverse fees only; no inverse estimator probability is asserted. -/
theorem inverse_resources (p : Parameters) (η : ℚ)
    (hP : reflectionLegal (p.Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions p η)).map interpret) ∧
      (wordAdjoint (instructions p η)).length=(instructions p η).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions p η)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions p η)).map interpret)) ≤ gateBudget p η := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources p η hP).1
  · have hh:=(resources p η hP).2.2.2
    simpa only [gateCount_reflectionCompile,List.length_map,wordAdjoint_length] using hh

end QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEMedian
