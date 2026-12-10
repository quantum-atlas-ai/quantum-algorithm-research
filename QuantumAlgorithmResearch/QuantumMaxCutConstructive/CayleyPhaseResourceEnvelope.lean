import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitResourceMonotonicity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
/-! An independent envelope for the actual phase machine's full paid budget.
`E` bounds the exponential trajectory factor and remains an independent input:
no occurrence of `8 ^ L` is introduced. Every envelope operation is addition,
multiplication or a fixed natural power, together with the original polynomial
initialization budget evaluated at the coordinate bounds `Q,Q,Q,L`.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseResourceEnvelope

def initialBound (Q L : ℕ) : ℕ := CayleyInitData.pairBound Q Q Q L
def trajectoryWidth (Q L E : ℕ) : ℕ := 16 * (initialBound Q L + 1) * E + 24
def phaseWidth (Q L E : ℕ) : ℕ :=
  4 * (CayleyInitData.width Q Q Q L + trajectoryWidth Q L E + L + 10)
def loopBaseBound (G Q L E : ℕ) : ℕ :=
  let W := trajectoryWidth Q L E
  let n := L + 3
  1 + (2 * n + 2 + 3 * W) + n + W + n * (G * (1 + W) ^ 6) + n * W
def sourceBound (D K H J G Q L E : ℕ) : ℕ :=
  PaidCayleyInitResources.sourceSize D K H Q Q Q L + PaidCayleyPhaseInput.sizeBudget (phaseWidth Q L E) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (phaseWidth Q L E) (J * (loopBaseBound G Q L E) ^ 2) + 1
def closedBound (D K H J G Q L E : ℕ) : ℕ :=
  42 * (1 + phaseWidth Q L E) ^ 2 + sourceBound D K H J G Q L E +
    Fintype.card PaidCayleyPhaseSource.Slot *
      ((phaseWidth Q L E + sourceBound D K H J G Q L E) ^ 2 +
        3 * (phaseWidth Q L E + sourceBound D K H J G Q L E) + 3) + 2

theorem trajectoryWidth_bound {q r t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    CayleyPhaseData.trajectoryWidth q r t d ≤ trajectoryWidth Q L E := by
  have hb := CayleyInitResourceMonotonicity.pairBound_mono hq hr ht hd
  unfold CayleyPhaseData.trajectoryWidth GaussianIterationSize.width trajectoryWidth initialBound
  gcongr

theorem phaseWidth_bound {q r t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    CayleyPhaseData.width q r t d ≤ phaseWidth Q L E := by
  have hi := CayleyInitResourceMonotonicity.width_mono hq hr ht hd
  have hw := trajectoryWidth_bound hq hr ht hd he
  unfold CayleyPhaseData.width phaseWidth
  omega

theorem loopBase_bound (G : ℕ) {q r t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    GaussianIterationSize.sizeBase G (CayleyInitData.pairBound q r t d) (d + 3) ≤ loopBaseBound G Q L E := by
  have hw := trajectoryWidth_bound hq hr ht hd he
  change GaussianIterationSize.width (CayleyInitData.pairBound q r t d) (d + 3) ≤ trajectoryWidth Q L E at hw
  have hn : d + 3 ≤ L + 3 := Nat.add_le_add_right hd 3
  unfold GaussianIterationSize.sizeBase loopBaseBound
  dsimp only
  gcongr

theorem sourceSize_bound (D K H J G : ℕ) {q r t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    PaidCayleyPhaseResources.sourceSize D K H J G q r t d ≤ sourceBound D K H J G Q L E := by
  have hi := CayleyInitResourceMonotonicity.sourceSize_mono D K H hq hr ht hd
  have hw := phaseWidth_bound hq hr ht hd he
  have hl := loopBase_bound G hq hr ht hd he
  have hp : PaidCayleyPhaseInput.sizeBudget (CayleyPhaseData.width q r t d) ≤
      PaidCayleyPhaseInput.sizeBudget (phaseWidth Q L E) := by
    unfold PaidCayleyPhaseInput.sizeBudget
    gcongr
  have hc : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CayleyPhaseData.width q r t d)
      (PaidCayleyPhaseSource.loopTime J G q r t d) ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (phaseWidth Q L E) (J * (loopBaseBound G Q L E) ^ 2) := by
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget PaidCayleyPhaseSource.loopTime
    gcongr
  dsimp only [PaidCayleyPhaseResources.sourceSize, sourceBound]
  omega

/-- Full actual phase budget, including initialization, framing, loop simulation,
raw I/O and all residual erasure, bounded with independent `Q,L,E`. -/
theorem sizeBudget_bound (D K H J G : ℕ) {q r t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    PaidCayleyPhaseResources.sizeBudget D K H J G q r t d ≤ closedBound D K H J G Q L E := by
  have hw := phaseWidth_bound hq hr ht hd he
  have hs := sourceSize_bound D K H J G hq hr ht hd he
  unfold PaidCayleyPhaseResources.sizeBudget PaidCayleyPhaseResources.scratchWidth closedBound
  gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseResourceEnvelope
