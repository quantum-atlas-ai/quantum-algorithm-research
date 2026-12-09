import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
/-! Coordinatewise monotonicity of the actual input-only initialization fees.
All precision dependencies in these initialization budgets are polynomial;
the later Gaussian squaring trajectory is bounded separately. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitResourceMonotonicity

theorem piBudget_mono {d e : ℕ} (h : d ≤ e) : RedundantCayley.piBudget d ≤ RedundantCayley.piBudget e := by
  unfold RedundantCayley.piBudget
  gcongr

theorem width_mono {q r t d Q R T L : ℕ} (hq : q ≤ Q) (hr : r ≤ R) (ht : t ≤ T) (hd : d ≤ L) :
    CayleyInitData.width q r t d ≤ CayleyInitData.width Q R T L := by
  have hp := piBudget_mono hd
  unfold CayleyInitData.width
  omega

theorem pairBound_mono {q r t d Q R T L : ℕ} (hq : q ≤ Q) (hr : r ≤ R) (ht : t ≤ T) (hd : d ≤ L) :
    CayleyInitData.pairBound q r t d ≤ CayleyInitData.pairBound Q R T L := by
  have hp := piBudget_mono hd
  unfold CayleyInitData.pairBound CayleyInitData.argBound
  omega

private theorem scaledAtan_mono (base coef b scale : ℕ) {n m : ℕ} (hn : n ≤ m) :
    PaidMachinScaledAtan.sizeBudget base coef b scale n ≤ PaidMachinScaledAtan.sizeBudget base coef b scale m := by
  have hw : MachinStateSize.lengthBound b n ≤ MachinStateSize.lengthBound b m := by
    unfold MachinStateSize.lengthBound MachinStateSize.termLengthBound MachinStateSize.accBound
    gcongr
  have hs := PaidMachinStateResources.sizeBudget_mono base hw
  have hp := PaidMachinAtan.projectionSize_mono hw
  unfold PaidMachinScaledAtan.sizeBudget PaidMachinScaledAtan.accLength
    PaidMachinAtan.polynomialBudget PaidMachinStateIteration.polynomialBudget MachinStateSize.accBound
  dsimp only
  gcongr

private theorem pi_sizeBudget_mono (D : ℕ) {d e : ℕ} (hd : d ≤ e) :
    PaidMachinPiResources.sizeBudget D d ≤ PaidMachinPiResources.sizeBudget D e := by
  have h5 := scaledAtan_mono 5 D 3 16 (Nat.add_le_add_right hd 3)
  have h239 := scaledAtan_mono 239 D 8 4 (Nat.add_le_add_right hd 3)
  have hp := piBudget_mono hd
  unfold PaidMachinPiResources.sizeBudget PaidMachinPiResources.scratchWidth
    PaidMachinPiResources.sourceSize PaidMachinPiResources.countWidth PaidMachinPiResources.outWidth
    PaidMachinPiResources.leftBound PaidMachinPiResources.rightBound MachinStateSize.accBound
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget PaidMachinPiSource.time5 PaidMachinPiSource.time239
    PaidFractionSubtraction.inputBudget
  gcongr

private theorem smallAngle_sizeBudget_mono (D K : ℕ) {q r t d Q R T L : ℕ}
    (hq : q ≤ Q) (hr : r ≤ R) (ht : t ≤ T) (hd : d ≤ L) :
    PaidSmallAngleResources.sizeBudget D K q r t d ≤ PaidSmallAngleResources.sizeBudget D K Q R T L := by
  have hp := piBudget_mono hd
  have hw : PaidSmallAngleResources.width q r t d ≤ PaidSmallAngleResources.width Q R T L := by
    unfold PaidSmallAngleResources.width
    omega
  have hpi := pi_sizeBudget_mono D hd
  unfold PaidSmallAngleResources.sizeBudget PaidSmallAngleResources.scratchWidth
    PaidSmallAngleResources.sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget PaidSmallAngleSource.piTime
  dsimp only
  gcongr

private theorem numerator_sizeBudget_mono {b c : ℕ} (hb : b ≤ c) :
    PaidCayleyNumerators.sizeBudget b ≤ PaidCayleyNumerators.sizeBudget c := by
  unfold PaidCayleyNumerators.sizeBudget PaidFractionSubtraction.inputBudget PaidFractionAdditionFromCodecs.inputBudget
  gcongr

theorem sourceSize_mono (D K H : ℕ) {q r t d Q R T L : ℕ}
    (hq : q ≤ Q) (hr : r ≤ R) (ht : t ≤ T) (hd : d ≤ L) :
    PaidCayleyInitResources.sourceSize D K H q r t d ≤ PaidCayleyInitResources.sourceSize D K H Q R T L := by
  have hw := width_mono hq hr ht hd
  have hp := piBudget_mono hd
  have ha : CayleyInitData.argBound q r t d ≤ CayleyInitData.argBound Q R T L := by
    unfold CayleyInitData.argBound
    omega
  have hn := numerator_sizeBudget_mono ha
  have hs := smallAngle_sizeBudget_mono D K hq hr ht hd
  unfold PaidCayleyInitResources.sourceSize PaidCayleyInitSource.angleTime
    PaidCayleyInitSource.denominatorTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  dsimp only
  gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitResourceMonotonicity
