import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Word
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
/-! Coordinatewise monotonicity of the unchanged complete selected R05 fees.
The original selection, initialization, score, counted trajectories, address
computations, serialization and raw simulations all remain in the expression. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05BudgetMonotonicity

theorem grid_mono {q Q : ℕ} (h : q ≤ Q) :
 RedundantGridTable.gridPolynomial q ≤ RedundantGridTable.gridPolynomial Q := by
 have hd : 36000*q^2 ≤ 36000*Q^2 := by gcongr
 have hp:=CayleyInitResourceMonotonicity.piBudget_mono hd
 unfold RedundantGridTable.gridPolynomial RedundantGridTable.gridBudget RedundantCayley.angleBudget
 gcongr

theorem phase_trajectory_mono {q Q l L e E : ℕ} (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CayleyPhaseResourceEnvelope.trajectoryWidth q l e ≤ CayleyPhaseResourceEnvelope.trajectoryWidth Q L E := by
 have hb:=CayleyInitResourceMonotonicity.pairBound_mono hq hq hq hl
 unfold CayleyPhaseResourceEnvelope.trajectoryWidth CayleyPhaseResourceEnvelope.initialBound
 gcongr

theorem phase_width_mono {q Q l L e E : ℕ} (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CayleyPhaseResourceEnvelope.phaseWidth q l e ≤ CayleyPhaseResourceEnvelope.phaseWidth Q L E := by
 have hw:=CayleyInitResourceMonotonicity.width_mono hq hq hq hl
 have ht:=phase_trajectory_mono hq hl he
 unfold CayleyPhaseResourceEnvelope.phaseWidth
 gcongr

theorem phase_loop_mono (G : ℕ) {q Q l L e E : ℕ} (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CayleyPhaseResourceEnvelope.loopBaseBound G q l e ≤ CayleyPhaseResourceEnvelope.loopBaseBound G Q L E := by
 have hw:=phase_trajectory_mono hq hl he
 dsimp only [CayleyPhaseResourceEnvelope.loopBaseBound]
 gcongr

theorem phase_source_mono (D K H J G : ℕ) {q Q l L e E : ℕ}
 (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CayleyPhaseResourceEnvelope.sourceBound D K H J G q l e ≤ CayleyPhaseResourceEnvelope.sourceBound D K H J G Q L E := by
 have hi:=CayleyInitResourceMonotonicity.sourceSize_mono D K H hq hq hq hl
 have hw:=phase_width_mono hq hl he
 have hb:=phase_loop_mono G hq hl he
 unfold CayleyPhaseResourceEnvelope.sourceBound PaidCayleyPhaseInput.sizeBudget Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem phase_closed_mono (D K H J G : ℕ) {q Q l L e E : ℕ}
 (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CayleyPhaseResourceEnvelope.closedBound D K H J G q l e ≤ CayleyPhaseResourceEnvelope.closedBound D K H J G Q L E := by
 have hw:=phase_width_mono hq hl he
 have hs:=phase_source_mono D K H J G hq hl he
 unfold CayleyPhaseResourceEnvelope.closedBound
 gcongr

theorem matrix_phase_mono {q Q l L e E : ℕ} (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CandidateMatrixResourceEnvelope.phaseBound q l e ≤ CandidateMatrixResourceEnvelope.phaseBound Q L E := by
 have hp:=CayleyInitResourceMonotonicity.piBudget_mono hl
 unfold CandidateMatrixResourceEnvelope.phaseBound
 gcongr

theorem matrix_width_mono {q Q l L e E : ℕ} (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CandidateMatrixResourceEnvelope.width q l e ≤ CandidateMatrixResourceEnvelope.width Q L E := by
 have hb:=matrix_phase_mono hq hl he
 unfold CandidateMatrixResourceEnvelope.width
 gcongr

theorem matrix_source_mono (D K H J G C : ℕ) {q Q l L e E : ℕ}
 (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CandidateMatrixResourceEnvelope.sourceBound D K H J G C q l e ≤ CandidateMatrixResourceEnvelope.sourceBound D K H J G C Q L E := by
 have hw:=matrix_width_mono hq hl he
 have hb:=matrix_phase_mono hq hl he
 have hp:=phase_closed_mono D K H J G (Nat.mul_le_mul_left 2 hq) hl he
 unfold CandidateMatrixResourceEnvelope.sourceBound CandidateMatrixResourceEnvelope.phaseFee
  PaidCandidateMatrixProducts.sizeBudget PaidCandidateMatrixAssembly.sizeBudget Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 dsimp only
 gcongr

theorem matrix_closed_mono (D K H J G C : ℕ) {q Q l L e E : ℕ}
 (hq:q ≤ Q) (hl:l ≤ L) (he:e ≤ E) :
 CandidateMatrixResourceEnvelope.closedBound D K H J G C q l e ≤ CandidateMatrixResourceEnvelope.closedBound D K H J G C Q L E := by
 have hw:=matrix_width_mono hq hl he
 have hs:=matrix_source_mono D K H J G C hq hl he
 unfold CandidateMatrixResourceEnvelope.closedBound
 gcongr

theorem matrix_qBudget_mono (D K H J G C : ℕ) {q Q : ℕ} (hq:q ≤ Q) :
 CandidateMatrixResourceEnvelope.qBudget D K H J G C q ≤ CandidateMatrixResourceEnvelope.qBudget D K H J G C Q := by
 apply matrix_closed_mono D K H J G C hq
 · unfold CandidateMatrixResourceEnvelope.precisionBound;gcongr
 · unfold CandidateMatrixResourceEnvelope.growthBound;gcongr

theorem indexed_input_mono (H c Cpar : ℕ) {q Q : ℕ} (hq:q ≤ Q) :
 PaidIndexedCandidateMatrix.inputBound H c Cpar q ≤ PaidIndexedCandidateMatrix.inputBound H c Cpar Q := by
 have hp:=PellParameterResourceMonotonicity.sizeBudget_mono H c hq
 have hw:PaidIndexedCandidateMatrix.inputWidth q ≤ PaidIndexedCandidateMatrix.inputWidth Q := by
  unfold PaidIndexedCandidateMatrix.inputWidth;omega
 have hs:PaidIndexedCandidateMatrix.inputSourceBound H c Cpar q ≤ PaidIndexedCandidateMatrix.inputSourceBound H c Cpar Q := by
  dsimp only [PaidIndexedCandidateMatrix.inputSourceBound]
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 unfold PaidIndexedCandidateMatrix.inputBound
 gcongr

theorem indexed_matrix_mono (HP c Cpar D K H J G C : ℕ) {q Q : ℕ} (hq:q ≤ Q) :
 PaidIndexedCandidateMatrix.qBudget HP c Cpar D K H J G C q ≤ PaidIndexedCandidateMatrix.qBudget HP c Cpar D K H J G C Q :=
 Nat.add_le_add_right (Nat.add_le_add (indexed_input_mono HP c Cpar hq) (matrix_qBudget_mono D K H J G C hq)) 1

theorem signed_width_mono {q Q : ℕ} (hq:q ≤ Q) :
 PaidIndexedSignedMatrix.width q ≤ PaidIndexedSignedMatrix.width Q := by
 have hg:=grid_mono hq
 unfold PaidIndexedSignedMatrix.width
 omega

theorem signed_matrix_mono (P : PaidIndexedSignedMatrix.Constants) {q Q : ℕ} (hq:q ≤ Q) :
 PaidIndexedSignedMatrix.qBudget P q ≤ PaidIndexedSignedMatrix.qBudget P Q := by
 have hw:=signed_width_mono hq
 have hu:=indexed_matrix_mono P.HP P.c P.Cpar P.D P.K P.HM P.J P.G P.C hq
 unfold PaidIndexedSignedMatrix.qBudget PaidIndexedSignedMatrix.sizeBudget PaidIndexedSignedMatrix.sourceSize
  PaidIndexedSignedMatrix.unsignedTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 dsimp only
 gcongr

theorem squared_budget_mono {b B c C : ℕ} (hb:b ≤ B) (hc:c ≤ C) :
 PaidSquaredScoreResources.inputBudget b c ≤ PaidSquaredScoreResources.inputBudget B C := by
 unfold PaidSquaredScoreResources.inputBudget PaidSquaredScoreResources.entryBound PaidSquaredScoreResources.partialBound
  PaidEntryFromCoordinates.inputBudget PaidFractionSubtraction.inputBudget PaidEntryFromDifferences.inputBudget
  PaidFractionAdditionFromCodecs.inputBudget
 gcongr

theorem score_width_mono {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 IndexedScoreResources.outputWidth n q ≤ IndexedScoreResources.outputWidth N Q := by
 have hg:=grid_mono hq
 unfold IndexedScoreResources.outputWidth
 omega

theorem score_budget_mono (P : IndexedScoreResources.Constants) (CIS : ℕ)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 IndexedScoreResources.sizeBudget P CIS n q ≤ IndexedScoreResources.sizeBudget P CIS N Q := by
 have hm:=signed_matrix_mono P hq
 have hg:=grid_mono hq
 have hw:IndexedScoreResources.matrixWidth q ≤ IndexedScoreResources.matrixWidth Q := by
  unfold IndexedScoreResources.matrixWidth;omega
 have hs:=squared_budget_mono hn hg
 have ho:=score_width_mono hn hq
 have hsource:IndexedScoreResources.sourceSize P CIS n q ≤ IndexedScoreResources.sourceSize P CIS N Q := by
  unfold IndexedScoreResources.sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 unfold IndexedScoreResources.sizeBudget
 gcongr

theorem retained_width_mono {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PaidRetainedIndexedScore.outputWidth n q ≤ PaidRetainedIndexedScore.outputWidth N Q := by
 have hw:=score_width_mono hn hq
 unfold PaidRetainedIndexedScore.outputWidth
 omega

theorem retained_budget_mono (P : PaidRetainedIndexedScore.Constants) (CIS ScoreCoef : ℕ)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef n q ≤ PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef N Q := by
 have hs:=score_budget_mono P CIS hn hq
 have hw:=score_width_mono hn hq
 have ho:=retained_width_mono hn hq
 unfold PaidRetainedIndexedScore.sizeBudget PaidRetainedIndexedScore.sourceSize PaidFramedPairPack.sizeBudget Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem combo_width_mono {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PaidScoredRecordUpdate.comboWidth n q ≤ PaidScoredRecordUpdate.comboWidth N Q := by
 have hw:=retained_width_mono hn hq
 unfold PaidScoredRecordUpdate.comboWidth PaidScoredRecordUpdate.currentWidth
 omega

theorem update_budget_mono (P : PaidScoredRecordUpdate.Constants) {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PaidScoredRecordUpdate.sizeBudget P n q ≤ PaidScoredRecordUpdate.sizeBudget P N Q := by
 have hr:=retained_budget_mono P.indexed P.CIS P.ScoreCoef hn hq
 have hw:=combo_width_mono hn hq
 unfold PaidScoredRecordUpdate.sizeBudget PaidScoredRecordUpdate.sourceSize PaidScoredRecordUpdate.retTime
  PaidScoredRecordUpdate.selTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem state_width_mono {a A k K p R q Q : ℕ}
 (ha:a ≤ A) (hk:k ≤ K) (hp:p ≤ R) (hq:q ≤ Q) :
 PellScoredScanState.stateWidth a k p q ≤ PellScoredScanState.stateWidth A K R Q := by
 have hg:=grid_mono hq
 unfold PellScoredScanState.stateWidth PellScoredScanState.recordWidth PellScoredScanState.inputWidth
  PaidIndexedSignedMatrix.width IndexedScoreResources.outputWidth
 omega

theorem scan_cost_mono (P : PaidScoredRecordUpdate.Constants) (C : ℕ)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellScoredScanCost.sizeBudget P C n q ≤ PellScoredScanCost.sizeBudget P C N Q := by
 have hc:PellScoredScanCost.childWidth n ≤ PellScoredScanCost.childWidth N := by
  unfold PellScoredScanCost.childWidth;omega
 have hr:=combo_width_mono hc hq
 have ho:PellScoredScanCost.outputWidth n q ≤ PellScoredScanCost.outputWidth N Q := by
  unfold PellScoredScanCost.outputWidth PellScoredScanCost.recordWidth
  omega
 have hu:=update_budget_mono P hc hq
 unfold PellScoredScanCost.sizeBudget PellScoredScanCost.sourceSize PellScoredScanCost.updateTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem scan_iteration_mono (P : PaidScoredRecordUpdate.Constants) (CU CB : ℕ)
 {n N q Q m M : ℕ} (hn:n ≤ N) (hq:q ≤ Q) (hm:m ≤ M) :
 PaidPellScoredScanIteration.sizeBudget P CU CB n q m ≤ PaidPellScoredScanIteration.sizeBudget P CU CB N Q M := by
 have hw:PaidPellScoredScanIteration.width n q ≤ PaidPellScoredScanIteration.width N Q :=
  state_width_mono hn hn hn hq
 have hs:=scan_cost_mono P CU hw hq
 unfold PaidPellScoredScanIteration.sizeBudget PaidPellScoredScanIteration.budgetBase
 gcongr

theorem prepared_scan_mono (P : PaidScoredRecordUpdate.Constants) (CU CB CC : ℕ)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellScoredScanPipeline.sizeBudget P CU CB CC n q ≤ PellScoredScanPipeline.sizeBudget P CU CB CC N Q := by
 have hs:=scan_iteration_mono P CU CB hn hq hn
 have hc:PaidPellCountedScanInput.sizeBudget CC n ≤ PaidPellCountedScanInput.sizeBudget CC N := by
  unfold PaidPellCountedScanInput.sizeBudget PaidPellCountedScanInput.sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 exact Nat.add_le_add_right (Nat.add_le_add hc hs) 1

theorem initializer_width_mono {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellScoredScanInitializerBounds.outWidth n q ≤ PellScoredScanInitializerBounds.outWidth N Q := by
 have hr:=retained_width_mono (Nat.add_le_add_right hn 4) hq
 have he:PellScoredScanInitializerBounds.enumWidth q ≤ PellScoredScanInitializerBounds.enumWidth Q := by
  unfold PellScoredScanInitializerBounds.enumWidth;gcongr
 unfold PellScoredScanInitializerBounds.outWidth PellScoredScanInitializerBounds.seedRecordWidth
  PellScoredScanInitializerBounds.seedWidth
 omega

theorem enumeration_mono {q Q : ℕ} (hq:q ≤ Q) :
 PaidPellEnumerationInput.enumerationSize q ≤ PaidPellEnumerationInput.enumerationSize Q := by
 unfold PaidPellEnumerationInput.enumerationSize PaidPellIndexEnumeration.budgetBase
 gcongr

theorem initializer_mono (P : PellScoredScanInitializerCost.Constants)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellScoredScanInitializerCost.sizeBudget P n q ≤ PellScoredScanInitializerCost.sizeBudget P N Q := by
 have hw:=initializer_width_mono hn hq
 have hd:=PellScoredScanInitializerBounds.parameters_budget_mono P.H hq
 have he:=enumeration_mono hq
 have hr:=retained_budget_mono P.scoreP P.CIS P.ScoreCoef (Nat.add_le_add_right hn 4) hq
 unfold PellScoredScanInitializerCost.sizeBudget PellScoredScanInitializerCost.sourceSize
  PellScoredScanInitializerCost.denTime PellScoredScanInitializerCost.enumTime PellScoredScanInitializerCost.seedTime
  PellScoredScanInitializerBounds.seedWidth Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem cold_selection_mono (P : PellScoredScanColdPipeline.Constants)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellScoredScanColdPipeline.sizeBudget P n q ≤ PellScoredScanColdPipeline.sizeBudget P N Q := by
 exact Nat.add_le_add_right (Nat.add_le_add (initializer_mono P.initializer hn hq)
  (prepared_scan_mono P.scan P.CU P.CB P.CC (initializer_width_mono hn hq) hq)) 1

theorem selection_budget_mono (P : PellScoredScanColdPipeline.Constants)
 {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellSelectedIndicesPipeline.budget P n q ≤ PellSelectedIndicesPipeline.budget P N Q := by
 have hs:=cold_selection_mono P hn hq
 have hw:PellSelectedIndicesPipeline.width n q ≤ PellSelectedIndicesPipeline.width N Q :=
  state_width_mono hn hn (le_refl 0) hq
 unfold PellSelectedIndicesPipeline.budget
 gcongr

theorem modular_iteration_mono (P : PellModularAddBounds.Constants) (C : ℕ)
 {n N r R : ℕ} (hn:n ≤ N) (hr:r ≤ R) :
 PaidPellModularAddIteration.sizeBudget P C n r ≤ PaidPellModularAddIteration.sizeBudget P C N R := by
 have hs:=PellModularAddBounds.sizeBudget_mono P (Nat.mul_le_mul_left 3 hn)
 unfold PaidPellModularAddIteration.sizeBudget PaidPellModularAddIteration.budgetBase PaidPellModularAddIteration.cap
 gcongr

theorem coefficient_width_mono {q Q : ℕ} (hq:q ≤ Q) :
 PellMeshCoefficientBounds.width q ≤ PellMeshCoefficientBounds.width Q := by
 unfold PellMeshCoefficientBounds.width;omega

theorem cold_address_mono (P : PellMeshColdBounds.Constants)
 {n N q Q r R : ℕ} (hn:n ≤ N) (hq:q ≤ Q) (hr:r ≤ R) :
 PellMeshColdBounds.sizeBudget P n q r ≤ PellMeshColdBounds.sizeBudget P N Q R := by
 have hw:=coefficient_width_mono hq
 have hc:=PellMeshCoefficientBounds.sizeBudget_mono P.coefficient hq
 have hl:=modular_iteration_mono P.loop P.bodyCoef (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hw) 1) hr
 unfold PellMeshColdBounds.sizeBudget PellMeshColdBounds.sourceSize PellMeshColdBounds.coefficientTime
  PellMeshColdBounds.prepareTime PellMeshColdBounds.loopTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem address_budget_mono (P : PellMeshColdBounds.Constants)
 {n N q Q r R : ℕ} (hn:n ≤ N) (hq:q ≤ Q) (hr:r ≤ R) :
 PellMeshAddressResources.budget P n q r ≤ PellMeshAddressResources.budget P N Q R := by
 have hc:=cold_address_mono P hn hq hr
 have hw:=coefficient_width_mono hq
 unfold PellMeshAddressResources.budget
 gcongr

theorem three_addresses_mono (P : PellThreeAddressesBounds.Constants)
 {n N q Q m M : ℕ} (hn:n ≤ N) (hq:q ≤ Q) (hm:m ≤ M) :
 PellThreeAddressesBounds.sizeBudget P n q m ≤ PellThreeAddressesBounds.sizeBudget P N Q M := by
 have ha:=address_budget_mono P.address hn hq hm
 have hw:=coefficient_width_mono hq
 unfold PellThreeAddressesBounds.sizeBudget PellThreeAddressesBounds.sourceSize
  PellThreeAddressesBounds.binarySize PellThreeAddressesBounds.addressTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem mesh_budget_mono (P : PellMeshWordResources.Constants)
 {n N q Q m M : ℕ} (hn:n ≤ N) (hq:q ≤ Q) (hm:m ≤ M) :
 PellMeshWordResources.budget P n q m ≤ PellMeshWordResources.budget P N Q M := by
 have ha:=three_addresses_mono P hn hq hm
 have hw:=PaidPellR05WordResources.sizeBudget_mono (Nat.mul_le_mul_left 3 (coefficient_width_mono hq)) (Nat.mul_le_mul_left 3 hq)
 exact Nat.add_le_add_right (Nat.add_le_add ha hw) 1

/-- The unchanged original complete budget is monotone in both original input
length and numerical Pell denominator, with every actual subprogram fee retained. -/
theorem budget_mono (P : PellSelectedR05Word.Constants) {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellSelectedR05Word.budget P n q ≤ PellSelectedR05Word.budget P N Q := by
 have hs:=selection_budget_mono P.selection hn hq
 have hp:PellSelectedR05Word.paramsWidth q ≤ PellSelectedR05Word.paramsWidth Q := by
  unfold PellSelectedR05Word.paramsWidth;omega
 have hw:=mesh_budget_mono P.word hp hq (Nat.mul_le_mul_left 3 hq)
 exact Nat.add_le_add_right (Nat.add_le_add hs hw) 1

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05BudgetMonotonicity
