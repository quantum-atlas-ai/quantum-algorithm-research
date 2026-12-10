import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalRatio
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The actual physical site channel equals the original stationary-ratio lift -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open scoped BigOperators Classical

noncomputable def graphEncodedOperator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label label' : Fin q → Bool) (A : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    Operator (2 ^ compilerQubits n q degree) :=
  ∑ x : ColouredConfig G, ∑ y : ColouredConfig G, A x y •
    Matrix.single (bitVecEquiv _ (graphEncode n q degree x.val label))
      (bitVecEquiv _ (graphEncode n q degree y.val label')) 1

noncomputable def graphEncodingMap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label label' : Fin q → Bool) :
    Matrix (ColouredConfig G) (ColouredConfig G) ℂ →ₗ[ℂ] Operator (2 ^ compilerQubits n q degree) where
  toFun := graphEncodedOperator G q degree label label'
  map_add' := by intro A B; simp [graphEncodedOperator, add_smul, Finset.sum_add_distrib]
  map_smul' := by intro c A; simp [graphEncodedOperator, Finset.smul_sum, mul_smul]

theorem graphEncodedOperator_single {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label label' : Fin q → Bool) (a b : ColouredConfig G) :
    graphEncodedOperator G q degree label label' (Matrix.single a b 1) =
      Matrix.single (bitVecEquiv _ (graphEncode n q degree a.val label))
        (bitVecEquiv _ (graphEncode n q degree b.val label')) 1 := by
  simp [graphEncodedOperator, Matrix.single_apply, ite_and, ite_smul]

/-- Original Definition-6 formula on every raw input matrix unit, with its
actual input-output Gram order and derived normalized stationary law. -/
theorem original_graph_lift_matrixUnit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a b x y : ColouredConfig G) :
    General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site)
      (Matrix.single a b 1) x y =
      ∑ r : Fin 8, originalGraphWeightedKraus G site r x a * star (originalGraphWeightedKraus G site r y b) := by
  let π := originalGraphStationaryLaw G site
  have hu : General.weightedLift (originalGraphSource G site) π (Matrix.single a b 1) x y =
      (General.sourceAmplitude π x * General.sourceAmplitude π y /
        (General.sourceAmplitude π a * General.sourceAmplitude π b)) *
        (originalGraphCoupling G site a b x y : ℂ) := by
    simp [General.weightedLift, originalGraphSource, Matrix.single_apply, ite_and, mul_ite]
  rw [hu, originalGraphCoupling_gram]
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [originalGraphWeightedKraus, star_mul, star_div₀, General.sourceAmplitude_star,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem pair_smul_cross {N : ℕ} (c d : ℂ) (u v : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    labelPair (c • u) (d • v) = (c * star d) • labelPair u v := by
  ext a b
  simp only [labelPair, Matrix.vecMulVec_apply, relabelState_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply]
  ring

theorem original_graph_encoded_lift_matrixUnit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (label label' : Fin q → Bool) (a b : ColouredConfig G) :
    graphEncodedOperator G q degree label label'
      (General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site) (Matrix.single a b 1)) =
      ∑ r : Fin 8, labelPair
        (∑ x : ColouredConfig G, originalGraphWeightedKraus G site r x a • Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x.val label))
        (∑ y : ColouredConfig G, originalGraphWeightedKraus G site r y b • Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree y.val label')) := by
  unfold graphEncodedOperator
  simp_rw [original_graph_lift_matrixUnit, labelPair_sum, pair_smul_cross, labelPair_ket]
  simp only [Finset.sum_smul]
  symm
  calc
    _ = ∑ x : ColouredConfig G, ∑ r : Fin 8, ∑ y : ColouredConfig G,
        (originalGraphWeightedKraus G site r x a * star (originalGraphWeightedKraus G site r y b)) •
          Matrix.single (bitVecEquiv _ (graphEncode n q degree x.val label))
            (bitVecEquiv _ (graphEncode n q degree y.val label')) (1 : ℂ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm

/-- Same actual paid site word and measured/reset environment, now identified
with the original stationary-ratio source, rather than an output-defined map. -/
theorem compiler_graph_site_original_source_matrixUnit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (a b : ColouredConfig G) (label label' : Fin q → Bool) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (Matrix.single (bitVecEquiv _ (graphEncode n q degree a.val label))
        (bitVecEquiv _ (graphEncode n q degree b.val label')) 1) =
    graphEncodedOperator G q degree label label'
      (General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site) (Matrix.single a b 1)) := by
  rw [original_graph_encoded_lift_matrixUnit]
  simp only [originalGraphWeightedKraus_column]
  exact compiler_graph_site_matrixUnit G q degree site ns hns hmem hdegree a b label label'

/-- Every complex graph operator, not only a density or diagonal input. -/
theorem compiler_graph_site_original_source {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (label label' : Fin q → Bool) (A : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (graphEncodedOperator G q degree label label' A) =
    graphEncodedOperator G q degree label label'
      (General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site) A) := by
  have hA : A = ∑ a : ColouredConfig G, ∑ b : ColouredConfig G, A a b • Matrix.single a b 1 := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  change (compilerSiteChannel n q degree site ns hns _ hdegree).map
      (graphEncodingMap G q degree label label' A) =
    graphEncodingMap G q degree label label'
      (General.weightedMap (originalGraphSource G site) (originalGraphStationaryLaw G site) A)
  rw [hA]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  change _ = graphEncodedOperator G q degree label label' _
  rw [show graphEncodingMap G q degree label label' (Matrix.single a b 1) = _ from
    graphEncodedOperator_single G q degree label label' a b]
  exact compiler_graph_site_original_source_matrixUnit G q degree site ns hns hmem hdegree a b label label'

/-- Original weighted lift on every raw graph/reference block. -/
noncomputable def graphOriginalSourceFrame {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix (Fin (2 ^ compilerQubits n q degree) × Fin r) (Fin (2 ^ compilerQubits n q degree) × Fin r) ℂ :=
  fun a b => graphEncodedOperator G q degree label label'
    (General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site)
      (fun x y => X (x, a.2) (y, b.2))) a.1 b.1

theorem compiler_graph_site_original_reference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    tensorLeft (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (graphRawFrame G q degree label label' X) = graphOriginalSourceFrame G q degree site label label' X := by
  ext a b
  exact congrArg (fun A : Operator (2 ^ compilerQubits n q degree) => A a.1 b.1)
    (compiler_graph_site_original_source G q degree site ns hns hmem hdegree label label'
      (fun x y => X (x, a.2) (y, b.2)))

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
