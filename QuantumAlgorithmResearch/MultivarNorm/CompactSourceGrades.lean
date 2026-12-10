module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGradesData
public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceFactor

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! # Complete source-only numerical production of all response grades

The same original T supplies the rational metric, the exact factor and its
actual approximation. A counted entry-sum bound pays for stacking, then the
shared tolerance theorem certifies every output against the same full response.
This is a numerical correctness theorem; complete bit costs and target-only
certificate discovery remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

theorem compact_source_grade_entry_norm_le {n m : ℕ} (Q : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m) :
    ‖Q i j‖ ≤ ‖Q‖ := by
  let e : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
  have he : ‖e‖=1 := by simp [e,PiLp.norm_single]
  have hv : (Q.toEuclideanLin e) i=Q i j := by
    change (Q *ᵥ Pi.single j 1) i=Q i j
    simp [Matrix.mulVec_single]
  calc
    _ = ‖(Q.toEuclideanLin e) i‖ := by rw [hv]
    _ ≤ ‖Q.toEuclideanLin e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖Q‖*‖e‖ := Matrix.l2_opNorm_mulVec Q e
    _ = _ := by rw [he,mul_one]



theorem compact_source_grade_stack_decode (b r : ℕ) (K : GaussianRationalTable (b*r)) :
    compactMetricInputDecode (compactCertificateFactorStackTable b r K)=compactCertificateFactorStack b r (compactTailDecode K) := by
  ext i t
  simp [compactMetricInputDecode,compactCertificateFactorStackTable,compactCertificateFactorStack,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix]

theorem compact_source_grade_stack_norm_bound (b r : ℕ) (K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ) :
    ‖compactCertificateFactorStack b r K‖ ≤ (b*(b*r)*r : ℕ)*‖K‖ := by
  apply (compact_eval_rectangular_norm_le_sum _).trans
  calc
    _ ≤ ∑ _i : Fin (b*(b*r)), ∑ _t : Fin r, ‖K‖ := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t _ => compact_source_grade_entry_norm_le K _ _))
    _ = _ := by simp [Nat.cast_mul]; ring

theorem compact_source_grade_stack_error (b r : ℕ) (Khat : GaussianRationalTable (b*r))
    (K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hk : ‖compactTailDecode Khat-K‖ ≤ δ/((b*(b*r)*r : ℕ)+1)) :
    ‖compactMetricInputDecode (compactCertificateFactorStackTable b r Khat)-compactCertificateFactorStack b r K‖ ≤ δ := by
  have he : compactMetricInputDecode (compactCertificateFactorStackTable b r Khat)-compactCertificateFactorStack b r K=
      compactCertificateFactorStack b r (compactTailDecode Khat-K) := by rw [compact_source_grade_stack_decode]; rfl
  rw [he]
  apply (compact_source_grade_stack_norm_bound b r _).trans
  calc
    _ ≤ (b*(b*r)*r : ℕ)*(δ/((b*(b*r)*r : ℕ)+1)) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ δ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (b*(b*r)*r : ℕ)+1)).mpr
      nlinarith




theorem compact_source_grade_stack_gram (b r : ℕ) (K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ)
    (T : GaussianRationalTable (b*r)) (hK : Kᴴ*K=compactTailDecode T) :
    (compactCertificateFactorStack b r K)ᴴ*compactCertificateFactorStack b r K=compactTailDecode (compactCertificateTraceMetric b r T) := by
  ext s t
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,compactCertificateFactorStack]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin b × Fin (b*r) ≃ Fin (b*(b*r)))]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  change (∑ a : Fin b, ∑ m : Fin (b*r), star (K m (finProdFinEquiv (a,s)))*K m (finProdFinEquiv (a,t)))=_
  have he (a : Fin b) := congrArg (fun M : Matrix (Fin (b*r)) (Fin (b*r)) ℂ =>
    M (finProdFinEquiv (a,s)) (finProdFinEquiv (a,t))) hK
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at he
  simp_rw [he]
  simp [compactCertificateTraceMetric,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix]



theorem compact_source_grade_trace_original_metric (b r : ℕ) (T : GaussianRationalTable (b*r)) :
    compactCertificateTraceMetric b r T=compactSourceMetric (fun p q : Fin b × Fin r => T[finProdFinEquiv p][finProdFinEquiv q]) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  simp [compactCertificateTraceMetric,compactSourceMetric,gaussianRationalTable]

theorem compact_source_grade_stack_original_factor (b r : ℕ) (K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ) :
    compactCertificateFactorStack b r K=(certificateStackedFactor (fun m p => K m (finProdFinEquiv p))).submatrix
      (finProdFinEquiv : Fin b × Fin (b*r) ≃ Fin (b*(b*r))).symm id := by
  rfl

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder



theorem compact_source_grade_packet {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D : ℕ)
    (hT : (compactTailDecode T).PosSemidef)
    (hn : ∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) :
    ∃ K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ, Kᴴ*K=compactTailDecode T ∧
    ∀ ε : ℚ, 0 < ε → ∀ s : Fin D,
      let G := compactCertificateTraceMetric b r T
      let us := (compactGradeTables v A G D)[s]
      let Q := compactCertificateFactorStack b r K
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) ∧
      (compactMetricUnitFrame Q G us).toEuclideanLin.range=
        responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s ∧
      ‖compactMetricFrameDecode (compactMetricMask G us) (compactSourceGradeTables b v A T D ε)[s]-
        compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) := by
  obtain ⟨K,hK,he⟩ := compact_source_factor (b*r) T hT
  refine ⟨K,hK,?_⟩
  intro ε hε s
  let G := compactCertificateTraceMetric b r T
  let P := compactGradeEvalPlan v A G D ε
  have hp : 0 < P.tolerance := compact_eval_grade_plan_tolerance_pos v A G D ε hε
  have hδ : 0 < P.tolerance/((b*(b*r)*r : ℕ)+1) := by positivity
  have hq : ‖compactMetricInputDecode (compactSourceGradeQhat b v A T D ε)-compactCertificateFactorStack b r K‖ ≤ (P.tolerance : ℝ) := by
    apply compact_source_grade_stack_error b r _ K _ (by exact_mod_cast hp.le)
    exact_mod_cast he _ hδ
  have hg : compactTailDecode G=(compactCertificateFactorStack b r K)ᴴ*compactCertificateFactorStack b r K := (compact_source_grade_stack_gram b r K T hK).symm
  have hh := (compact_grade_evaluation k r (b*(b*r)) D v A G (compactCertificateFactorStack b r K) hg hn ε hε).2 s
  exact ⟨hh.1,hh.2.1,hh.2.2.2 _ hq⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Original rational T supplies every grade table at every positive accuracy. -/
theorem compact_source_grades : ∀ (k r b D : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)),
  (compactTailDecode T).PosSemidef →
  (∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
  ∃ K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ, Kᴴ*K=compactTailDecode T ∧
    ∀ ε : ℚ, 0 < ε → ∀ s : Fin D,
      let G := compactCertificateTraceMetric b r T
      let us := (compactGradeTables v A G D)[s]
      let Q := compactCertificateFactorStack b r K
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) ∧
      (compactMetricUnitFrame Q G us).toEuclideanLin.range=
        responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s ∧
      ‖compactMetricFrameDecode (compactMetricMask G us) (compactSourceGradeTables b v A T D ε)[s]-
        compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) := by
  intro k r b D v A T hT hn
  exact compact_source_grade_packet b v A T D hT hn

end QuantumAlgorithmResearch.MultivarNorm
