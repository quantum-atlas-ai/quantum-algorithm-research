module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGradeHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailHeight
public import QuantumAlgorithmResearch.MultivarNorm.CompactScalarHeight
public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeEvaluation
public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGrades

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Original-source polynomial grade widths and positive-root guards

The original rational certificate supplies the actual trace metric. Original
v/A inputs supply the actual stored tails. Two actual GS/removal stages then
inherit uniform polynomial widths, and every active metric norm supplies an
original-input polynomial precision bound for the actual rational root request.
No tail/grade width budget, Gram factor or spectral-gap witness is an input.
This does not certify charged primitive work or the complete numerical packet.
-/

set_option maxHeartbeats 400000

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem compact_source_grade_height_from_tables {r : ℕ} (G X Y : GaussianRationalTable r) (B : ℕ)
    (hB : 2 ≤ B) (hG : (compactTailDecode G).PosSemidef)
    (hGB : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hX : ∀ i j : Fin r, compactGaussianHeight X[i][j] ≤ B)
    (hY : ∀ i j : Fin r, compactGaussianHeight Y[i][j] ≤ B) (i j : Fin r) :
    compactGaussianHeight (compactMetricGradeCoords G X Y)[i][j] ≤ B^(compactGradeHeightGSExponent r*compactGradeHeightGSExponent r) := by
  let K := compactGradeHeightGSExponent r
  let cols := compactMetricColumns X
  let ys := compactMetricColumns Y
  let next := compactMetricOrthogonalRun G ys r
  let resids := Vector.ofFn (fun t : Fin r => compactMetricRemove G next cols[t])
  have hc (i j : Fin r) : compactGaussianHeight cols[i][j] ≤ B := by
    simpa only [cols,compactMetricColumns,Fin.getElem_fin,Vector.getElem_ofFn] using hX j i
  have hy (i j : Fin r) : compactGaussianHeight ys[i][j] ≤ B := by
    simpa only [ys,compactMetricColumns,Fin.getElem_fin,Vector.getElem_ofFn] using hY j i
  have hBK : B ≤ B^K := compact_gaussian_base_le_pow B K hB (by
    dsimp only [K,compactGradeHeightGSExponent]
    nlinarith [Nat.one_le_pow 3 (r+r+2) (by omega)])
  have hr (i j : Fin r) : compactGaussianHeight resids[i][j] ≤ B^K := by
    have hh := (compact_metric_coordinate_height r r G ys B hB hG hGB hy).2 cols[i] (hc i) j
    simpa only [resids,next,K,compactGradeHeightGSExponent,compactMetricCoordinateHeightCap,
      Fin.getElem_fin,Vector.getElem_ofFn] using hh.1
  have hh := compact_metric_column_height G resids (B^K) (hB.trans hBK) hG (fun i j => (hGB i j).trans hBK) hr i j
  change compactGaussianHeight (compactMetricOrthogonalRun G resids r)[i][j] ≤ B^(K*K)
  simpa only [K,compactGradeHeightGSExponent,← pow_mul] using hh

private theorem compact_source_grade_tail_height_raised {k r : ℕ} (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k) (D B : ℕ)
    (hB : 2 ≤ B) (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (t : Fin (D+1)) (i j : Fin r) :
    compactGaussianHeight (compactTailTables v A D)[t][i][j] ≤ B^(1+compactTailHeightExponent k r D) := by
  have hh := (compact_tail_height k r D v A B hB hv hA t i j).1
  exact hh.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem compact_source_grade_height_original_metric {k r : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r) (D B : ℕ)
    (hB : 2 ≤ B) (hG : (compactTailDecode G).PosSemidef)
    (hGB : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (s : Fin D) (i j : Fin r) :
    compactGaussianHeight (compactGradeTables v A G D)[s][i][j] ≤ B^(compactGradeHeightCoordExponent k r D) := by
  let E := compactGradeHeightInputExponent k r D
  let S := B^E
  have hBS : B ≤ S := compact_gaussian_base_le_pow B E hB (by dsimp only [E,compactGradeHeightInputExponent]; omega)
  have ht := compact_source_grade_tail_height_raised v A D B hB hv hA
  have hh := compact_source_grade_height_from_tables G (compactTailTables v A D)[s.castSucc] (compactTailTables v A D)[s.succ]
    S (hB.trans hBS) hG (fun i j => (hGB i j).trans hBS) (ht s.castSucc) (ht s.succ) i j
  simpa only [compactGradeTables,Fin.getElem_fin,Vector.getElem_ofFn,S,E,compactGradeHeightCoordExponent,← pow_mul] using hh

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
private theorem compact_source_grade_root_precision_width (q η : ℚ) (hq : 0 < q) (hη : 0 < η) (B P : ℕ)
    (hd : q.den ≤ B^P) :
    rationalSqrtPrecision q η ≤ η.den.size+P*B.size := by
  have hpow : B^P ≤ 2^(P*B.size) := by
    calc
      _ ≤ (2^B.size)^P := Nat.pow_le_pow_left (Nat.lt_size_self B).le P
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hp : η.den*q.den < 2^(η.den.size+P*B.size) := by
    calc
      _ ≤ η.den*2^(P*B.size) := Nat.mul_le_mul_left _ (hd.trans hpow)
      _ < 2^η.den.size*2^(P*B.size) := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  have hlog := (Nat.log2_lt (Nat.mul_ne_zero η.den_nz q.den_nz)).mpr hp
  have hr := compact_eval_rational_sqrt_precision_den_bound q η hq hη
  omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem compact_source_grade_trace_height (b r : ℕ) (T : GaussianRationalTable (b*r)) (B : ℕ) (hB : 2 ≤ B)
    (hT : ∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) (i j : Fin r) :
    compactGaussianHeight (compactCertificateTraceMetric b r T)[i][j] ≤ B^(6*(b+1)) := by
  have hh := compact_gaussian_sum_height (fun a : Fin b => T[finProdFinEquiv (a,i)][finProdFinEquiv (a,j)])
    B hB (fun a => hT _ _)
  simpa only [compactCertificateTraceMetric,Fin.getElem_fin,Vector.getElem_ofFn,Fintype.card_fin] using hh

private theorem compact_source_grade_trace_psd (b r : ℕ) (T : GaussianRationalTable (b*r)) (hT : (compactTailDecode T).PosSemidef) :
    (compactTailDecode (compactCertificateTraceMetric b r T)).PosSemidef := by
  obtain ⟨K,hK⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (Fin (b*r)) _ hT
  rw [← compact_source_grade_stack_gram b r K T hK]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem compact_source_grade_coordinate_height {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D B : ℕ)
    (hB : 2 ≤ B) (hT : (compactTailDecode T).PosSemidef)
    (hTB : ∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (s : Fin D) (i j : Fin r) :
    compactGaussianHeight (compactGradeTables v A (compactCertificateTraceMetric b r T) D)[s][i][j] ≤
      B^(compactSourceGradeCoordHeightExponent b k r D) := by
  have hBS : B ≤ B^(6*(b+1)) := compact_gaussian_base_le_pow B _ hB (by omega)
  have hh := compact_source_grade_height_original_metric v A (compactCertificateTraceMetric b r T) D (B^(6*(b+1)))
    (hB.trans hBS) (compact_source_grade_trace_psd b r T hT) (compact_source_grade_trace_height b r T B hB hTB)
    (fun i => (hv i).trans hBS) (fun t i j => (hA t i j).trans hBS) s i j
  simpa only [compactSourceGradeCoordHeightExponent,← pow_mul] using hh

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem compact_source_grade_coord_exponent_one_le (k r D : ℕ) : 1 ≤ compactGradeHeightCoordExponent k r D := by
  have hK : 1 ≤ compactGradeHeightGSExponent r := by
    dsimp only [compactGradeHeightGSExponent]
    nlinarith [Nat.one_le_pow 3 (r+r+2) (by omega)]
  have hE : 1 ≤ compactGradeHeightInputExponent k r D := by dsimp only [compactGradeHeightInputExponent]; omega
  exact (by change 1* (1*1) ≤ _; gcongr : 1 ≤ compactGradeHeightInputExponent k r D*(compactGradeHeightGSExponent r*compactGradeHeightGSExponent r))

theorem compact_source_grade_norm_height {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D B : ℕ)
    (hB : 2 ≤ B) (hT : (compactTailDecode T).PosSemidef)
    (hTB : ∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (s : Fin D) (i : Fin r) :
    let G := compactCertificateTraceMetric b r T
    let us := (compactGradeTables v A G D)[s]
    compactGaussianHeight (compactMetricPair G us[i] us[i]) ≤ B^(compactSourceGradeNormHeightExponent b k r D) := by
  let G := compactCertificateTraceMetric b r T
  let us := (compactGradeTables v A G D)[s]
  let P := compactSourceGradeCoordHeightExponent b k r D
  let C := B^P
  have hP6 : 6*(b+1) ≤ P := by
    simpa only [P,compactSourceGradeCoordHeightExponent,mul_one] using Nat.mul_le_mul_left (6*(b+1)) (compact_source_grade_coord_exponent_one_le k r D)
  have hPC : 1 ≤ P := by omega
  have hBC : B ≤ C := compact_gaussian_base_le_pow B P hB hPC
  have hG (i j : Fin r) : compactGaussianHeight G[i][j] ≤ C :=
    (compact_source_grade_trace_height b r T B hB hTB i j).trans (Nat.pow_le_pow_right (by omega) hP6)
  have hu (j : Fin r) : compactGaussianHeight us[i][j] ≤ C :=
    compact_source_grade_coordinate_height b v A T D B hB hT hTB hv hA s i j
  have hh := compact_metric_pair_trace_height G us[i] us[i] C (hB.trans hBC) hG hu hu
  have hp : compactGaussianHeight (compactMetricPair G us[i] us[i]) ≤ C^(compactMetricPairHeightExponent r) := by
    simpa [compactMetricPair,Matrix.mulVec,dotProduct,gaussianRationalTableMatrix] using hh.2.2.2 Finset.univ
  simpa only [C,P,compactSourceGradeNormHeightExponent,← pow_mul] using hp

theorem compact_source_grade_root_guard {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D B : ℕ)
    (hB : 2 ≤ B) (hT : (compactTailDecode T).PosSemidef)
    (hTB : ∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (s : Fin D) (i : Fin r)
    (hi : (compactMetricMask (compactCertificateTraceMetric b r T)
      (compactGradeTables v A (compactCertificateTraceMetric b r T) D)[s])[i]=true)
    (η : ℚ) (hη : 0 < η) :
    let G := compactCertificateTraceMetric b r T
    let us := (compactGradeTables v A G D)[s]
    let δ := (compactMetricPair G us[i] us[i]).re
    0 < δ ∧ rationalSqrtPrecision δ η ≤ η.den.size+compactSourceGradeNormHeightExponent b k r D*B.size := by
  let G := compactCertificateTraceMetric b r T
  let us := (compactGradeTables v A G D)[s]
  have hne : compactMetricPair G us[i] us[i] ≠ 0 := by
    simpa only [G,us,compactMetricMask,Fin.getElem_fin,Vector.getElem_ofFn,decide_eq_true_eq] using hi
  obtain ⟨Q,hQ⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (Fin r) _ (compact_source_grade_trace_psd b r T hT)
  have hpos := compact_eval_metric_norm_pos Q G hQ.symm us[i] hne
  have hh := compact_source_grade_norm_height b v A T D B hB hT hTB hv hA s i
  have hden : (compactMetricPair G us[i] us[i]).re.den ≤ B^(compactSourceGradeNormHeightExponent b k r D) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hh)
  exact ⟨hpos,compact_source_grade_root_precision_width _ η hpos hη B _ hden⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

open scoped ComplexOrder

/-- Ordinary original source widths control actual grade coordinates, norms and active root precision. -/
theorem compact_source_grade_height : ∀ (k r b D : ℕ) (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (B : ℕ),
  2 ≤ B → (compactTailDecode T).PosSemidef →
  (∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) →
  (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B) →
  ∀ s : Fin D,
  let G := compactCertificateTraceMetric b r T
  let us := (compactGradeTables v A G D)[s]
  (∀ i j : Fin r,
    compactGaussianHeight us[i][j] ≤ B^(compactSourceGradeCoordHeightExponent b k r D) ∧
    (compactGaussianHeight us[i][j]).size ≤ compactSourceGradeCoordHeightExponent b k r D*B.size+1) ∧
  (∀ i : Fin r,
    compactGaussianHeight (compactMetricPair G us[i] us[i]) ≤ B^(compactSourceGradeNormHeightExponent b k r D) ∧
    (compactGaussianHeight (compactMetricPair G us[i] us[i])).size ≤ compactSourceGradeNormHeightExponent b k r D*B.size+1) ∧
  (∀ i : Fin r, (compactMetricMask G us)[i]=true → ∀ η : ℚ, 0 < η →
    let δ := (compactMetricPair G us[i] us[i]).re
    0 < δ ∧ rationalSqrtPrecision δ η ≤ η.den.size+compactSourceGradeNormHeightExponent b k r D*B.size) := by
  intro k r b D v A T B hB hT hTB hv hA s
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hh := compact_source_grade_coordinate_height b v A T D B hB hT hTB hv hA s i j
    exact ⟨hh,compact_gaussian_height_width _ B _ hh⟩
  · intro i
    have hh := compact_source_grade_norm_height b v A T D B hB hT hTB hv hA s i
    exact ⟨hh,compact_gaussian_height_width _ B _ hh⟩
  · intro i hi η hη
    exact compact_source_grade_root_guard b v A T D B hB hT hTB hv hA s i hi η hη

end QuantumAlgorithmResearch.MultivarNorm
