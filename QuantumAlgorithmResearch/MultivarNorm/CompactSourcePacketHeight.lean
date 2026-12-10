module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceOutputHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem source_request_binary (q : ℚ) (L N : ℕ)
    (hq : compactRationalHeight q ≤ 2^L) :
    compactGaussianHeight ((q/((N : ℚ)+1) : ℚ) : GaussianRational) ≤
      2^(12*(L+N+2)) := by
  let H := 2^(L+N+2)
  have hH : 2 ≤ H := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ L+N+2)
  have hqH := compact_gaussian_ratCast_height q H (by omega)
    (hq.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hnH : N+1 ≤ H :=
    (Nat.lt_two_pow_self (n := N+1)).le.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hnRat : compactRationalHeight ((N+1 : ℕ) : ℚ) ≤ H := by
    rw [compactRationalHeight,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    exact max_le hnH (by omega)
  have hn := compact_gaussian_ratCast_height ((N+1 : ℕ) : ℚ) H (by omega) hnRat
  have hnG : compactGaussianHeight ((N+1 : ℕ) : GaussianRational) ≤ H := by
    simpa only [Rat.cast_natCast] using hn
  have hh := compact_gaussian_div_height (q : GaussianRational)
    ((N+1 : ℕ) : GaussianRational) H hH hqH hnG
  have he : ((q/((N : ℚ)+1) : ℚ) : GaussianRational)=
      (q : GaussianRational)/((N+1 : ℕ) : GaussianRational) := by push_cast; rfl
  rw [he]
  apply hh.trans_eq
  simp only [H,← pow_mul]
  congr 1
  ring

private theorem source_output_width (x E : ℕ) (hx : x ≤ 2^E) :
    x.size ≤ E+1 := (Nat.size_le_size hx).trans_eq Nat.size_pow

private theorem source_evaluate_height {r c n : ℕ}
    (Qhat : Vector (CompactMetricVector r) n) (vs : Vector (CompactMetricVector r) c)
    (H : ℕ) (hH : 2 ≤ H)
    (hQ : ∀ a : Fin n, ∀ t : Fin r, compactGaussianHeight Qhat[a][t] ≤ H)
    (hv : ∀ a : Fin c, ∀ t : Fin r, compactGaussianHeight vs[a][t] ≤ H) (x : Fin n) (i : Fin c) :
    compactGaussianHeight (compactMetricEvaluate Qhat vs)[x][i] ≤ H^(120*(r+1)) := by
  simp only [compactMetricEvaluate,Fin.getElem_fin,Vector.getElem_ofFn]
  exact compact_gaussian_dot_height (fun t : Fin r => Qhat[x][t])
    (fun t : Fin r => vs[i][t]) H hH (hQ x) (hv i)

private theorem source_grade_evaluate_height {n r D : ℕ}
    (P : CompactGradeEvalPlan r D) (Qhat : Vector (CompactMetricVector r) n)
    (H : ℕ) (hH : 2 ≤ H)
    (hQ : ∀ a : Fin n, ∀ t : Fin r, compactGaussianHeight Qhat[a][t] ≤ H)
    (hv : ∀ s : Fin D, ∀ a t : Fin r, compactGaussianHeight P.coefficients[s][a][t] ≤ H)
    (s : Fin D) (x : Fin n) (i : Fin r) :
    compactGaussianHeight (compactGradeEvaluate P Qhat)[s][x][i] ≤ H^(120*(r+1)) := by
  simp only [compactGradeEvaluate,Fin.getElem_fin,Vector.getElem_map]
  exact source_evaluate_height Qhat P.coefficients[s] H hH hQ (hv s) x i

private theorem source_packet_power (r K C : ℕ) :
    ((2 : ℕ)^(K+C+1))^(120*(r+1))=2^(120*(r+1)*(K+C+1)) := by
  rw [← pow_mul]
  exact congrArg (fun n : ℕ => (2 : ℕ)^n) (Nat.mul_comm (K+C+1) (120*(r+1)))

set_option maxHeartbeats 800000 in
/-- Every actual factor, stacked input and numerical grade field has original-input polynomial width. -/
theorem compact_source_output_height : ∀ (k r b D : ℕ) (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (B : ℕ) (ε : ℚ),
  2 ≤ B → (compactTailDecode T).PosSemidef →
  (∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) →
  (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B) → 0 < ε →
  let P := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
  let δ := P.tolerance/((b*(b*r)*r : ℕ)+1)
  let Khat := compactSourceFactorTable T δ
  (∀ i j : Fin (b*r),
    compactGaussianHeight Khat[i][j] ≤ 2^(compactSourceOutputFactorExponent b k r D B ε) ∧
    (compactGaussianHeight Khat[i][j]).size ≤ compactSourceOutputFactorExponent b k r D B ε+1) ∧
  (∀ x : Fin (b*(b*r)), ∀ t : Fin r,
    compactGaussianHeight (compactSourceGradeQhat b v A T D ε)[x][t] ≤
      2^(compactSourceOutputFactorExponent b k r D B ε) ∧
    (compactGaussianHeight (compactSourceGradeQhat b v A T D ε)[x][t]).size ≤
      compactSourceOutputFactorExponent b k r D B ε+1) ∧
  (∀ s : Fin D, ∀ x : Fin (b*(b*r)), ∀ i : Fin r,
    compactGaussianHeight (compactSourceGradeTables b v A T D ε)[s][x][i] ≤
      2^(compactSourceOutputPacketExponent b k r D B ε) ∧
    (compactGaussianHeight (compactSourceGradeTables b v A T D ε)[s][x][i]).size ≤
      compactSourceOutputPacketExponent b k r D B ε+1) := by
  intro k r b D v A T B ε hB hT hTB hv hA hε
  classical
  let P : CompactGradeEvalPlan r D := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
  let δ : ℚ := P.tolerance/((b*(b*r)*r : ℕ)+1)
  let K := compactSourceOutputFactorExponent b k r D B ε
  let C := compactSourcePlanCoefficientExponent b k r D B ε
  let Qhat : Vector (CompactMetricVector r) (b*(b*r)) := compactSourceGradeQhat b v A T D ε
  obtain ⟨hc,_,hpos,htol,_⟩ :=
    compact_source_plan_height k r b D v A T B ε hB hT hTB hv hA hε
  have hposP : 0 < P.tolerance := hpos
  have hnpos : (0 : ℚ) < ((b*(b*r)*r : ℕ) : ℚ)+1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hδ : 0 < δ := div_pos hposP hnpos
  have hδB : compactGaussianHeight (δ : GaussianRational) ≤
      2^(compactSourceOutputRequestExponent b k r D B ε) :=
    source_request_binary P.tolerance _ (b*(b*r)*r) htol
  have hK (i j : Fin (b*r)) :
      compactGaussianHeight (compactSourceFactorTable T δ)[i][j] ≤ 2^K :=
    compact_source_factor_binary_height T B _ δ hB hT hTB hδ hδB i j
  have hQ (x : Fin (b*(b*r))) (t : Fin r) :
      compactGaussianHeight Qhat[x][t] ≤ 2^K := by
    let am := (finProdFinEquiv : Fin b × Fin (b*r) ≃ Fin (b*(b*r))).symm x
    simpa only [Qhat,compactSourceGradeQhat,compactCertificateFactorStackTable,
      Fin.getElem_fin,Vector.getElem_ofFn,am,δ,P] using
      hK am.2 (finProdFinEquiv (am.1,t))
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact ⟨hK i j,source_output_width _ _ (hK i j)⟩
  · intro x t
    exact ⟨hQ x t,source_output_width _ _ (hQ x t)⟩
  · intro s x i
    let H := 2^(K+C+1)
    have hH : 2 ≤ H := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ K+C+1)
    have hKH : 2^K ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
    have hCH : 2^C ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
    have hh := source_grade_evaluate_height P Qhat H hH
      (fun a t => (hQ a t).trans hKH) (fun a j t => (hc a j t).1.trans hCH) s x i
    have hout := hh.trans_eq (source_packet_power r K C)
    simpa only [compactSourceGradeTables,compactSourceOutputPacketExponent,P,Qhat,K,C] using
      And.intro hout (source_output_width _ _ hout)

end QuantumAlgorithmResearch.MultivarNorm
