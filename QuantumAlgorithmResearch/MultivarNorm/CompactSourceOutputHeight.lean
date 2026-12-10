module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceOutputHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactSourcePlanHeight
public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceFactor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem source_root_binary (q η : ℚ) (V : ℕ)
    (hq : 0 < q) (hη : 0 < η)
    (hV : compactRationalHeight q ≤ 2^V) :
    rationalSqrtPrecision q η ≤ η.den.size+V := by
  have hd : q.den ≤ 2^V := (le_max_right _ _).trans hV
  have hp : η.den*q.den < 2^(η.den.size+V) := by
    calc
      _ ≤ η.den*2^V := Nat.mul_le_mul_left _ hd
      _ < 2^η.den.size*2^V :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  have hl := (Nat.log2_lt (Nat.mul_ne_zero η.den_nz q.den_nz)).mpr hp
  have hr := compact_eval_rational_sqrt_precision_den_bound q η hq hη
  omega

private theorem source_two_le_pow (e : ℕ) (he : 1 ≤ e) : 2 ≤ 2^e := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) he

/-- A stored dot product preserves polynomial rational height from a common input bound. -/
theorem compact_gaussian_dot_height {m : ℕ} (x y : Fin m → GaussianRational)
    (H : ℕ) (hH : 2 ≤ H)
    (hx : ∀ t, compactGaussianHeight (x t) ≤ H)
    (hy : ∀ t, compactGaussianHeight (y t) ≤ H) :
    compactGaussianHeight (∑ t : Fin m, x t*y t) ≤ H^(120*(m+1)) := by
  have hp (t : Fin m) : compactGaussianHeight (x t*y t) ≤ H^20 :=
    compact_gaussian_mul_height (x t) (y t) H hH (hx t) (hy t)
  have hs := compact_gaussian_sum_height (fun t : Fin m => x t*y t)
    (H^20) (hH.trans (compact_gaussian_base_le_pow H 20 hH (by omega))) hp
  simpa only [Fintype.card_fin,← pow_mul,
    show 20*(6*(m+1))=120*(m+1) by ring] using hs

private theorem source_factor_sum_height {m : ℕ}
    (T : GaussianRationalTable m) (vs : Vector (CompactMetricVector m) m)
    (H : ℕ) (hH : 2 ≤ H)
    (hT : ∀ a t : Fin m, compactGaussianHeight T[a][t] ≤ H)
    (hv : ∀ a t : Fin m, compactGaussianHeight vs[a][t] ≤ H)
    (i j : Fin m) :
    compactGaussianHeight (∑ t : Fin m, star (vs[i][t])*T[t][j]) ≤ H^(120*(m+1)) :=
  compact_gaussian_dot_height (fun t : Fin m => star (vs[i][t]))
    (fun t : Fin m => T[t][j]) H hH
    (fun t => (compact_gaussian_star_height (vs[i][t])).le.trans (hv i t))
    (fun t => hT t j)

set_option maxHeartbeats 800000 in
/-- Original metric and positive request widths control the actual rational factor entries. -/
theorem compact_source_factor_binary_height {m : ℕ}
    (T : GaussianRationalTable m) (B E : ℕ) (δ : ℚ)
    (hB : 2 ≤ B) (hT : (compactTailDecode T).PosSemidef)
    (hTB : ∀ i j : Fin m, compactGaussianHeight T[i][j] ≤ B)
    (hδ : 0 < δ) (hδB : compactGaussianHeight (δ : GaussianRational) ≤ 2^E)
    (i j : Fin m) :
    compactGaussianHeight (compactSourceFactorTable T δ)[i][j] ≤
      2^(compactSourceFactorBinaryExponent m B E) := by
  classical
  let w := B.size
  let GS := 40*(m+m+2)^3
  let U := GS*w
  let V := GS*compactMetricPairHeightExponent m*w
  let J := 108*(m^2+1)*w
  let Y := 216*(E+J+2)
  let W := Y+1+V
  let R := 12*(U+V+3*W+2)
  let xs := compactMetricColumns
    (gaussianRationalTable (1 : Matrix (Fin m) (Fin m) GaussianRational))
  let us := compactSourceFactorBasis T
  let κ := compactMetricCoordinateGuard T
  let η := δ/(κ+1)
  let vs := compactMetricApproxColumns T η us
  have hxs (a t : Fin m) : compactGaussianHeight xs[a][t] ≤ B := by
    by_cases h : t=a <;>
      simpa [xs,compactMetricColumns,gaussianRationalTable,Matrix.one_apply,h,
        compactGaussianHeight,compactRationalHeight,QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one] using (show 1 ≤ B by omega)
  have hGS : 1 ≤ GS := by
    have hp : 0 < GS := by dsimp [GS]; positivity
    omega
  have hBG : B ≤ B^GS := compact_gaussian_base_le_pow B GS hB hGS
  have hu0 (a t : Fin m) : compactGaussianHeight us[a][t] ≤ B^GS := by
    simpa only [us,compactSourceFactorBasis,xs,GS] using
      compact_metric_column_height T xs B hB hT hTB hxs a t
  have hu (a t : Fin m) : compactGaussianHeight us[a][t] ≤ 2^U :=
    (hu0 a t).trans (compact_height_power_binary_bound B GS)
  have hn (a : Fin m) :
      compactGaussianHeight (compactMetricPair T us[a] us[a]) ≤ 2^V := by
    have hh := compact_metric_pair_trace_height T us[a] us[a] (B^GS)
      (hB.trans hBG) (fun x y => (hTB x y).trans hBG) (hu0 a) (hu0 a)
    have hp : compactGaussianHeight (compactMetricPair T us[a] us[a]) ≤
        B^(GS*compactMetricPairHeightExponent m) := by
      simpa [compactMetricPair,Matrix.mulVec,dotProduct,
        gaussianRationalTableMatrix,← pow_mul] using hh.2.2.2 Finset.univ
    exact hp.trans (compact_height_power_binary_bound _ _)
  have hk : compactGaussianHeight (κ : GaussianRational) ≤ 2^J := by
    have hh := compact_metric_guard_grid_height (Vector.singleton T) B hB
      (by intro s a t; fin_cases s; simpa using hTB a t)
    have hp : compactGaussianHeight (κ : GaussianRational) ≤
        B^(108*(m^2+1)) := by simpa [κ] using hh
    exact hp.trans (compact_height_power_binary_bound _ _)
  have hκ : 0 ≤ κ := compact_eval_metric_coordinate_guard_nonneg T
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηH : compactGaussianHeight (η : GaussianRational) ≤ 2^Y := by
    let Z := E+J+2
    let H := 2^Z
    have hH : 2 ≤ H := source_two_le_pow Z (by dsimp [Z]; omega)
    have hEH : 2^E ≤ H := Nat.pow_le_pow_right (by omega) (by dsimp [Z]; omega)
    have hJH : 2^J ≤ H := Nat.pow_le_pow_right (by omega) (by dsimp [Z]; omega)
    have hone : compactGaussianHeight (1 : GaussianRational) ≤ H := by
      rw [show compactGaussianHeight (1 : GaussianRational)=1 by decide +kernel]
      omega
    have hc := compact_gaussian_add_height (κ : GaussianRational) 1 H hH
      (hk.trans hJH) hone
    have hH18 : H ≤ H^18 := compact_gaussian_base_le_pow H 18 hH (by omega)
    have hh := compact_gaussian_div_height (δ : GaussianRational)
      ((κ : GaussianRational)+1) (H^18) (hH.trans hH18)
      (hδB.trans (hEH.trans hH18)) hc
    have he : (η : GaussianRational)=
        (δ : GaussianRational)/((κ : GaussianRational)+1) := by
      dsimp only [η]; norm_cast
    rw [he]
    apply hh.trans_eq
    simp only [H,Z,Y,← pow_mul]
    congr 1
    ring
  have hηden : η.den.size ≤ Y+1 := by
    have hd : η.den ≤ 2^Y := (le_max_right _ _).trans
      ((compact_rational_height_le_gaussian η).trans hηH)
    exact (Nat.size_le_size hd).trans_eq Nat.size_pow
  obtain ⟨Q,hQ⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (Fin m) _ hT
  have hvs (a t : Fin m) : compactGaussianHeight vs[a][t] ≤ 2^R := by
    by_cases ha : (compactMetricMask T us)[a]=true
    · have hne : compactMetricPair T us[a] us[a] ≠ 0 := by
        simpa only [compactMetricMask,Fin.getElem_fin,Vector.getElem_ofFn,
          decide_eq_true_eq] using ha
      have hp := compact_eval_metric_norm_pos Q T hQ.symm us[a] hne
      have hq : compactRationalHeight (compactMetricPair T us[a] us[a]).re ≤ 2^V :=
        (le_max_left _ _).trans (hn a)
      have hw := source_root_binary _ η V hp hη hq
      have hh := compact_metric_normalized_column_binary_height T us[a] η U V W
        (hu a) hq (hw.trans (by dsimp [W]; omega)) t
      simp only [Fin.getElem_fin] at ha
      simpa only [vs,compactMetricApproxColumns,Fin.getElem_fin,Vector.getElem_ofFn,
        ha,ite_true,R] using hh
    · simp only [Fin.getElem_fin] at ha
      simp only [vs,compactMetricApproxColumns,Fin.getElem_fin,Vector.getElem_ofFn,
        ha,Bool.false_eq_true,ite_false,Vector.getElem_replicate]
      rw [compact_gaussian_zero_height]
      exact Nat.one_le_pow _ _ (by omega)
  let H := 2^(R+w+1)
  have hH : 2 ≤ H := source_two_le_pow _ (by omega)
  have hRH : 2^R ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have hBH : B ≤ H := (Nat.lt_size_self B).le.trans
    (Nat.pow_le_pow_right (by omega) (by dsimp [w]; omega))
  have hs := source_factor_sum_height T vs H hH
    (fun a t => (hTB a t).trans hBH) (fun a t => (hvs a t).trans hRH) i j
  simp only [compactSourceFactorTable,Fin.getElem_fin,Vector.getElem_ofFn]
  apply hs.trans_eq
  simp only [H,← pow_mul,compactSourceFactorBinaryExponent]
  congr 1
  dsimp only [R,W,Y,J,V,U,GS,w]
  ring

end QuantumAlgorithmResearch.MultivarNorm
