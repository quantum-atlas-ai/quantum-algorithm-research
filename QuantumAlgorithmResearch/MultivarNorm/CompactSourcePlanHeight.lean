module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourcePlanHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGradeHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Polynomial fields of the actual complete source grade evaluation plan

The actual integer floor/sqrt root upper values and G159's actual precision
requests bound all normalized coefficients. One common-denominator finite-sum
bound then controls the actual guard and the positive shared tolerance.
All caps depend on original source/error widths, not supplied output budgets.
These are value-level field bounds, not charged primitive or gate costs.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private theorem compact_plan_rational_le_height (q : ℚ) : q ≤ (compactRationalHeight q : ℚ) := by
  calc
    q = (q.num : ℚ)/(q.den : ℚ) := q.num_div_den.symm
    _ ≤ (q.num.natAbs : ℚ)/(q.den : ℚ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        (q.num : ℚ) ≤ |(q.num : ℚ)| := le_abs_self _
        _ = _ := by simp only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    _ ≤ (q.num.natAbs : ℚ) := div_le_self (by positivity) (by exact_mod_cast q.pos)
    _ ≤ _ := by exact_mod_cast le_max_left q.num.natAbs q.den

theorem compact_rational_sqrt_upper_height (s : ℚ) (p H : ℕ) (hH : 2 ≤ H) (hs : compactRationalHeight s ≤ H) :
    compactRationalHeight (rationalSqrtUpper s p) ≤ 2*H*2^(3*p) := by
  let m := Nat.sqrt ⌊s*(2 : ℚ)^(2*p)⌋₊+1
  let d := 2^p
  have hsH : s ≤ (H : ℚ) := (compact_plan_rational_le_height s).trans (by exact_mod_cast hs)
  have hf : ⌊s*(2 : ℚ)^(2*p)⌋₊ ≤ H*2^(2*p) := by
    have hh : s*(2 : ℚ)^(2*p) ≤ ((H*2^(2*p) : ℕ) : ℚ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right hsH (by positivity)
    exact (Nat.floor_le_floor hh).trans_eq (Nat.floor_natCast (H*2^(2*p)))
  have hm : m ≤ 2*H*2^(2*p) := by
    have hh := (Nat.sqrt_le_self ⌊s*(2 : ℚ)^(2*p)⌋₊).trans hf
    have hone : 1 ≤ H*2^(2*p) := by
      have hp : 0 < H*2^(2*p) := by positivity
      omega
    calc
      m ≤ H*2^(2*p)+1 := Nat.add_le_add_right hh 1
      _ ≤ 2*(H*2^(2*p)) := by omega
      _ = _ := by ring
  have hd : 0 < d := by dsimp [d]; positivity
  have he : gaussianRationalEmbed ((rationalSqrtUpper s p : ℚ) : GaussianRational)=((m : GaussianInt) : ℂ)/((d : GaussianInt) : ℂ) := by
    simp only [gaussianRationalEmbed_ratCast,map_natCast,rationalSqrtUpper,m,d]
    push_cast
    rfl
  have hnum : ‖((m : GaussianInt) : ℂ)‖ ≤ ((2*H*2^(2*p) : ℕ) : ℝ) := by
    simpa using (show (m : ℝ) ≤ (2*H*2^(2*p) : ℕ) from by exact_mod_cast hm)
  have hden : ‖((d : GaussianInt) : ℂ)‖ ≤ (d : ℝ) := by simp
  have hh := compact_gaussian_integer_ratio_height ((rationalSqrtUpper s p : ℚ) : GaussianRational)
    (m : GaussianInt) (d : GaussianInt) (by exact_mod_cast hd.ne') he (2*H*2^(2*p)) d hnum hden
  have hRat : compactRationalHeight (rationalSqrtUpper s p) ≤ compactGaussianHeight ((rationalSqrtUpper s p : ℚ) : GaussianRational) := by
    simpa only [compactGaussianHeight,QuadraticAlgebra.re_ratCast,Rat.cast_id] using (le_max_left
      (compactRationalHeight ((rationalSqrtUpper s p : ℚ) : GaussianRational).re)
      (compactRationalHeight ((rationalSqrtUpper s p : ℚ) : GaussianRational).im))
  apply hRat.trans (hh.trans _)
  apply max_le
  · dsimp only [d]
    rw [mul_assoc,← pow_add]
    rw [show 2*p+p=3*p by omega]
  · dsimp only [d]
    calc
      2^p*2^p = 2^(2*p) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2*H*2^(3*p) := by
        apply (Nat.pow_le_pow_right (by omega) (by omega : 2*p ≤ 3*p)).trans
        exact Nat.le_mul_of_pos_left _ (by omega)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_rational_sqrt_upper_binary_height (s : ℚ) (p V W : ℕ)
    (hs : compactRationalHeight s ≤ 2^V) (hp : p ≤ W) :
    compactRationalHeight (rationalSqrtUpper s p) ≤ 2^(V+3*W+2) := by
  have hH : 2 ≤ 2^(V+1) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ V+1))
  have hh := compact_rational_sqrt_upper_height s p (2^(V+1)) hH
    (hs.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  apply hh.trans
  calc
    2*2^(V+1)*2^(3*p) = 2^(1+(V+1)+3*p) := by
      simp only [pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem compact_gaussian_ratCast_height (q : ℚ) (H : ℕ) (hH : 1 ≤ H) (hq : compactRationalHeight q ≤ H) :
    compactGaussianHeight (q : GaussianRational) ≤ H := by
  rw [compactGaussianHeight,QuadraticAlgebra.re_ratCast,QuadraticAlgebra.im_ratCast]
  apply max_le hq
  simpa [compactRationalHeight] using hH

theorem compact_metric_normalized_column_binary_height {r : ℕ} (G : GaussianRationalTable r) (u : CompactMetricVector r)
    (η : ℚ) (U V W : ℕ)
    (hu : ∀ j : Fin r, compactGaussianHeight u[j] ≤ 2^U)
    (hδ : compactRationalHeight (compactMetricPair G u u).re ≤ 2^V)
    (hp : rationalSqrtPrecision (compactMetricPair G u u).re η ≤ W) (j : Fin r) :
    compactGaussianHeight (compactMetricApproxColumn G η u)[j] ≤ 2^(12*(U+V+3*W+2)) := by
  let E := U+V+3*W+2
  let δ := (compactMetricPair G u u).re
  let p := rationalSqrtPrecision δ η
  let a := rationalSqrtUpper δ p
  have hE : 2 ≤ 2^E := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp only [E]; omega : 1 ≤ E))
  have ha : compactGaussianHeight (a : GaussianRational) ≤ 2^E :=
    compact_gaussian_ratCast_height a (2^E) (by omega)
      ((compact_rational_sqrt_upper_binary_height δ p V W hδ hp).trans (Nat.pow_le_pow_right (by omega) (by dsimp only [E]; omega)))
  have hhu : compactGaussianHeight u[j] ≤ 2^E :=
    (hu j).trans (Nat.pow_le_pow_right (by omega) (by dsimp only [E]; omega))
  have hh := compact_gaussian_div_height u[j] (a : GaussianRational) (2^E) hE hhu ha
  have he : (compactMetricApproxColumn G η u)[j]=u[j]/(a : GaussianRational) := by
    simp only [compactMetricApproxColumn,Fin.getElem_fin,Vector.getElem_ofFn,a,p,δ]
    rw [div_eq_mul_inv,mul_comm]
  rw [he]
  apply hh.trans_eq
  rw [← pow_mul]
  congr 1
  dsimp only [E]
  ring

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

theorem compact_height_power_binary_bound (B P : ℕ) : B^P ≤ 2^(P*B.size) := by
  calc
    _ ≤ (2^B.size)^P := Nat.pow_le_pow_left (Nat.lt_size_self B).le P
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem compact_source_normalized_columns_height {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D B : ℕ)
    (hB : 2 ≤ B) (hT : (compactTailDecode T).PosSemidef)
    (hTB : ∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (s : Fin D) (η : ℚ) (hη : 0 < η) (W : ℕ)
    (hW : η.den.size+compactSourceGradeNormHeightExponent b k r D*B.size ≤ W) (i j : Fin r) :
    let G := compactCertificateTraceMetric b r T
    let us := (compactGradeTables v A G D)[s]
    compactGaussianHeight (compactMetricApproxColumns G η us)[i][j] ≤
      2^(12*(compactSourceGradeCoordHeightExponent b k r D*B.size+
        compactSourceGradeNormHeightExponent b k r D*B.size+3*W+2)) := by
  let G := compactCertificateTraceMetric b r T
  let us := (compactGradeTables v A G D)[s]
  by_cases hi : (compactMetricMask G us)[i]=true
  · have hu (t : Fin r) : compactGaussianHeight us[i][t] ≤ 2^(compactSourceGradeCoordHeightExponent b k r D*B.size) :=
      (compact_source_grade_coordinate_height b v A T D B hB hT hTB hv hA s i t).trans (compact_height_power_binary_bound _ _)
    have hn := compact_source_grade_norm_height b v A T D B hB hT hTB hv hA s i
    have hδ : compactRationalHeight (compactMetricPair G us[i] us[i]).re ≤ 2^(compactSourceGradeNormHeightExponent b k r D*B.size) :=
      ((le_max_left _ _).trans hn).trans (compact_height_power_binary_bound _ _)
    have hp := (compact_source_grade_root_guard b v A T D B hB hT hTB hv hA s i hi η hη).2
    have hh := compact_metric_normalized_column_binary_height G us[i] η _ _ W hu hδ (hp.trans hW) j
    simp only [G,us,Fin.getElem_fin] at hi
    simpa only [G,us,compactMetricApproxColumns,Fin.getElem_fin,Vector.getElem_ofFn,hi,ite_true] using hh
  · simp only [G,us,Fin.getElem_fin] at hi
    simp only [compactMetricApproxColumns,Fin.getElem_fin,Vector.getElem_ofFn,hi,Bool.false_eq_true,ite_false,Vector.getElem_replicate]
    rw [compact_gaussian_zero_height]
    exact Nat.one_le_pow _ _ (by omega)

private theorem compact_plan_rational_abs_height (q : ℚ) : compactRationalHeight |q|=compactRationalHeight q := by
  simp [compactRationalHeight,Int.natAbs_abs]

private theorem compact_plan_guard_pair_height (z : GaussianRational) (H : ℕ) (hH : 2 ≤ H)
    (hz : compactGaussianHeight z ≤ H) :
    compactGaussianHeight ((|z.re|+|z.im| : ℚ) : GaussianRational) ≤ H^18 := by
  have hr : compactRationalHeight |z.re| ≤ H := by rw [compact_plan_rational_abs_height]; exact (le_max_left _ _).trans hz
  have hi : compactRationalHeight |z.im| ≤ H := by rw [compact_plan_rational_abs_height]; exact (le_max_right _ _).trans hz
  have hh := compact_gaussian_sum_height (fun b : Bool => if b then ((|z.re| : ℚ) : GaussianRational) else ((|z.im| : ℚ) : GaussianRational)) H hH (by
    intro b; cases b
    · exact compact_gaussian_ratCast_height _ H (by omega) hi
    · exact compact_gaussian_ratCast_height _ H (by omega) hr)
  simpa [Fintype.sum_bool,add_comm] using hh

theorem compact_metric_guard_grid_height {r D : ℕ} (vs : Vector (Vector (CompactMetricVector r) r) D) (H : ℕ)
    (hH : 2 ≤ H) (hv : ∀ s : Fin D, ∀ i j : Fin r, compactGaussianHeight vs[s][i][j] ≤ H) :
    compactGaussianHeight ((∑ s : Fin D, compactMetricCoordinateGuard vs[s] : ℚ) : GaussianRational) ≤
      H^(108*(D*r^2+1)) := by
  have hh := compact_gaussian_sum_height (fun x : Fin D × Fin r × Fin r =>
    ((|vs[x.1][x.2.1][x.2.2].re|+|vs[x.1][x.2.1][x.2.2].im| : ℚ) : GaussianRational))
    (H^18) (hH.trans (compact_gaussian_base_le_pow H _ hH (by omega)))
    (fun x => compact_plan_guard_pair_height _ H hH (hv x.1 x.2.1 x.2.2))
  simpa only [compactMetricCoordinateGuard,Rat.cast_sum,Fintype.sum_prod_type,Fintype.card_prod,
    Fintype.card_fin,← pow_mul,show 18*(6*(D*(r*r)+1))=108*(D*r^2+1) by ring] using hh

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private theorem compact_plan_half_den_width (ε : ℚ) : (ε/2).den.size ≤ 12*((compactRationalHeight ε).size+1)+1 := by
  let e := (compactRationalHeight ε).size+1
  let H := 2^e
  have hH : 2 ≤ H := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp only [e]; omega : 1 ≤ e))
  have heps : compactGaussianHeight (ε : GaussianRational) ≤ H :=
    compact_gaussian_ratCast_height ε H (by omega)
      ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (by dsimp only [e]; omega)))
  have htwo : compactGaussianHeight (2 : GaussianRational) ≤ H := by
    rw [show compactGaussianHeight (2 : GaussianRational)=2 by decide +kernel]
    exact hH
  have hh := compact_gaussian_div_height (ε : GaussianRational) 2 H hH heps htwo
  have he : ((ε/2 : ℚ) : GaussianRational)=(ε : GaussianRational)/2 := by norm_cast
  rw [← he] at hh
  have hden : (ε/2).den ≤ H^12 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (by
      simpa only [compactGaussianHeight,compactRationalHeight,
        QuadraticAlgebra.re_ratCast,Rat.cast_id] using hh))
  apply (Nat.size_le_size hden).trans_eq
  dsimp only [H,e]
  rw [← pow_mul,Nat.size_pow]
  ring

theorem compact_gaussian_add_height (x y : GaussianRational) (H : ℕ) (hH : 2 ≤ H)
    (hx : compactGaussianHeight x ≤ H) (hy : compactGaussianHeight y ≤ H) :
    compactGaussianHeight (x+y) ≤ H^18 := by
  simpa only [sub_neg_eq_add] using compact_gaussian_sub_height x (-y) H hH hx
    (by simpa only [compact_gaussian_neg_height] using hy)

set_option exponentiation.threshold 8192 in
private theorem compact_plan_tolerance_binary_height (ε κ : ℚ) (E K : ℕ)
    (heps : compactGaussianHeight (ε : GaussianRational) ≤ 2^E)
    (hk : compactGaussianHeight (κ : GaussianRational) ≤ 2^K) :
    compactGaussianHeight ((ε/(2*(κ+1)) : ℚ) : GaussianRational) ≤ 2^(4320*(E+K+2)) := by
  let a := E+K+2
  let H := 2^a
  have hH : 2 ≤ H := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp only [a]; omega : 1 ≤ a))
  have hE : 2^E ≤ H := Nat.pow_le_pow_right (by omega) (by dsimp only [a]; omega)
  have hK : 2^K ≤ H := Nat.pow_le_pow_right (by omega) (by dsimp only [a]; omega)
  have hone : compactGaussianHeight (1 : GaussianRational) ≤ H := by
    rw [show compactGaussianHeight (1 : GaussianRational)=1 by decide +kernel]; omega
  have hκ := compact_gaussian_add_height (κ : GaussianRational) 1 H hH (hk.trans hK) hone
  have hH18 : H ≤ H^18 := compact_gaussian_base_le_pow H _ hH (by omega)
  have htwo : compactGaussianHeight (2 : GaussianRational) ≤ H^18 := by
    rw [show compactGaussianHeight (2 : GaussianRational)=2 by decide +kernel]
    exact hH.trans hH18
  have hden := compact_gaussian_mul_height (2 : GaussianRational) ((κ : GaussianRational)+1) (H^18)
    (hH.trans hH18) htwo hκ
  have hden360 : compactGaussianHeight ((2 : GaussianRational)*((κ : GaussianRational)+1)) ≤ H^360 := by
    exact hden.trans_eq (pow_mul H 18 20).symm
  have hH360 : H ≤ H^360 := compact_gaussian_base_le_pow H _ hH (by omega)
  have hh := compact_gaussian_div_height (ε : GaussianRational)
    ((2 : GaussianRational)*((κ : GaussianRational)+1)) (H^360)
    (hH.trans hH360) (heps.trans (hE.trans hH360)) hden360
  have he : ((ε/(2*(κ+1)) : ℚ) : GaussianRational)=
      (ε : GaussianRational)/((2 : GaussianRational)*((κ : GaussianRational)+1)) := by norm_cast
  rw [he]
  apply hh.trans_eq
  simp only [H,a,← pow_mul]
  congr 1
  ring

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem compact_source_plan_binary_height {k r : ℕ} (b : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)) (D B : ℕ)
    (hB : 2 ≤ B) (hT : (compactTailDecode T).PosSemidef)
    (hTB : ∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B)
    (ε : ℚ) (hε : 0 < ε) :
    let P := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
    (∀ s : Fin D, ∀ i j : Fin r, compactGaussianHeight P.coefficients[s][i][j] ≤
      2^(compactSourcePlanCoefficientExponent b k r D B ε)) ∧
    (compactGaussianHeight ((∑ s : Fin D, compactMetricCoordinateGuard P.coefficients[s] : ℚ) : GaussianRational) ≤
      2^(compactSourcePlanGuardExponent b k r D B ε)) ∧
    (0 < P.tolerance ∧ compactGaussianHeight (P.tolerance : GaussianRational) ≤
      2^(compactSourcePlanToleranceExponent b k r D B ε)) := by
  let G := compactCertificateTraceMetric b r T
  let P := compactGradeEvalPlan v A G D ε
  let N := compactSourcePlanCoefficientExponent b k r D B ε
  let K := compactSourcePlanGuardExponent b k r D B ε
  let E := (compactRationalHeight ε).size
  let κ := ∑ s : Fin D, compactMetricCoordinateGuard P.coefficients[s]
  have hN : 1 ≤ N := by dsimp only [N,compactSourcePlanCoefficientExponent]; omega
  have hc (s : Fin D) (i j : Fin r) : compactGaussianHeight P.coefficients[s][i][j] ≤ 2^N := by
    have he : P.coefficients[s]=compactMetricApproxColumns G (ε/2) (compactGradeTables v A G D)[s] :=
      compact_eval_grade_plan_coefficients v A G D ε s
    rw [he]
    exact compact_source_normalized_columns_height b v A T D B hB hT hTB hv hA s (ε/2) (by positivity)
      (compactSourcePlanRootPrecisionCap b k r D B ε)
      (Nat.add_le_add_right (compact_plan_half_den_width ε) _) i j
  have htwo : 2 ≤ 2^N := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < 2) hN)
  have hκ : compactGaussianHeight (κ : GaussianRational) ≤ 2^K := by
    have hh := compact_metric_guard_grid_height P.coefficients (2^N) htwo hc
    have hex : N*(108*(D*r^2+1))=K := by
      dsimp only [K,compactSourcePlanGuardExponent,N]
      ring
    exact hh.trans_eq ((pow_mul 2 N (108*(D*r^2+1))).symm.trans
      (congrArg (fun t : ℕ => (2 : ℕ)^t) hex))
  have heps : compactGaussianHeight (ε : GaussianRational) ≤ 2^E :=
    compact_gaussian_ratCast_height ε _ (Nat.one_le_pow _ _ (by omega)) (Nat.lt_size_self _).le
  have htol : P.tolerance=ε/(2*(κ+1)) := rfl
  refine ⟨hc,hκ,compact_eval_grade_plan_tolerance_pos v A G D ε hε,?_⟩
  rw [htol]
  exact compact_plan_tolerance_binary_height ε κ E K heps hκ

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

open scoped ComplexOrder

/-- Canonical rational height is bounded by its scalar embedding's Gaussian height. -/
theorem compact_rational_height_le_gaussian (q : ℚ) :
    compactRationalHeight q ≤ compactGaussianHeight (q : GaussianRational) := by
  simpa only [compactGaussianHeight,QuadraticAlgebra.re_ratCast,Rat.cast_id] using
    (le_max_left (compactRationalHeight (q : GaussianRational).re) (compactRationalHeight (q : GaussianRational).im))

private theorem compact_plan_width (x E : ℕ) (hx : x ≤ 2^E) : x.size ≤ E+1 :=
  (Nat.size_le_size hx).trans_eq Nat.size_pow

/-- All actual coefficient, guard and positive tolerance fields have original-input polynomial widths. -/
theorem compact_source_plan_height : ∀ (k r b D : ℕ) (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (B : ℕ) (ε : ℚ),
  2 ≤ B → (compactTailDecode T).PosSemidef →
  (∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) →
  (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B) → 0 < ε →
  let P := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
  let κ := ∑ s : Fin D, compactMetricCoordinateGuard P.coefficients[s]
  (∀ s : Fin D, ∀ i j : Fin r,
    compactGaussianHeight P.coefficients[s][i][j] ≤ 2^(compactSourcePlanCoefficientExponent b k r D B ε) ∧
    (compactGaussianHeight P.coefficients[s][i][j]).size ≤ compactSourcePlanCoefficientExponent b k r D B ε+1) ∧
  (compactRationalHeight κ ≤ 2^(compactSourcePlanGuardExponent b k r D B ε) ∧
    (compactRationalHeight κ).size ≤ compactSourcePlanGuardExponent b k r D B ε+1) ∧
  (0 < P.tolerance ∧ compactRationalHeight P.tolerance ≤ 2^(compactSourcePlanToleranceExponent b k r D B ε) ∧
    (compactRationalHeight P.tolerance).size ≤ compactSourcePlanToleranceExponent b k r D B ε+1) := by
  intro k r b D v A T B ε hB hT hTB hv hA hε
  obtain ⟨hc,hκ,hpos,htol⟩ := compact_source_plan_binary_height b v A T D B hB hT hTB hv hA ε hε
  have hκR := (compact_rational_height_le_gaussian _).trans hκ
  have htolR := (compact_rational_height_le_gaussian _).trans htol
  refine ⟨?_,⟨hκR,compact_plan_width _ _ hκR⟩,hpos,htolR,compact_plan_width _ _ htolR⟩
  intro s i j
  exact ⟨hc s i j,compact_plan_width _ _ (hc s i j)⟩

end QuantumAlgorithmResearch.MultivarNorm
