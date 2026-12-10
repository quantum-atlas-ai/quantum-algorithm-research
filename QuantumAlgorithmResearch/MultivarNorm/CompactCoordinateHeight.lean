module

public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactOriginalMetric
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Normed.Ring.Int
public import Mathlib.Data.Nat.Size

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Uniform polynomial heights for actual stored metric coordinates

One denominator clears the original G, original input columns and the new vector.
The actual mask selects original Gaussian-integer columns. Cramer's identity
bounds actual reduced coordinates through the original selected Gram, including
singular metrics and zero pivots. The same bound applies to every actual input
prefix, so bit widths do not grow exponentially through the recurrence.
This bounds saved columns/removal outputs, not all scalar temporaries or the
complete arithmetic/gate compiler; those remain separate obligations.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
set_option backward.isDefEq.respectTransparency false
open Matrix

private theorem compact_height_fraction_reduced_bounds (n : ℤ) (d : ℕ) (hd : 0 < d) :
    ((n : ℚ)/(d : ℚ)).num.natAbs ≤ n.natAbs ∧ ((n : ℚ)/(d : ℚ)).den ≤ d := by
  let q : ℚ := (n : ℚ)/(d : ℚ)
  have hq : q = Rat.divInt n (d : ℤ) := by rw [Rat.divInt_eq_div]; simp [q]
  obtain ⟨a,ha,hb⟩ := Rat.num_den_mk (by exact_mod_cast hd.ne') hq
  have hdp : (0 : ℤ) < q.den := by exact_mod_cast q.pos
  have hap : 0 < a := by nlinarith [show (0 : ℤ) < d by exact_mod_cast hd]
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hap.ne'
  have ha1 : 1 ≤ a.natAbs := by omega
  have hna : n.natAbs=a.natAbs*q.num.natAbs := by simpa only [Int.natAbs_mul] using congrArg Int.natAbs ha
  have hda : d=a.natAbs*q.den := by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hb
  change q.num.natAbs ≤ n.natAbs ∧ q.den ≤ d
  constructor
  · calc
      _ = 1*q.num.natAbs := (one_mul _).symm
      _ ≤ a.natAbs*q.num.natAbs := Nat.mul_le_mul_right _ ha1
      _ = _ := hna.symm
  · calc
      _ = 1*q.den := (one_mul _).symm
      _ ≤ a.natAbs*q.den := Nat.mul_le_mul_right _ ha1
      _ = _ := hda.symm

private theorem compact_height_det_norm_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (L : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ L) :
    ‖A.det‖ ≤ (Fintype.card I).factorial*L^(Fintype.card I) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, L^(Fintype.card I) := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      simpa only [Finset.prod_const, Finset.card_univ] using
        Finset.prod_le_prod₀ (s := (Finset.univ : Finset I))
          (fun i _ => norm_nonneg (A (σ i) i)) (fun i _ => hA (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

private theorem compact_height_adjugate_norm_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (L : ℝ) (hL : 1 ≤ L) (hA : ∀ i j, ‖A i j‖ ≤ L) (i j : I) :
    ‖A.adjugate i j‖ ≤ (Fintype.card I).factorial*L^(Fintype.card I) := by
  rw [Matrix.adjugate_apply]
  apply compact_height_det_norm_bound
  intro a b
  by_cases ha : a=j
  · subst a
    by_cases hb : b=i
    · simp [Matrix.updateRow_apply,hb,hL]
    · simp [Matrix.updateRow_apply,hb,hL.trans' (by norm_num : (0 : ℝ) ≤ 1)]
  · simpa [Matrix.updateRow_apply,ha] using hA a b



private theorem compact_height_real_fraction_height (q : GaussianRational) (N : GaussianInt) (d M : ℕ) (hd : 0 < d)
    (hq : gaussianRationalEmbed q=(N : ℂ)/(d : ℂ)) (hN : ‖(N : ℂ)‖ ≤ (M : ℝ)) (hM : d ≤ M) :
    compactGaussianHeight q ≤ M := by
  have hre : q.re=(N.re : ℚ)/(d : ℚ) := by
    have h := congrArg Complex.re hq
    simp only [gaussianRationalEmbed_re,← Complex.ofReal_natCast,Complex.div_ofReal_re,← GaussianInt.intCast_re] at h
    exact_mod_cast h
  have him : q.im=(N.im : ℚ)/(d : ℚ) := by
    have h := congrArg Complex.im hq
    simp only [gaussianRationalEmbed_im,← Complex.ofReal_natCast,Complex.div_ofReal_im,← GaussianInt.intCast_im] at h
    exact_mod_cast h
  have hnr : N.re.natAbs ≤ M := by
    have hh := (Complex.abs_re_le_norm (N : ℂ)).trans hN
    simp only [← GaussianInt.intCast_re,← Int.cast_abs,← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hni : N.im.natAbs ≤ M := by
    have hh := (Complex.abs_im_le_norm (N : ℂ)).trans hN
    simp only [← GaussianInt.intCast_im,← Int.cast_abs,← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  obtain ⟨hrn,hrd⟩ := compact_height_fraction_reduced_bounds N.re d hd
  obtain ⟨hin,hid⟩ := compact_height_fraction_reduced_bounds N.im d hd
  simp only [compactGaussianHeight,compactRationalHeight,max_le_iff,hre,him]
  exact ⟨⟨hrn.trans hnr,hrd.trans hM⟩,⟨hin.trans hni,hid.trans hM⟩⟩

private theorem compact_height_gaussian_ratio_height (q : GaussianRational) (a b : GaussianInt) (hb : b ≠ 0)
    (hq : gaussianRationalEmbed q=(a : ℂ)/(b : ℂ)) (A B : ℕ)
    (ha : ‖(a : ℂ)‖ ≤ (A : ℝ)) (hB : ‖(b : ℂ)‖ ≤ (B : ℝ)) :
    compactGaussianHeight q ≤ max (A*B) (B*B) := by
  let N := a*star b
  let d := b.norm.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hb)
  have hdC : (d : ℂ)=Complex.normSq (b : ℂ) := by simp [d]
  have hq' : gaussianRationalEmbed q=(N : ℂ)/(d : ℂ) := by
    rw [hq,hdC]
    dsimp [N]
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_star,div_eq_mul_inv,Complex.inv_def]
    push_cast
    ring
  apply compact_height_real_fraction_height q N d _ hd hq'
  · calc
      ‖(N : ℂ)‖ = ‖(a : ℂ)‖*‖(b : ℂ)‖ := by simp [N,GaussianInt.toComplex_mul,GaussianInt.toComplex_star]
      _ ≤ (A : ℝ)*B := mul_le_mul ha hB (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ((max (A*B) (B*B) : ℕ) : ℝ) := by exact_mod_cast le_max_left (A*B) (B*B)
  · have he : (d : ℝ)=‖(b : ℂ)‖^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [d]
    have hh : (d : ℝ) ≤ ((B*B : ℕ) : ℝ) := by
      rw [he,Nat.cast_mul]
      nlinarith [norm_nonneg (b : ℂ)]
    exact (by exact_mod_cast hh : d ≤ B*B).trans (le_max_right _ _)

private theorem compact_height_integer_cramer_ratio {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I GaussianInt) (h : I → GaussianInt) (c : I → GaussianInt) (v : GaussianInt)
    (D : ℕ) (hD : 0 < D) (hdet : A.det ≠ 0) (a : I → ℂ)
    (ha : A.map GaussianInt.toComplex *ᵥ a=fun i => (h i : ℂ)) :
    ((v : ℂ)-∑ i, (c i : ℂ)*a i)/(D : ℂ)=
      ((v*A.det-∑ i, c i*(A.adjugate *ᵥ h) i : GaussianInt) : ℂ)/
        (((D : GaussianInt)*A.det : GaussianInt) : ℂ) := by
  let AC := A.map GaussianInt.toComplex
  have hdc : AC.det ≠ 0 := by
    change (GaussianInt.toComplex.mapMatrix A).det ≠ 0
    rw [← GaussianInt.toComplex.map_det]
    exact GaussianInt.toComplex_eq_zero.not.mpr hdet
  have he : AC.adjugate *ᵥ (fun i => (h i : ℂ))=AC.det • a := by
    rw [← ha,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hn : ((v*A.det-∑ i, c i*(A.adjugate *ᵥ h) i : GaussianInt) : ℂ)=
      AC.det*((v : ℂ)-∑ i, (c i : ℂ)*a i) := by
    simp only [map_sub,map_sum,map_mul,GaussianInt.toComplex.map_det]
    have hm (i : I) : ((A.adjugate *ᵥ h) i : ℂ)=(AC.adjugate *ᵥ (fun i => (h i : ℂ))) i := by
      rw [GaussianInt.toComplex.map_mulVec]
      change (GaussianInt.toComplex.mapMatrix A.adjugate *ᵥ (fun i => (h i : ℂ))) i=_
      rw [GaussianInt.toComplex.map_adjugate]
      rfl
    change (v : ℂ)*AC.det-∑ i, (c i : ℂ)*((A.adjugate *ᵥ h) i : ℂ)=_
    simp_rw [hm,he,Pi.smul_apply,smul_eq_mul]
    rw [mul_sub,Finset.mul_sum]
    apply congrArg₂ (·-·) (mul_comm _ _)
    apply Finset.sum_congr rfl
    intro i _
    ring

  rw [hn,map_mul,map_natCast,GaussianInt.toComplex.map_det]
  have hdC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  change ((v : ℂ)-∑ i, (c i : ℂ)*a i)/(D : ℂ)=
    (AC.det*((v : ℂ)-∑ i, (c i : ℂ)*a i))/((D : ℂ)*AC.det)
  field_simp

private theorem compact_height_gi_det_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I GaussianInt)
    (L : ℕ) (hA : ∀ i j, ‖(A i j : ℂ)‖ ≤ (L : ℝ)) :
    ‖(A.det : ℂ)‖ ≤ (((Fintype.card I).factorial*L^(Fintype.card I) : ℕ) : ℝ) := by
  rw [GaussianInt.toComplex.map_det]
  exact_mod_cast compact_height_det_norm_bound (GaussianInt.toComplex.mapMatrix A) (L : ℝ) hA

private theorem compact_height_gi_adj_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I GaussianInt)
    (L : ℕ) (hL : 1 ≤ L) (hA : ∀ i j, ‖(A i j : ℂ)‖ ≤ (L : ℝ)) (i j : I) :
    ‖(A.adjugate i j : ℂ)‖ ≤ (((Fintype.card I).factorial*L^(Fintype.card I) : ℕ) : ℝ) := by
  have hh := compact_height_adjugate_norm_bound (GaussianInt.toComplex.mapMatrix A) (L : ℝ) (by exact_mod_cast hL) hA i j
  rw [← GaussianInt.toComplex.map_adjugate] at hh
  exact_mod_cast hh

private theorem compact_height_integer_solution_height {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I GaussianInt) (h : I → GaussianInt) (c : I → GaussianInt) (v : GaussianInt)
    (D L M H : ℕ) (hD : 0 < D) (hL : 1 ≤ L) (hdet : A.det ≠ 0)
    (hA : ∀ i j, ‖(A i j : ℂ)‖ ≤ (L : ℝ))
    (hc : ∀ i, ‖(c i : ℂ)‖ ≤ (M : ℝ)) (hv : ‖(v : ℂ)‖ ≤ (M : ℝ))
    (hh : ∀ i, ‖(h i : ℂ)‖ ≤ (H : ℝ))
    (a : I → ℂ) (ha : A.map GaussianInt.toComplex *ᵥ a=fun i => (h i : ℂ))
    (q : GaussianRational) (hq : gaussianRationalEmbed q=((v : ℂ)-∑ i, (c i : ℂ)*a i)/(D : ℂ)) :
    let n := Fintype.card I
    let F := n.factorial*L^n
    compactGaussianHeight q ≤ max ((M*F*(1+n*n*H))*(D*F)) ((D*F)*(D*F)) := by
  let n := Fintype.card I
  let F := n.factorial*L^n
  let N : GaussianInt := v*A.det-∑ i, c i*(A.adjugate *ᵥ h) i
  let d : GaussianInt := (D : GaussianInt)*A.det
  have hF : ‖(A.det : ℂ)‖ ≤ (F : ℝ) := compact_height_gi_det_bound A L hA
  have hAdj (i j : I) : ‖(A.adjugate i j : ℂ)‖ ≤ (F : ℝ) := compact_height_gi_adj_bound A L hL hA i j
  have hrow (i : I) : ‖((A.adjugate *ᵥ h) i : ℂ)‖ ≤ ((n*F*H : ℕ) : ℝ) := by
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : I, (F : ℝ)*H := by
        exact Finset.sum_le_sum (fun j _ => by
          rw [norm_mul]
          exact mul_le_mul (hAdj i j) (hh j) (norm_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by simp [n,Nat.cast_mul,mul_assoc]
  have hN : ‖(N : ℂ)‖ ≤ ((M*F*(1+n*n*H) : ℕ) : ℝ) := by
    dsimp [N]
    simp only [map_sub,map_sum,map_mul]
    calc
      _ ≤ ‖(v : ℂ)‖*‖(A.det : ℂ)‖+∑ i : I, ‖(c i : ℂ)‖*‖((A.adjugate *ᵥ h) i : ℂ)‖ := by
        exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul])
          ((norm_sum_le _ _).trans (by simp only [norm_mul]; rfl)))
      _ ≤ (M : ℝ)*F+∑ _i : I, (M : ℝ)*((n*F*H : ℕ) : ℝ) := by
        apply add_le_add (mul_le_mul hv hF (norm_nonneg _) (Nat.cast_nonneg _))
        exact Finset.sum_le_sum (fun i _ => mul_le_mul (hc i) (hrow i) (norm_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by simp [n,Nat.cast_mul,Nat.cast_add]; ring
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast hD.ne') hdet
  have hdB : ‖(d : ℂ)‖ ≤ ((D*F : ℕ) : ℝ) := by
    simp only [d,map_mul,map_natCast,norm_mul,Complex.norm_natCast,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg D)
  have hqd : gaussianRationalEmbed q=(N : ℂ)/(d : ℂ) :=
    hq.trans (compact_height_integer_cramer_ratio A h c v D hD hdet a ha)
  exact compact_height_gaussian_ratio_height q N d hd hqd _ _ hN hdB

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem compact_height_gi_star_map {R C : Type} (A : Matrix R C GaussianInt) :
    Aᴴ.map GaussianInt.toComplex=(A.map GaussianInt.toComplex)ᴴ :=
  Matrix.conjTranspose_map _ GaussianInt.toComplex_star

private theorem compact_height_scaled_gram {r : ℕ} {I : Type} [_unusedFintypeI : Fintype I] [_unusedDecidableEqI : DecidableEq I]
    (G : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) I ℂ) (D : ℕ)
    (G0 : Matrix (Fin r) (Fin r) GaussianInt) (C0 : Matrix (Fin r) I GaussianInt)
    (hG : G0.map GaussianInt.toComplex=(D : ℂ) • G)
    (hC : C0.map GaussianInt.toComplex=(D : ℂ) • B) :
    (C0ᴴ*G0*C0).map GaussianInt.toComplex=(D : ℂ)^3 • (Bᴴ*G*B) := by
  rw [Matrix.map_mul,Matrix.map_mul,compact_height_gi_star_map,hG,hC]
  simp only [Matrix.conjTranspose_smul,star_natCast,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

private theorem compact_height_scaled_rhs {r : ℕ} {I : Type} [_unusedFintypeI : Fintype I] [_unusedDecidableEqI : DecidableEq I]
    (G : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) I ℂ) (v : Fin r → ℂ) (D : ℕ)
    (G0 : Matrix (Fin r) (Fin r) GaussianInt) (C0 : Matrix (Fin r) I GaussianInt)
    (v0 : Fin r → GaussianInt)
    (hG : G0.map GaussianInt.toComplex=(D : ℂ) • G)
    (hC : C0.map GaussianInt.toComplex=(D : ℂ) • B)
    (hv : (fun i => (v0 i : ℂ))=(D : ℂ) • v) :
    (fun i => (((C0ᴴ*G0) *ᵥ v0) i : ℂ))=(D : ℂ)^3 • ((Bᴴ*G) *ᵥ v) := by
  have hm : (fun i => (((C0ᴴ*G0) *ᵥ v0) i : ℂ))=
      ((C0.map GaussianInt.toComplex)ᴴ*G0.map GaussianInt.toComplex) *ᵥ (fun i => (v0 i : ℂ)) := by
    funext i
    rw [GaussianInt.toComplex.map_mulVec,Matrix.map_mul,compact_height_gi_star_map]
    rfl
  rw [hm,hG,hC,hv]
  simp only [Matrix.conjTranspose_smul,star_natCast,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
  congr 1
  ring

private theorem compact_height_cleared_system {r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (G : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) I ℂ) (v : Fin r → ℂ) (D : ℕ)
    (G0 : Matrix (Fin r) (Fin r) GaussianInt) (C0 : Matrix (Fin r) I GaussianInt)
    (v0 : Fin r → GaussianInt)
    (hG : G0.map GaussianInt.toComplex=(D : ℂ) • G)
    (hC : C0.map GaussianInt.toComplex=(D : ℂ) • B)
    (hv : (fun i => (v0 i : ℂ))=(D : ℂ) • v)
    (hInv : IsUnit (Bᴴ*G*B).det) :
    let a := (Bᴴ*G*B)⁻¹ *ᵥ ((Bᴴ*G) *ᵥ v)
    (C0ᴴ*G0*C0).map GaussianInt.toComplex *ᵥ a=
      fun i => (((C0ᴴ*G0) *ᵥ v0) i : ℂ) := by
  dsimp only
  rw [compact_height_scaled_gram G B D G0 C0 hG hC,compact_height_scaled_rhs G B v D G0 C0 v0 hG hC hv]
  rw [Matrix.smul_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hInv,Matrix.one_mulVec]

private theorem compact_height_cleared_det_nonzero {r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (G : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) I ℂ) (D : ℕ) (hD : 0 < D)
    (G0 : Matrix (Fin r) (Fin r) GaussianInt) (C0 : Matrix (Fin r) I GaussianInt)
    (hG : G0.map GaussianInt.toComplex=(D : ℂ) • G)
    (hC : C0.map GaussianInt.toComplex=(D : ℂ) • B)
    (hInv : IsUnit (Bᴴ*G*B).det) : (C0ᴴ*G0*C0).det ≠ 0 := by
  intro hz
  have hh : (GaussianInt.toComplex.mapMatrix (C0ᴴ*G0*C0)).det=0 := by
    rw [← GaussianInt.toComplex.map_det,hz,map_zero]
  change ((C0ᴴ*G0*C0).map GaussianInt.toComplex).det=0 at hh
  rw [compact_height_scaled_gram G B D G0 C0 hG hC,Matrix.det_smul] at hh
  have hdC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hdC)) (isUnit_iff_ne_zero.mp hInv) hh

private theorem compact_height_gi_matrix_mul_bound {R C K : Type} [Fintype K]
    (A : Matrix R K GaussianInt) (B : Matrix K C GaussianInt) (M N : ℕ)
    (hA : ∀ i j, ‖(A i j : ℂ)‖ ≤ (M : ℝ))
    (hB : ∀ i j, ‖(B i j : ℂ)‖ ≤ (N : ℝ)) (i : R) (j : C) :
    ‖((A*B) i j : ℂ)‖ ≤ ((Fintype.card K*M*N : ℕ) : ℝ) := by
  simp only [Matrix.mul_apply,map_sum,map_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t : K, (M : ℝ)*N := by
      exact Finset.sum_le_sum (fun t _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i t) (hB t j) (norm_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by simp [Nat.cast_mul,mul_assoc]

private theorem compact_height_gi_matrix_vec_bound {R K : Type} [Fintype K]
    (A : Matrix R K GaussianInt) (v : K → GaussianInt) (M N : ℕ)
    (hA : ∀ i j, ‖(A i j : ℂ)‖ ≤ (M : ℝ))
    (hv : ∀ i, ‖(v i : ℂ)‖ ≤ (N : ℝ)) (i : R) :
    ‖((A *ᵥ v) i : ℂ)‖ ≤ ((Fintype.card K*M*N : ℕ) : ℝ) := by
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t : K, (M : ℝ)*N := by
      exact Finset.sum_le_sum (fun t _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i t) (hv t) (norm_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by simp [Nat.cast_mul,mul_assoc]

private theorem compact_height_cleared_gram_bounds {r : ℕ} {I : Type} [_unusedFintypeI : Fintype I] [_unusedDecidableEqI : DecidableEq I]
    (G0 : Matrix (Fin r) (Fin r) GaussianInt) (C0 : Matrix (Fin r) I GaussianInt)
    (v0 : Fin r → GaussianInt) (M : ℕ)
    (hG : ∀ i j, ‖(G0 i j : ℂ)‖ ≤ (M : ℝ))
    (hC : ∀ i j, ‖(C0 i j : ℂ)‖ ≤ (M : ℝ))
    (hv : ∀ i, ‖(v0 i : ℂ)‖ ≤ (M : ℝ)) :
    (∀ i j, ‖((C0ᴴ*G0*C0) i j : ℂ)‖ ≤ ((r*r*M^3 : ℕ) : ℝ)) ∧
    (∀ i, ‖(((C0ᴴ*G0) *ᵥ v0) i : ℂ)‖ ≤ ((r*r*M^3 : ℕ) : ℝ)) := by
  have hS (i : I) (j : Fin r) : ‖(C0ᴴ i j : ℂ)‖ ≤ (M : ℝ) := by
    simpa [Matrix.conjTranspose_apply,GaussianInt.toComplex_star] using hC j i
  have hCG (i : I) (j : Fin r) := compact_height_gi_matrix_mul_bound C0ᴴ G0 M M hS hG i j
  simp only [Fintype.card_fin] at hCG
  constructor
  · intro i j
    have hh := compact_height_gi_matrix_mul_bound (C0ᴴ*G0) C0 (r*M*M) M hCG hC i j
    simpa only [Fintype.card_fin,show r*(r*M*M)*M=r*r*M^3 by ring] using hh
  · intro i
    have hh := compact_height_gi_matrix_vec_bound (C0ᴴ*G0) v0 (r*M*M) M hCG hv i
    simpa only [Fintype.card_fin,show r*(r*M*M)*M=r*r*M^3 by ring] using hh

private theorem compact_height_cleared_coordinate {r : ℕ} {I : Type} [Fintype I]
    (B : Matrix (Fin r) I ℂ) (v : Fin r → ℂ) (D : ℕ) (hD : 0 < D)
    (C0 : Matrix (Fin r) I GaussianInt) (v0 : Fin r → GaussianInt)
    (hC : C0.map GaussianInt.toComplex=(D : ℂ) • B)
    (hv : (fun i => (v0 i : ℂ))=(D : ℂ) • v) (a : I → ℂ) (j : Fin r) :
    v j-(B *ᵥ a) j=((v0 j : ℂ)-∑ i, (C0 j i : ℂ)*a i)/(D : ℂ) := by
  have hvj : (v0 j : ℂ)=(D : ℂ)*v j := congrFun hv j
  have hc (i : I) : (C0 j i : ℂ)=(D : ℂ)*B j i := congrFun (congrFun hC j) i
  rw [hvj]
  simp_rw [hc]
  simp only [Matrix.mulVec,dotProduct]
  simp only [mul_assoc]
  rw [← Finset.mul_sum,← mul_sub]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne')).symm

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private def compactHeightCommonDen {I : Type} [Fintype I] (z : I → GaussianRational) : ℕ :=
  ∏ i, (z i).re.den*(z i).im.den

private def compactHeightClearedInteger (D : ℕ) (z : GaussianRational) : GaussianInt :=
  ⟨z.re.num*(D/z.re.den : ℕ),z.im.num*(D/z.im.den : ℕ)⟩

private theorem compact_height_common_den_pos {I : Type} [Fintype I] (z : I → GaussianRational) : 0 < compactHeightCommonDen z := by
  apply Finset.prod_pos
  intro i _
  exact Nat.mul_pos (z i).re.pos (z i).im.pos

private theorem compact_height_common_den_dvd {I : Type} [Fintype I] (z : I → GaussianRational) (i : I) :
    (z i).re.den ∣ compactHeightCommonDen z ∧ (z i).im.den ∣ compactHeightCommonDen z := by
  have hd : (z i).re.den*(z i).im.den ∣ compactHeightCommonDen z := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact ⟨(dvd_mul_right _ _).trans hd,(dvd_mul_left _ _).trans hd⟩

private theorem compact_height_common_den_bound {I : Type} [Fintype I] (z : I → GaussianRational) (B : ℕ)
    (hz : ∀ i, compactGaussianHeight (z i) ≤ B) : compactHeightCommonDen z ≤ B^(2*Fintype.card I) := by
  have hre (i : I) : (z i).re.den ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans (hz i))
  have him (i : I) : (z i).im.den ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (hz i))
  calc
    _ ≤ ∏ _i : I, B^2 := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun i _ => by simpa only [pow_two] using Nat.mul_le_mul (hre i) (him i))
    _ = _ := by simp [← pow_mul]

private theorem compact_height_cleared_rat (q : ℚ) (D : ℕ) (hd : q.den ∣ D) :
    ((q.num*(D/q.den : ℕ) : ℤ) : ℚ)=(D : ℚ)*q := by
  have he : ((D/q.den : ℕ) : ℚ)=(D : ℚ)/(q.den : ℚ) := Nat.cast_div hd (by exact_mod_cast q.pos.ne')
  rw [Int.cast_mul,Int.cast_natCast,he]
  calc
    (q.num : ℚ)*((D : ℚ)/q.den)=(D : ℚ)*((q.num : ℚ)/q.den) := by ring
    _ = _ := by rw [q.num_div_den]

private theorem compact_height_cleared_embed (z : GaussianRational) (D : ℕ) (hre : z.re.den ∣ D) (him : z.im.den ∣ D) :
    (compactHeightClearedInteger D z : ℂ)=(D : ℂ)*gaussianRationalEmbed z := by
  apply Complex.ext
  · simpa only [compactHeightClearedInteger,GaussianInt.re_toComplex,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,gaussianRationalEmbed_re] using (by exact_mod_cast compact_height_cleared_rat z.re D hre :
      ((z.re.num*(D/z.re.den : ℕ) : ℤ) : ℝ)=(D : ℝ)*(z.re : ℝ))
  · simpa only [compactHeightClearedInteger,GaussianInt.im_toComplex,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,add_zero,gaussianRationalEmbed_im] using (by exact_mod_cast compact_height_cleared_rat z.im D him :
      ((z.im.num*(D/z.im.den : ℕ) : ℤ) : ℝ)=(D : ℝ)*(z.im : ℝ))

private theorem compact_height_rat_norm_height (q : ℚ) : |(q : ℝ)| ≤ (compactRationalHeight q : ℝ) := by
  have he : (q : ℝ)=(q.num : ℝ)/(q.den : ℝ) := by exact_mod_cast q.num_div_den.symm
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  calc
    _ = (q.num.natAbs : ℝ)/(q.den : ℝ) := by
      rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]
      simp only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    _ ≤ (q.num.natAbs : ℝ) := div_le_self (Nat.cast_nonneg _) hd
    _ ≤ _ := by exact_mod_cast le_max_left q.num.natAbs q.den

private theorem compact_height_gaussian_norm_height (z : GaussianRational) (B : ℕ) (hz : compactGaussianHeight z ≤ B) :
    ‖gaussianRationalEmbed z‖ ≤ ((2*B : ℕ) : ℝ) := by
  have hre : compactRationalHeight z.re ≤ B := (le_max_left _ _).trans hz
  have him : compactRationalHeight z.im ≤ B := (le_max_right _ _).trans hz
  have hr := (compact_height_rat_norm_height z.re).trans (Nat.cast_le.mpr hre : (compactRationalHeight z.re : ℝ) ≤ B)
  have hi := (compact_height_rat_norm_height z.im).trans (Nat.cast_le.mpr him : (compactRationalHeight z.im : ℝ) ≤ B)
  have hn := Complex.norm_le_abs_re_add_abs_im (gaussianRationalEmbed z)
  simp only [gaussianRationalEmbed_re,gaussianRationalEmbed_im] at hn
  push_cast
  linarith

private theorem compact_height_common_cleared_bound {I : Type} [Fintype I] (z : I → GaussianRational) (B : ℕ)
    (hz : ∀ i, compactGaussianHeight (z i) ≤ B) (i : I) :
    ‖(compactHeightClearedInteger (compactHeightCommonDen z) (z i) : ℂ)‖ ≤ ((2*B*compactHeightCommonDen z : ℕ) : ℝ) := by
  obtain ⟨hr,hi⟩ := compact_height_common_den_dvd z i
  rw [compact_height_cleared_embed _ _ hr hi,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (compactHeightCommonDen z : ℝ)*((2*B : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (compact_height_gaussian_norm_height (z i) B (hz i)) (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem compact_height_projection_height_cap (r c n B D M : ℕ) (hB : 2 ≤ B) (hn : n ≤ c)
    (hD : D ≤ B^(2*(r+c+2)^2)) (hM : M ≤ B^(3*(r+c+2)^2)) :
    let s := r+c+2
    let L := 1+r*r*M^3
    let F := n.factorial*L^n
    max ((M*F*(1+n*n*L))*(D*F)) ((D*F)*(D*F)) ≤ B^(40*s^3) := by
  let s := r+c+2
  let L := 1+r*r*M^3
  let F := n.factorial*L^n
  change max ((M*F*(1+n*n*L))*(D*F)) ((D*F)*(D*F)) ≤ B^(40*s^3)
  have hs : 2 ≤ s := by omega
  have hr : r ≤ s := by omega
  have hns : n ≤ s := by omega
  have hsB : s ≤ B^s := (Nat.lt_two_pow_self (n := s)).le.trans (Nat.pow_le_pow_left hB s)
  have hrB : r ≤ B^s := hr.trans hsB
  have hp (a : ℕ) : 1 ≤ B^a := Nat.one_le_pow a B (by omega)
  have hA : r*r*M^3 ≤ B^(2*s+9*s^2) := by
    calc
      _ ≤ (B^s)*(B^s)*(B^(3*s^2))^3 := by gcongr
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; ring
  have hL : L ≤ B^(11*s^2) := by
    calc
      L ≤ 2*B^(2*s+9*s^2) := by dsimp [L]; nlinarith [hp (2*s+9*s^2)]
      _ ≤ B*B^(2*s+9*s^2) := Nat.mul_le_mul_right _ hB
      _ = B^(1+(2*s+9*s^2)) := by simpa only [pow_one] using (pow_add B 1 _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hfact : n.factorial ≤ B^(s^2) := by
    calc
      _ ≤ s.factorial := Nat.factorial_le hns
      _ ≤ s^s := Nat.factorial_le_pow s
      _ ≤ (B^s)^s := Nat.pow_le_pow_left hsB s
      _ = _ := by rw [← pow_mul,pow_two]
  have hF : F ≤ B^(12*s^3) := by
    calc
      F ≤ B^(s^2)*(B^(11*s^2))^s := by
        dsimp [F]
        gcongr
        exact hp (11*s^2)
      _ = B^(s^2+11*s^2*s) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hnB : n ≤ B^s := hns.trans hsB
  have hfac : 1+n*n*L ≤ B^(13*s^2) := by
    have hb : n*n*L ≤ B^(2*s+11*s^2) := by
      calc
        _ ≤ (B^s)*(B^s)*B^(11*s^2) := by gcongr
        _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring
    calc
      _ ≤ 2*B^(2*s+11*s^2) := by nlinarith [hp (2*s+11*s^2)]
      _ ≤ B*B^(2*s+11*s^2) := Nat.mul_le_mul_right _ hB
      _ = B^(1+(2*s+11*s^2)) := by simpa only [pow_one] using (pow_add B 1 _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hN : M*F*(1+n*n*L) ≤ B^(20*s^3) := by
    calc
      _ ≤ B^(3*s^2)*B^(12*s^3)*B^(13*s^2) := by gcongr
      _ = B^(3*s^2+12*s^3+13*s^2) := by rw [← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hdF : D*F ≤ B^(13*s^3) := by
    calc
      _ ≤ B^(2*s^2)*B^(12*s^3) := Nat.mul_le_mul hD hF
      _ = B^(2*s^2+12*s^3) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  apply max_le
  · calc
      _ ≤ B^(20*s^3)*B^(13*s^3) := Nat.mul_le_mul hN hdF
      _ = B^(33*s^3) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · calc
      _ ≤ B^(13*s^3)*B^(13*s^3) := Nat.mul_le_mul hdF hdF
      _ = B^(26*s^3) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private abbrev CompactMetricHeightInputIndex (r c : ℕ) := (Fin r × Fin r) ⊕ ((Fin c × Fin r) ⊕ Fin r)

private def compactMetricHeightEntry {r c : ℕ} (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c)
    (v : CompactMetricVector r) : CompactMetricHeightInputIndex r c → GaussianRational :=
  Sum.elim (fun ij => G[ij.1][ij.2]) (Sum.elim (fun ij => xs[ij.1][ij.2]) (fun j => v[j]))

theorem compact_metric_remove_height {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (v : CompactMetricVector r) (B : ℕ)
    (hB : 2 ≤ B) (hG : (compactTailDecode G).PosSemidef)
    (hGB : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hxB : ∀ i : Fin c, ∀ j : Fin r, compactGaussianHeight xs[i][j] ≤ B)
    (hvB : ∀ j : Fin r, compactGaussianHeight v[j] ≤ B) (j : Fin r) :
    compactGaussianHeight (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j] ≤
      B^(40*(r+c+2)^3) := by
  let z := compactMetricHeightEntry G xs v
  have hz (i : CompactMetricHeightInputIndex r c) : compactGaussianHeight (z i) ≤ B := by
    rcases i with ij|(ij|j)
    · exact hGB ij.1 ij.2
    · exact hxB ij.1 ij.2
    · exact hvB j
  let D := compactHeightCommonDen z
  let M := 2*B*D
  let L := 1+r*r*M^3
  let G0 : Matrix (Fin r) (Fin r) GaussianInt := fun a b => compactHeightClearedInteger D G[a][b]
  let I := CompactMetricActiveOriginal G xs
  let C := compactMetricSelectedColumns G xs
  let C0 : Matrix (Fin r) I GaussianInt := fun a i => compactHeightClearedInteger D xs[i.val][a]
  let v0 : Fin r → GaussianInt := fun a => compactHeightClearedInteger D v[a]
  let vv : Fin r → ℂ := fun a => gaussianRationalEmbed v[a]
  let A0 := C0ᴴ*G0*C0
  let h0 := (C0ᴴ*G0) *ᵥ v0
  let a := (Cᴴ*compactTailDecode G*C)⁻¹ *ᵥ ((Cᴴ*compactTailDecode G) *ᵥ vv)
  have hD : 0 < D := compact_height_common_den_pos z
  have hGM : ∀ a b, ‖(G0 a b : ℂ)‖ ≤ (M : ℝ) := by
    intro a b
    exact compact_height_common_cleared_bound z B hz (Sum.inl (a,b))
  have hCM : ∀ a i, ‖(C0 a i : ℂ)‖ ≤ (M : ℝ) := by
    intro a i
    exact compact_height_common_cleared_bound z B hz (Sum.inr (Sum.inl (i.val,a)))
  have hvM : ∀ a, ‖(v0 a : ℂ)‖ ≤ (M : ℝ) := by
    intro a
    exact compact_height_common_cleared_bound z B hz (Sum.inr (Sum.inr a))
  have hG0 : G0.map GaussianInt.toComplex=(D : ℂ) • compactTailDecode G := by
    ext a b
    obtain ⟨hr,hi⟩ := compact_height_common_den_dvd z (Sum.inl (a,b))
    exact compact_height_cleared_embed G[a][b] D hr hi
  have hC0 : C0.map GaussianInt.toComplex=(D : ℂ) • C := by
    ext a i
    obtain ⟨hr,hi⟩ := compact_height_common_den_dvd z (Sum.inr (Sum.inl (i.val,a)))
    exact compact_height_cleared_embed xs[i.val][a] D hr hi
  have hv0 : (fun a => (v0 a : ℂ))=(D : ℂ) • vv := by
    funext a
    obtain ⟨hr,hi⟩ := compact_height_common_den_dvd z (Sum.inr (Sum.inr a))
    exact compact_height_cleared_embed v[a] D hr hi
  have hp := (compact_metric_original_coordinates r c G xs hG).1
  have hInv : IsUnit (Cᴴ*compactTailDecode G*C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hSolve : A0.map GaussianInt.toComplex *ᵥ a=fun i => (h0 i : ℂ) :=
    compact_height_cleared_system _ _ _ D G0 C0 v0 hG0 hC0 hv0 hInv
  have hdet : A0.det ≠ 0 := compact_height_cleared_det_nonzero _ _ D hD G0 C0 hG0 hC0 hInv
  have hNorm := compact_height_cleared_gram_bounds G0 C0 v0 M hGM hCM hvM
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hUL : ((r*r*M^3 : ℕ) : ℝ) ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
  have hAN : ∀ i k, ‖(A0 i k : ℂ)‖ ≤ (L : ℝ) := fun i k => (hNorm.1 i k).trans hUL
  have hhN : ∀ i, ‖(h0 i : ℂ)‖ ≤ (L : ℝ) := fun i => (hNorm.2 i).trans hUL
  have hq : gaussianRationalEmbed (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j]=
      ((v0 j : ℂ)-∑ i, (C0 j i : ℂ)*a i)/(D : ℂ) := by
    have hh := congrArg (fun y : EuclideanSpace ℂ (Fin r) => y j)
      ((compact_metric_original_coordinates r c G xs hG).2.1 v)
    have hact : gaussianRationalEmbed (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j]=
        vv j-(C *ᵥ a) j := by
      dsimp only [a]
      change gaussianRationalEmbed (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j]=
        vv j-((C*(Cᴴ*compactTailDecode G*C)⁻¹*Cᴴ*compactTailDecode G) *ᵥ vv) j at hh
      simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc] using hh
    exact hact.trans (compact_height_cleared_coordinate C vv D hD C0 v0 hC0 hv0 a j)
  have hRaw := compact_height_integer_solution_height A0 h0 (fun i => C0 j i) (v0 j) D L M L hD hL hdet
    hAN (hCM j) (hvM j) hhN a hSolve _ hq
  have hCard : Fintype.card I ≤ c := by
    simpa only [I,Fintype.card_fin] using Fintype.card_subtype_le
      (fun i : Fin c => (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i]=true)
  let s := r+c+2
  have hs : 2 ≤ s := by omega
  have hCount : Fintype.card (CompactMetricHeightInputIndex r c) ≤ s^2 := by
    simp only [CompactMetricHeightInputIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp [s]
    nlinarith
  have hDB : D ≤ B^(2*s^2) :=
    (compact_height_common_den_bound z B hz).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hCount))
  have hMB : M ≤ B^(3*s^2) := by
    calc
      M ≤ B*B*B^(2*s^2) := by dsimp [M]; gcongr
      _ = B^2*B^(2*s^2) := congrArg (fun t : ℕ => t*B^(2*s^2)) (pow_two B).symm
      _ = B^(2+2*s^2) := (pow_add B 2 (2*s^2)).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact hRaw.trans (compact_height_projection_height_cap r c (Fintype.card I) B D M hB hCard hDB hMB)

private theorem compact_height_actual_column_unfold {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (i : Fin c) :
    (compactMetricOrthogonalRun G xs c)[i]=
      compactMetricRemove G (compactMetricOrthogonalRun G
        (compactMetricInputPrefix xs i.val (Nat.le_of_lt i.isLt)) i.val) xs[i] := by
  have hp := compact_metric_original_prefix_get G xs (by omega : i.val+1 ≤ c) (Fin.last i.val)
  have hv : xs.getD i.val (Vector.replicate r 0)=xs[i] := (Array.getElem_eq_getD _).symm
  simpa only [compact_metric_original_prefix_run G xs (by omega : i.val ≤ c) i.val le_rfl,
    compactMetricOrthogonalRun,Fin.getElem_fin,Fin.val_castLE,Fin.val_last,Vector.getElem_push_eq,hv] using hp

theorem compact_metric_column_height {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (B : ℕ)
    (hB : 2 ≤ B) (hG : (compactTailDecode G).PosSemidef)
    (hGB : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hxB : ∀ i : Fin c, ∀ j : Fin r, compactGaussianHeight xs[i][j] ≤ B) (i : Fin c) (j : Fin r) :
    compactGaussianHeight (compactMetricOrthogonalRun G xs c)[i][j] ≤ B^(40*(r+c+2)^3) := by
  let ps := compactMetricInputPrefix xs i.val (Nat.le_of_lt i.isLt)
  have hp (k : Fin i.val) (t : Fin r) : compactGaussianHeight ps[k][t] ≤ B := by
    simpa only [ps,compactMetricInputPrefix,Vector.getElem_ofFn,Fin.getElem_fin,Fin.val_castLE] using
      hxB (k.castLE (Nat.le_of_lt i.isLt)) t
  rw [compact_height_actual_column_unfold G xs i]
  apply (compact_metric_remove_height G ps xs[i] B hB hG hGB hp (hxB i) j).trans
  apply Nat.pow_le_pow_right (by omega)
  gcongr
  exact Nat.le_of_lt i.isLt

private theorem compact_height_height_width (x B P : ℕ) (hx : x ≤ B^P) : x.size ≤ P*B.size+1 := by
  calc
    x.size ≤ (B^P).size := Nat.size_le_size hx
    _ ≤ ((2^B.size)^P).size := Nat.size_le_size (Nat.pow_le_pow_left (Nat.lt_size_self B).le P)
    _ = _ := by rw [← pow_mul,Nat.size_pow]; ring

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

/-- Polynomial bit widths for all actual saved columns and removal outputs, from ordinary rational inputs. -/
theorem compact_metric_coordinate_height : ∀ (r c : ℕ) (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) (B : ℕ),
  2 ≤ B → (compactTailDecode G).PosSemidef →
  (∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B) →
  (∀ i : Fin c, ∀ j : Fin r, compactGaussianHeight xs[i][j] ≤ B) →
  (∀ i : Fin c, ∀ j : Fin r,
    compactGaussianHeight (compactMetricOrthogonalRun G xs c)[i][j] ≤ compactMetricCoordinateHeightCap r c B ∧
    (compactGaussianHeight (compactMetricOrthogonalRun G xs c)[i][j]).size ≤ compactMetricCoordinateBitCap r c B) ∧
  (∀ v : CompactMetricVector r, (∀ j : Fin r, compactGaussianHeight v[j] ≤ B) → ∀ j : Fin r,
    compactGaussianHeight (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j] ≤ compactMetricCoordinateHeightCap r c B ∧
    (compactGaussianHeight (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j]).size ≤ compactMetricCoordinateBitCap r c B) := by
  intro r c G xs B hB hG hGB hxB
  constructor
  · intro i j
    have hh := compact_metric_column_height G xs B hB hG hGB hxB i j
    exact ⟨hh,compact_height_height_width _ B _ hh⟩
  · intro v hvB j
    have hh := compact_metric_remove_height G xs v B hB hG hGB hxB hvB j
    exact ⟨hh,compact_height_height_width _ B _ hh⟩

end QuantumAlgorithmResearch.MultivarNorm

/-! ## Scalar arithmetic height bounds for actual program subexpressions -/

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private theorem compact_height_scalar_two_clear (x y : GaussianRational) (B : ℕ) (hB : 2 ≤ B)
    (hx : compactGaussianHeight x ≤ B) (hy : compactGaussianHeight y ≤ B) :
    ∃ (D : ℕ) (X Y : GaussianInt), 0 < D ∧ D ≤ B^4 ∧
      (X : ℂ)=(D : ℂ)*gaussianRationalEmbed x ∧ (Y : ℂ)=(D : ℂ)*gaussianRationalEmbed y ∧
      ‖(X : ℂ)‖ ≤ (B^6 : ℕ) ∧ ‖(Y : ℂ)‖ ≤ (B^6 : ℕ) := by
  let z : Bool → GaussianRational := fun b => if b then x else y
  have hz (b : Bool) : compactGaussianHeight (z b) ≤ B := by cases b <;> simp [z,hx,hy]
  let D := compactHeightCommonDen z
  let X := compactHeightClearedInteger D x
  let Y := compactHeightClearedInteger D y
  have hd : D ≤ B^4 := by simpa using compact_height_common_den_bound z B hz
  have hCap : 2*B*D ≤ B^6 := by
    calc
      _ ≤ B*B*B^4 := by gcongr
      _ = _ := by
        rw [← pow_two,← pow_add]
  refine ⟨D,X,Y,compact_height_common_den_pos z,hd,?_,?_,?_,?_⟩
  · exact compact_height_cleared_embed x D (compact_height_common_den_dvd z true).1 (compact_height_common_den_dvd z true).2
  · exact compact_height_cleared_embed y D (compact_height_common_den_dvd z false).1 (compact_height_common_den_dvd z false).2
  · exact (compact_height_common_cleared_bound z B hz true).trans (by exact_mod_cast hCap)
  · exact (compact_height_common_cleared_bound z B hz false).trans (by exact_mod_cast hCap)

 theorem compact_gaussian_div_height (x y : GaussianRational) (B : ℕ) (hB : 2 ≤ B)
    (hx : compactGaussianHeight x ≤ B) (hy : compactGaussianHeight y ≤ B) :
    compactGaussianHeight (x/y) ≤ B^12 := by
  by_cases hz : y=0
  · simpa [hz,compactGaussianHeight,compactRationalHeight] using Nat.one_le_pow 12 B (by omega)
  obtain ⟨D,X,Y,hD,_hd,hX,hY,hNX,hNY⟩ := compact_height_scalar_two_clear x y B hB hx hy
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hey : gaussianRationalEmbed y ≠ 0 := by
    intro hh
    apply hz
    apply gaussianRationalEmbed_injective
    simpa using hh
  have hYne : Y ≠ 0 := by
    intro hh
    have he := hY
    rw [hh,map_zero] at he
    exact mul_ne_zero hDC hey he.symm
  have hq : gaussianRationalEmbed (x/y)=(X : ℂ)/(Y : ℂ) := by
    rw [map_div₀,hX,hY]
    field_simp
  have hh := compact_height_gaussian_ratio_height (x/y) X Y hYne hq (B^6) (B^6) hNX hNY
  simpa only [max_self,← pow_add] using hh

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

 theorem compact_gaussian_mul_height (x y : GaussianRational) (B : ℕ) (hB : 2 ≤ B)
    (hx : compactGaussianHeight x ≤ B) (hy : compactGaussianHeight y ≤ B) :
    compactGaussianHeight (x*y) ≤ B^20 := by
  obtain ⟨D,X,Y,hD,hd,hX,hY,hNX,hNY⟩ := compact_height_scalar_two_clear x y B hB hx hy
  let N := X*Y
  let d : GaussianInt := (D : GaussianInt)^2
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdne : d ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hD.ne')
  have hq : gaussianRationalEmbed (x*y)=(N : ℂ)/(d : ℂ) := by
    simp only [N,d,map_mul,map_pow,map_natCast]
    rw [hX,hY]
    apply (eq_div_iff (pow_ne_zero 2 hDC)).mpr
    ring
  have hNC : ‖(N : ℂ)‖ ≤ (B^12 : ℕ) := by
    calc
      _ = ‖(X : ℂ)‖*‖(Y : ℂ)‖ := by simp [N,map_mul]
      _ ≤ ((B^6 : ℕ) : ℝ)*((B^6 : ℕ) : ℝ) := mul_le_mul hNX hNY (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hdC : ‖(d : ℂ)‖ ≤ (B^8 : ℕ) := by
    simp only [d,map_pow,map_natCast,norm_pow,Complex.norm_natCast]
    exact_mod_cast (calc
      D^2 ≤ (B^4)^2 := Nat.pow_le_pow_left hd 2
      _ = B^8 := by rw [← pow_mul])
  apply (compact_height_gaussian_ratio_height (x*y) N d hdne hq (B^12) (B^8) hNC hdC).trans
  apply max_le
  · exact (pow_add B 12 8).symm.le
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)

 theorem compact_gaussian_sum_height {I : Type} [Fintype I] (z : I → GaussianRational) (B : ℕ) (hB : 2 ≤ B)
    (hz : ∀ i, compactGaussianHeight (z i) ≤ B) :
    compactGaussianHeight (∑ i, z i) ≤ B^(6*(Fintype.card I+1)) := by
  let n := Fintype.card I
  let D := compactHeightCommonDen z
  let N : GaussianInt := ∑ i, compactHeightClearedInteger D (z i)
  have hD : 0 < D := compact_height_common_den_pos z
  have hd : D ≤ B^(2*n) := compact_height_common_den_bound z B hz
  have hn : n ≤ B^n := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hB n)
  have hsmall : 2*B*D ≤ B^(2*n+2) := by
    calc
      _ ≤ B*B*B^(2*n) := by gcongr
      _ = B^2*B^(2*n) := congrArg (fun t : ℕ => t*B^(2*n)) (pow_two B).symm
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hi (i : I) : ‖(compactHeightClearedInteger D (z i) : ℂ)‖ ≤ (B^(2*n+2) : ℕ) :=
    (compact_height_common_cleared_bound z B hz i).trans (by exact_mod_cast hsmall)
  have hNC : ‖(N : ℂ)‖ ≤ (B^(3*n+2) : ℕ) := by
    simp only [N,map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : I, ((B^(2*n+2) : ℕ) : ℝ) := Finset.sum_le_sum (fun i _ => hi i)
      _ = ((n*B^(2*n+2) : ℕ) : ℝ) := by simp [n]
      _ ≤ ((B^(3*n+2) : ℕ) : ℝ) := by
        exact_mod_cast (calc
          n*B^(2*n+2) ≤ B^n*B^(2*n+2) := Nat.mul_le_mul_right _ hn
          _ = B^(3*n+2) := by rw [← pow_add]; congr 1; omega)
  have hq : gaussianRationalEmbed (∑ i, z i)=(N : ℂ)/((D : GaussianInt) : ℂ) := by
    simp only [N,map_sum,map_natCast]
    have he (i : I) : (compactHeightClearedInteger D (z i) : ℂ)=(D : ℂ)*gaussianRationalEmbed (z i) :=
      compact_height_cleared_embed _ _ (compact_height_common_den_dvd z i).1 (compact_height_common_den_dvd z i).2
    simp_rw [he]
    rw [← Finset.mul_sum]
    exact (mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne')).symm
  have hdC : ‖((D : GaussianInt) : ℂ)‖ ≤ (B^(2*n) : ℕ) := by
    simp only [map_natCast,Complex.norm_natCast]
    exact_mod_cast hd
  apply (compact_height_gaussian_ratio_height (∑ i, z i) N (D : GaussianInt)
    (by exact_mod_cast hD.ne') hq (B^(3*n+2)) (B^(2*n)) hNC hdC).trans
  apply max_le
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

 theorem compact_gaussian_star_height (z : GaussianRational) : compactGaussianHeight (star z)=compactGaussianHeight z := by
  simp [compactGaussianHeight,compactRationalHeight,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

theorem compact_gaussian_base_le_pow (B n : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ n) : B ≤ B^n := by
  calc
    B = B^1 := (pow_one B).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hn

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

theorem compact_gaussian_zero_height : compactGaussianHeight (0 : GaussianRational)=1 := by
  decide +kernel

theorem compact_gaussian_neg_height (z : GaussianRational) : compactGaussianHeight (-z)=compactGaussianHeight z := by
  simp [compactGaussianHeight,compactRationalHeight]

theorem compact_gaussian_finset_sum_height {I : Type} [Fintype I] [DecidableEq I]
    (z : I → GaussianRational) (S : Finset I) (B : ℕ) (hB : 2 ≤ B)
    (hz : ∀ i, compactGaussianHeight (z i) ≤ B) :
    compactGaussianHeight (∑ i ∈ S, z i) ≤ B^(6*(Fintype.card I+1)) := by
  have hh := compact_gaussian_sum_height (fun i => if i ∈ S then z i else 0) B hB (by
    intro i
    split_ifs
    · exact hz i
    · rw [compact_gaussian_zero_height]; omega)
  simpa using hh

theorem compact_gaussian_sub_height (x y : GaussianRational) (B : ℕ) (hB : 2 ≤ B)
    (hx : compactGaussianHeight x ≤ B) (hy : compactGaussianHeight y ≤ B) :
    compactGaussianHeight (x-y) ≤ B^18 := by
  have hh := compact_gaussian_sum_height (fun b : Bool => if b then x else -y) B hB (by
    intro b; cases b
    · simpa [compact_gaussian_neg_height] using hy
    · simpa using hx)
  simpa [Fintype.sum_bool,sub_eq_add_neg,add_comm] using hh

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
/-- A height bounded by B^P has at most P times the input width plus one bits. -/
theorem compact_gaussian_height_width (x B P : ℕ) (hx : x ≤ B^P) : x.size ≤ P*B.size+1 :=
  compact_height_height_width x B P hx
end QuantumAlgorithmResearch.MultivarNorm

/-! ## Common integral scaling and reduced Gaussian quotients -/

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_gaussian_common_integer_scale {I : Type} [Fintype I] (z : I → GaussianRational)
    (B : ℕ) (hB : 2 ≤ B) (hz : ∀ i, compactGaussianHeight (z i) ≤ B) :
    ∃ (d : ℕ) (w : I → GaussianInt), 0 < d ∧ d ≤ B^(2*Fintype.card I) ∧
      ∀ i, (w i : ℂ)=(d : ℂ)*gaussianRationalEmbed (z i) ∧
        ‖(w i : ℂ)‖ ≤ ((B^(2*Fintype.card I+2) : ℕ) : ℝ) := by
  let d := compactHeightCommonDen z
  let w := fun i => compactHeightClearedInteger d (z i)
  have hd := compact_height_common_den_bound z B hz
  have hm : 2*B*d ≤ B^(2*Fintype.card I+2) := by
    calc
      _ ≤ B*B*B^(2*Fintype.card I) := by gcongr
      _ = _ := by rw [← pow_two,← pow_add]; congr 1; omega
  refine ⟨d,w,compact_height_common_den_pos z,hd,?_⟩
  intro i
  exact ⟨compact_height_cleared_embed _ _ (compact_height_common_den_dvd z i).1 (compact_height_common_den_dvd z i).2,
    (compact_height_common_cleared_bound z B hz i).trans (by exact_mod_cast hm)⟩

theorem compact_gaussian_integer_ratio_height (q : GaussianRational) (a b : GaussianInt) (hb : b ≠ 0)
    (hq : gaussianRationalEmbed q=(a : ℂ)/(b : ℂ)) (N D : ℕ)
    (ha : ‖(a : ℂ)‖ ≤ (N : ℝ)) (hd : ‖(b : ℂ)‖ ≤ (D : ℝ)) :
    compactGaussianHeight q ≤ max (N*D) (D*D) :=
  compact_height_gaussian_ratio_height q a b hb hq N D ha hd

end QuantumAlgorithmResearch.MultivarNorm
