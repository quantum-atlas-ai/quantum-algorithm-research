module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SplitPairDomination
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.MatrixUnitFactors

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! # R79.1 一般站组（site-flip group）：孪生合并与单元逐项公式

R78 分裂配对组定理（k=2，任意矩阵）的第一层推广组件：任意 k 个矩阵单元对
的站组（对角 Gibbs 态 `ρ = gibbsDiag λ β`）的孪生合并恒等式与单元 Gram
坐标公式。完整支配定理的组装（逐坐标对 2×2 块 + sech 不等式）见后续节。

数值基础：`experiments/res_general_diag_lambda_min.txt`（任意对角 λ 的
0 违背 + 块分解对照 2.1e−16）。 -/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open QuantumAlgorithm

open Matrix
open scoped MatrixOrder ComplexOrder

section SiteFlip

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-! ### R79.1.1 定义 -/

/-- 站组频率表：M 部 `@ −ν_a`，N 部 `@ +ν_a`。 -/
def siteFlipNu (ν : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun a => -ν a) ν

/-- 站组族：M 部 `E_{s_a,t_a}`，N 部 `E_{t_a,s_a}`。 -/
def siteFlipFam (sT tT : ι → Fin D) : ι ⊕ ι → Operator D :=
  Sum.elim (fun a => matUnit (sT a) (tT a) 1) (fun a => matUnit (tT a) (sT a) 1)

/-- 孪生系数：M 部 `+i`，N 部 `−i`（Y 型 proposal）。 -/
def siteFlipCoef : ι ⊕ ι → ℂ := Sum.elim (fun _ => Complex.I) (fun _ => -Complex.I)

/-- 站组的 ±i 旋转孪生。 -/
def siteFlipTwinFam (sT tT : ι → Fin D) : ι ⊕ ι → Operator D :=
  fun x => siteFlipCoef x • siteFlipFam sT tT x

/-- 站组 CKG 源权重。 -/
noncomputable def siteFlipW (β : ℝ) (ν : ι → ℝ) : ι ⊕ ι → ι ⊕ ι → ℝ :=
  fun x y => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (siteFlipNu ν x) (siteFlipNu ν y)

/-! ### R79.1.2 孪生合并（一般核） -/

/-- **孪生合并引理**：任意核 `k` 的组+孪生加权和 = 系数 `(1 + conj c_x·c_y)`
版本（对 `siteFlipCoef`，同部给 2、异部给 0）。 -/
theorem twin_combined (w k : ι ⊕ ι → ι ⊕ ι → ℝ) (ρ : Operator D)
    (A : ι ⊕ ι → Operator D) (O : Operator D) :
    (∑ x, ∑ y, ((w x y * k x y : ℝ) : ℂ)
          * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O)
      + ∑ x, ∑ y, ((w x y * k x y : ℝ) : ℂ)
          * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (siteFlipCoef x • A x) O)
              (parentFactor ρ (siteFlipCoef y • A y) O))
    = ∑ x, ∑ y, ((w x y * k x y : ℝ) : ℂ) * (1 + star (siteFlipCoef x) * siteFlipCoef y)
        * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O) := by
  have key : ∀ x y : ι ⊕ ι,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (siteFlipCoef x • A x) O)
          (parentFactor ρ (siteFlipCoef y • A y) O)
        = star (siteFlipCoef x) * siteFlipCoef y
          * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O) := by
    intro x y
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right,
      ← mul_assoc]
  simp only [key]
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun x _ => (Finset.sum_add_distrib
      (f := fun y : ι ⊕ ι => ((w x y * k x y : ℝ) : ℂ)
        * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O))
      (g := fun y : ι ⊕ ι => ((w x y * k x y : ℝ) : ℂ)
        * (star (siteFlipCoef x) * siteFlipCoef y
          * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O)))).symm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype ι] in
/-- `siteFlipCoef` 的同部系数值：M–M 与 N–N 给 2。 -/
theorem one_add_coef_inl (a b : ι) :
    (1 : ℂ) + star (siteFlipCoef (Sum.inl a)) * siteFlipCoef (Sum.inl b) = 2 := by
  simp only [siteFlipCoef, Sum.elim_inl]
  norm_num

omit [Fintype ι] in
theorem one_add_coef_inr (a b : ι) :
    (1 : ℂ) + star (siteFlipCoef (Sum.inr a)) * siteFlipCoef (Sum.inr b) = 2 := by
  simp only [siteFlipCoef, Sum.elim_inr]
  norm_num

omit [Fintype ι] in
/-- 异部系数值：M–N 与 N–M 给 0。 -/
theorem one_add_coef_cross_l (a b : ι) :
    (1 : ℂ) + star (siteFlipCoef (Sum.inl a)) * siteFlipCoef (Sum.inr b) = 0 := by
  simp only [siteFlipCoef, Sum.elim_inl, Sum.elim_inr]
  norm_num

omit [Fintype ι] in
theorem one_add_coef_cross_r (a b : ι) :
    (1 : ℂ) + star (siteFlipCoef (Sum.inr a)) * siteFlipCoef (Sum.inl b) = 0 := by
  simp only [siteFlipCoef, Sum.elim_inl, Sum.elim_inr]
  norm_num

end SiteFlip

/-! ### R79.1.3 单元逐项公式（对角 Gibbs 态） -/

section UnitEntries

variable {D : ℕ}

/-- **单元跨 Gram（i≠k、j≠l）**：两项坐标双线性（term-2 在 (i,l) 位、
term-3 在 (k,j) 位；与 R73 锁定的块对角结构一致）。 -/
theorem hsInner_unitUnit (lam : Fin D → ℝ) (β : ℝ) (i j k l : Fin D)
    (hik : i ≠ k) (hjl : j ≠ l) (O : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit k l (1 : ℂ)) O)
      = -(((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ) : ℂ)
            * ((Real.exp (β * (lam k - lam l) / 4) : ℝ) : ℂ)) * star (O j l) * O i k
        - (((Real.exp (β * (lam i - lam j) / 4) : ℝ) : ℂ)
            * ((Real.exp (-(β * (lam k - lam l)) / 4) : ℝ) : ℂ)) * star (O k i) * O l j := by
  classical
  set c1 : ℂ := ((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ) : ℂ) with hc1def
  set c2 : ℂ := ((Real.exp (β * (lam i - lam j) / 4) : ℝ) : ℂ) with hc2def
  set d1 : ℂ := ((Real.exp (-(β * (lam k - lam l)) / 4) : ℝ) : ℂ) with hd1def
  set d2 : ℂ := ((Real.exp (β * (lam k - lam l) / 4) : ℝ) : ℂ) with hd2def
  have hstar_exp : ∀ x : ℝ, star ((Real.exp x : ℝ) : ℂ) = ((Real.exp x : ℝ) : ℂ) :=
    fun x => by
      rw [Complex.ofReal_exp, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
  have hc1r : star c1 = c1 := by rw [hc1def]; exact hstar_exp _
  have hc2r : star c2 = c2 := by rw [hc2def]; exact hstar_exp _
  have hd1r : star d1 = d1 := by rw [hd1def]; exact hstar_exp _
  have hd2r : star d2 = d2 := by rw [hd2def]; exact hstar_exp _
  clear_value c1 c2 d1 d2
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]
  have hterm : ∀ m n : Fin D,
      star ((parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O) m n)
          * ((parentFactor (gibbsDiag lam β) (matUnit k l (1 : ℂ)) O) m n)
        = (if m = i ∧ n = l then -(c1 * d2) * star (O j l) * O i k else 0)
          + (if m = k ∧ n = j then -(c2 * d1) * star (O k i) * O l j else 0) := by
    intro m n
    rw [Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry lam β i j O m n,
      Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry lam β k l O m n,
      ← hc1def, ← hc2def, ← hd1def, ← hd2def]
    by_cases h1 : m = i <;> by_cases h2 : n = j <;> by_cases h3 : m = k
      <;> by_cases h4 : n = l <;>
      first
      | exact absurd (h1.trans h3.symm) hik
      | exact absurd (h2.trans h4.symm) hjl
      | · simp only [h1, h2, h3, h4, hik, hjl, Ne.symm hik, Ne.symm hjl, if_true,
            if_false, and_true, and_false, star_zero, star_mul,
            star_neg, hc1r, hc2r,
            zero_sub, zero_mul, mul_zero, sub_zero, neg_mul, mul_neg, neg_zero]
          ring
  rw [Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => hterm m n]
  have hcol1 : ∀ (A : ℂ) (p q : Fin D),
      ∑ x, ∑ y, (if x = p then if y = q then A else 0 else 0) = A := by
    intro A p q
    have h0 : ∀ b ∈ (Finset.univ : Finset (Fin D)), b ≠ p →
        (∑ y, if b = p then if y = q then A else 0 else 0) = 0 := by
      intro b _ hb
      refine Finset.sum_eq_zero (fun y _ => ?_)
      simp [hb]
    have h1 : p ∉ (Finset.univ : Finset (Fin D)) →
        (∑ y, if p = p then if y = q then A else 0 else 0) = 0 := by
      intro hb
      exact absurd (Finset.mem_univ p) hb
    have h2 := Finset.sum_eq_single p h0 h1
    exact h2.trans (by simp)
  have hd1 : (∑ x : Fin D, ∑ y : Fin D, ((if x = i then if y = l then
            -(c1 * d2) * star (O j l) * O i k else 0 else 0) +
          (if x = k then if y = j then -(c2 * d1) * star (O k i) * O l j else 0 else 0)))
      = ((∑ x : Fin D, ∑ y : Fin D, (if x = i then if y = l then
            -(c1 * d2) * star (O j l) * O i k else 0 else 0)) +
        (∑ x : Fin D, ∑ y : Fin D, (if x = k then if y = j then
          -(c2 * d1) * star (O k i) * O l j else 0 else 0))) := by
    simp [Finset.sum_add_distrib]
  simp only [ite_and]
  rw [hd1, hcol1 _ i l, hcol1 _ k j]
  ring

theorem unit_diag_lower (lam : Fin D → ℝ) (β : ℝ) (i j : Fin D) (O : Operator D) :
    (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2
        * ∑ n ∈ Finset.univ.erase j, Complex.normSq (O j n)
      + (Real.exp (β * (lam i - lam j) / 4)) ^ 2
        * ∑ m ∈ Finset.univ.erase i, Complex.normSq (O m i)
    ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)).re := by
  classical
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
  set c1 : ℂ := ((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ) : ℂ) with hc1
  set c2 : ℂ := ((Real.exp (β * (lam i - lam j) / 4) : ℝ) : ℂ) with hc2
  have hc1sq : Complex.normSq c1 = (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2 := by
    rw [hc1, Complex.normSq_ofReal]; ring
  have hc2sq : Complex.normSq c2 = (Real.exp (β * (lam i - lam j) / 4)) ^ 2 := by
    rw [hc2, Complex.normSq_ofReal]; ring
  have hnn : ∀ z : ℂ, 0 ≤ Complex.normSq z := by
    intro z
    have hz : Complex.normSq z = z.re * z.re + z.im * z.im := rfl
    rw [hz]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hpt : ∀ m n : Fin D,
      (if m = i ∧ n ≠ j then (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2
          * Complex.normSq (O j n) else 0)
        + (if m ≠ i ∧ n = j then (Real.exp (β * (lam i - lam j) / 4)) ^ 2
          * Complex.normSq (O m i) else 0)
      ≤ Complex.normSq ((parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O) m n) := by
    intro m n
    rw [Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry lam β i j O m n, ← hc1, ← hc2]
    by_cases h1 : m = i <;> by_cases h2 : n = j <;>
      split_ifs <;>
      simp_all [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_zero,
        sub_zero, zero_sub]
  -- 点态下界求和
  have hsum : (∑ m : Fin D, ∑ n : Fin D, ((if m = i ∧ n ≠ j then
          (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2 * Complex.normSq (O j n) else 0)
        + (if m ≠ i ∧ n = j then
          (Real.exp (β * (lam i - lam j) / 4)) ^ 2 * Complex.normSq (O m i) else 0)))
    ≤ (∑ m : Fin D, ∑ n : Fin D,
        Complex.normSq ((parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O) m n)) :=
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hpt m n
  -- 塌缩引理
  have hcol1 : ∀ (g : Fin D → ℝ) (p q : Fin D),
      ∑ m, ∑ n, (if m = p ∧ n ≠ q then g n else 0) = ∑ n ∈ Finset.univ.erase q, g n := by
    intro g p q
    have inner : ∀ n : Fin D,
        ∑ m, (if m = p ∧ n ≠ q then g n else 0) = (if n ≠ q then g n else 0) := by
      intro n
      rcases eq_or_ne n q with hn | hn
      · subst hn
        simp
      · simp [hn]
    have hf : (fun n => if n ≠ q then g n else 0) q = 0 := by simp
    rw [Finset.sum_comm, Finset.sum_congr rfl fun n _ => inner n,
      ← Finset.sum_erase (s := Finset.univ) (f := fun n => if n ≠ q then g n else 0) hf]
    exact Finset.sum_congr rfl fun n hnmem => by
      by_cases hn : n = q <;> simp_all
  have hcol2 : ∀ (g : Fin D → ℝ) (p q : Fin D),
      ∑ m, ∑ n, (if m ≠ p ∧ n = q then g m else 0) = ∑ m ∈ Finset.univ.erase p, g m := by
    intro g p q
    have inner : ∀ m : Fin D,
        ∑ n, (if m ≠ p ∧ n = q then g m else 0) = (if m ≠ p then g m else 0) := by
      intro m
      rcases eq_or_ne m p with hm | hm
      · subst hm
        simp
      · simp [hm]
    have hf : (fun m => if m ≠ p then g m else 0) p = 0 := by simp
    rw [Finset.sum_congr rfl fun m _ => inner m,
      ← Finset.sum_erase (s := Finset.univ) (f := fun m => if m ≠ p then g m else 0) hf]
    exact Finset.sum_congr rfl fun m hmmem => by
      by_cases hm : m = p <;> simp_all
  -- 组装
  have hsplit : (∑ m, ∑ n, ((if m = i ∧ n ≠ j then
          (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2 * Complex.normSq (O j n) else 0)
        + (if m ≠ i ∧ n = j then
          (Real.exp (β * (lam i - lam j) / 4)) ^ 2 * Complex.normSq (O m i) else 0)))
      = (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2
          * ∑ n ∈ Finset.univ.erase j, Complex.normSq (O j n)
        + (Real.exp (β * (lam i - lam j) / 4)) ^ 2
          * ∑ m ∈ Finset.univ.erase i, Complex.normSq (O m i) := by
    simp only [Finset.sum_add_distrib]
    rw [hcol1 _ i j, hcol2 _ i j, Finset.mul_sum, Finset.mul_sum]
  rw [← hsplit]
  exact hsum

end UnitEntries

private theorem re_sq_le_normSq (z : ℂ) : z.re * z.re ≤ Complex.normSq z := by
  have h : Complex.normSq z = z.re * z.re + z.im * z.im := rfl
  rw [h]
  linarith [sq_nonneg z.im]

theorem re_conj_mul_le_sqrt (x y : ℂ) :
    (star x * y).re ≤ Real.sqrt (Complex.normSq x * Complex.normSq y) := by
  have h1 : (star x * y).re * (star x * y).re ≤ Complex.normSq (star x * y) :=
    re_sq_le_normSq _
  have hstarN : Complex.normSq (star x) = Complex.normSq x := by
    rw [Complex.star_def]
    exact Complex.normSq_conj x
  rw [Complex.normSq_mul, hstarN] at h1
  rcases le_or_gt 0 (star x * y).re with h | h
  · have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul_self_eq_abs, abs_of_nonneg h] at h2
    exact h2
  · exact le_trans (le_of_lt h) (Real.sqrt_nonneg _)

theorem two_mul_K_re_le {K X Y : ℝ} (x y : ℂ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hK0 : 0 ≤ K) (hK : K ≤ Real.sqrt (X * Y)) :
    2 * K * (star x * y).re ≤ X * Complex.normSq x + Y * Complex.normSq y := by
  have hnn : ∀ z : ℂ, 0 ≤ Complex.normSq z := by
    intro z
    have hz : Complex.normSq z = z.re * z.re + z.im * z.im := rfl
    rw [hz]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hnnx : 0 ≤ Complex.normSq x := hnn x
  have hnny : 0 ≤ Complex.normSq y := hnn y
  have h3 : Real.sqrt (X * Y) = Real.sqrt X * Real.sqrt Y := Real.sqrt_mul hX Y
  have h4 : Real.sqrt (Complex.normSq x * Complex.normSq y)
      = Real.sqrt (Complex.normSq x) * Real.sqrt (Complex.normSq y) :=
    Real.sqrt_mul hnnx _
  have h1 : 2 * K * (star x * y).re
      ≤ 2 * K * Real.sqrt (Complex.normSq x * Complex.normSq y) := by
    exact mul_le_mul_of_nonneg_left (re_conj_mul_le_sqrt x y) (by linarith)
  have h2 : 2 * K * Real.sqrt (Complex.normSq x * Complex.normSq y)
      ≤ 2 * (Real.sqrt X * Real.sqrt Y) * (Real.sqrt (Complex.normSq x)
          * Real.sqrt (Complex.normSq y)) := by
    rw [← h3, ← h4]
    exact mul_le_mul_of_nonneg_right (by linarith : 2 * K ≤ 2 * Real.sqrt (X * Y))
      (Real.sqrt_nonneg _)
  have h6 : (Real.sqrt X * Real.sqrt (Complex.normSq x))
        * (Real.sqrt Y * Real.sqrt (Complex.normSq y))
      = Real.sqrt (X * Y) * Real.sqrt (Complex.normSq x * Complex.normSq y) := by
    rw [h3, h4]
    ring
  have h5 : 0 ≤ X * Complex.normSq x + Y * Complex.normSq y
        - 2 * ((Real.sqrt X * Real.sqrt (Complex.normSq x))
            * (Real.sqrt Y * Real.sqrt (Complex.normSq y))) := by
    have e1 := Real.sq_sqrt hX
    have e2 := Real.sq_sqrt hY
    have e3 := Real.sq_sqrt hnnx
    have e4 := Real.sq_sqrt hnny
    have := sq_nonneg (Real.sqrt X * Real.sqrt (Complex.normSq x)
      - Real.sqrt Y * Real.sqrt (Complex.normSq y))
    nlinarith
  rw [h6] at h5
  linarith

/-! ### R79.2.2 单元联动 re 公式（一般 k 的核心坐标结构） -/

section PairRe

variable {D : ℕ}

/-- **联动公式（re 版）**：同一站组内两个不同 config 对 (a,b) 的同型跨频
Gram 之和只触及专属坐标对：`reG^N + reG^M = −(p q' + q p')·(u + v)`。 -/
theorem hsInner_unitUnit_pair_re (lam : Fin D → ℝ) (β : ℝ)
    (i j k l : Fin D) (hik : i ≠ k) (hjl : j ≠ l) (O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit k l (1 : ℂ)) O)).re
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit j i (1 : ℂ)) O)
          (parentFactor (gibbsDiag lam β) (matUnit l k (1 : ℂ)) O)).re
    = -(((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ)
            * (Real.exp (β * (lam k - lam l) / 4) : ℝ)
          + (Real.exp (β * (lam i - lam j) / 4) : ℝ)
            * (Real.exp (-(β * (lam k - lam l)) / 4) : ℝ)))
        * ((star (O j l) * O i k).re + (star (O k i) * O l j).re) := by
  classical
  have h1 := hsInner_unitUnit lam β i j k l hik hjl O
  have h2 := hsInner_unitUnit lam β j i l k hjl hik O
  -- 系数与坐标的 re 提取
  have hre : ∀ (r : ℝ) (z : ℂ), (((Real.exp r : ℝ) : ℂ) * z).re
      = Real.exp r * z.re := by
    intro r z
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- 交换项恒等：star(star x * y) = star y * x；re 对 star 不变
  have hstar : ∀ x y : ℂ, (star (star x * y)).re = (star x * y).re := by
    intro x y
    rw [show star (star x * y) = star y * x from by rw [star_mul, star_star]]
    have hsy : (star y).re = y.re := by rw [Complex.star_def]; simp
    have hsy2 : (star y).im = -y.im := by rw [Complex.star_def]; simp
    have hsx : (star x).re = x.re := by rw [Complex.star_def]; simp
    have hsx2 : (star x).im = -x.im := by rw [Complex.star_def]; simp
    simp only [Complex.mul_re, hsy, hsy2, hsx, hsx2, neg_mul]
    ring
  have hw : ∀ (r x y : ℂ), r.im = 0 → (r * x * y).re = r.re * (x * y).re := by
    intro r x y hry
    have e1 : (r * x).re = r.re * x.re := by
      rw [Complex.mul_re, hry, zero_mul, sub_zero]
    have e2 : (r * x).im = r.re * x.im := by
      rw [Complex.mul_im, hry, zero_mul, add_zero]
    have e3 : (x * y).re = x.re * y.re - x.im * y.im := Complex.mul_re x y
    rw [Complex.mul_re, e1, e2, e3]
    ring
  have hii : ∀ a b : ℝ, (((a : ℝ) : ℂ) * ((b : ℝ) : ℂ)).im = 0 := by
    intro a b
    norm_num [Complex.mul_im, Complex.ofReal_im]
  have hii' : ∀ a b : ℝ, (-(((a : ℝ) : ℂ) * ((b : ℝ) : ℂ))).im = 0 := by
    intro a b
    have h0 := hii a b
    rw [Complex.neg_im, h0, neg_zero]
  have hrr : ∀ a b : ℝ, (((a : ℝ) : ℂ) * ((b : ℝ) : ℂ)).re = a * b := by
    intro a b
    norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hrr' : ∀ a b : ℝ, (-(((a : ℝ) : ℂ) * ((b : ℝ) : ℂ))).re = -(a * b) := by
    intro a b
    rw [Complex.neg_re, hrr]
  rw [h1, h2, Complex.sub_re, Complex.sub_re]
  rw [hw _ _ _ (hii' _ _), hw _ _ _ (hii _ _), hw _ _ _ (hii' _ _), hw _ _ _ (hii _ _),
    hrr' _ _, hrr _ _, hrr' _ _, hrr _ _]
  -- star 对称：star(O ik)·O jl 的 re = star(O jl)·O ik 的 re 等
  have hsym : ∀ u v : ℂ, (star v * u).re = (star u * v).re := by
    intro u v
    have hsv : (star v).re = v.re := by rw [Complex.star_def]; simp
    have hsv2 : (star v).im = -v.im := by rw [Complex.star_def]; simp
    have hsu : (star u).re = u.re := by rw [Complex.star_def]; simp
    have hsu2 : (star u).im = -u.im := by rw [Complex.star_def]; simp
    simp only [Complex.mul_re, hsv, hsv2, hsu, hsu2, neg_mul]
    ring
  have hA : (star (O i k) * O j l).re = (star (O j l) * O i k).re := hsym _ _
  have hB : (star (O l j) * O k i).re = (star (O k i) * O l j).re := hsym _ _
  rw [hA, hB]
  ring
end PairRe

set_option maxHeartbeats 800000

/-- **K-界引理（R79.3 核心）**：跨频系数
`K = S_ab·(3−4h_ab)·(p_aq_b + q_ap_b)` 满足 `K² ≤ X·Y`，其中
`X = p_a²S_aa + p_b²S_bb`、`Y = q_a²S_aa + q_b²S_bb`。证明：
`X·Y − K² = (S_aa−S_bb)² + 4S_aaS_bb[cosh²τ − e^{−2τ²}(3coshτ−2)²]`，
第二括号 ≥ 0 由 R67 sech 不等式。 -/
theorem siteFlip_K_sq_le (β νa νb : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νb * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb))
        * ((Real.exp (-(β * νa / 4)) * Real.exp (β * νb / 4)
            + Real.exp (β * νa / 4) * Real.exp (-(β * νb / 4))))) ^ 2
    ≤ (Real.exp (-(β * νa / 4)) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa
        + Real.exp (-(β * νb / 4)) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb)
      * (Real.exp (β * νa / 4) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa
        + Real.exp (β * νb / 4) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb) := by
  classical
  set τ : ℝ := β * (νa - νb) / 4 with hτ
  set pa : ℝ := Real.exp (-(β * νa / 4)) with hpa
  set qa : ℝ := Real.exp (β * νa / 4) with hqa
  set pb : ℝ := Real.exp (-(β * νb / 4)) with hpb
  set qb : ℝ := Real.exp (β * νb / 4) with hqb
  set Saa : ℝ := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa with hSaa
  set Sbb : ℝ := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb with hSbb
  set Sab : ℝ := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νb with hSab
  have hpaqa : pa * qa = 1 := by
    rw [hpa, hqa, ← Real.exp_add, show -(β * νa / 4) + β * νa / 4 = 0 from by ring]
    simp
  have hpbqb : pb * qb = 1 := by
    rw [hpb, hqb, ← Real.exp_add, show -(β * νb / 4) + β * νb / 4 = 0 from by ring]
    simp
  have hpq : pa * qb + qa * pb = 2 * Real.cosh τ := by
    have e1 : pa * qb = Real.exp (-τ) := by
      rw [hpa, hqb, ← Real.exp_add]
      congr 1
      rw [hτ]
      ring
    have e2 : qa * pb = Real.exp τ := by
      rw [hqa, hpb, ← Real.exp_add]
      congr 1
      rw [hτ]
      ring
    rw [e1, e2, Real.cosh_eq]
    field_simp
    ring
  have hh : 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb) = 2 / Real.cosh τ := by
    rw [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel, hτ]
    field_simp
    norm_num
  have hsq := ckgSourceWeight_sq_ratio β νa νb
  have hτexp : (β ^ 2 / 8) * (νa - νb) ^ 2 = 2 * τ ^ 2 := by
    rw [hτ]; ring
  rw [hτexp] at hsq
  have hSabpos : 0 < Sab := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νa νb
  have hSaapos : 0 < Saa := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νa νa
  have hSbbpos : 0 < Sbb := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νb νb
  have hcoshpos : 0 < Real.cosh τ := by positivity
  have hsech : Real.exp (-τ ^ 2) * (3 - 2 / Real.cosh τ) ≤ 1 := by
    have h0 := sigma_three_two_sech_le_one (τ := |τ|) (abs_nonneg τ)
    rw [sq_abs, Real.cosh_abs] at h0
    exact h0
  have hinv : Real.exp (2 * τ ^ 2) * Real.exp (-2 * τ ^ 2) = 1 := by
    rw [← Real.exp_add, show (2 : ℝ) * τ ^ 2 + -2 * τ ^ 2 = 0 from by ring]
    simp
  have hSab2 : Sab * Sab = Saa * Sbb * Real.exp (-2 * τ ^ 2) := by
    linear_combination Real.exp (-2 * τ ^ 2) * hsq - Sab * Sab * hinv
  have e1 : pa ^ 2 * qa ^ 2 = 1 := by
    have h := hpaqa
    nlinarith [sq_nonneg (pa - qa)]
  have e2 : pb ^ 2 * qb ^ 2 = 1 := by
    have h := hpbqb
    nlinarith [sq_nonneg (pb - qb)]
  have e3 : pa ^ 2 * qb ^ 2 + qa ^ 2 * pb ^ 2 = 2 * Real.cosh (2 * τ) := by
    have ea : pa * qb = Real.exp (-τ) := by
      rw [hpa, hqb, ← Real.exp_add]; congr 1; rw [hτ]; ring
    have eb : qa * pb = Real.exp τ := by
      rw [hqa, hpb, ← Real.exp_add]; congr 1; rw [hτ]; ring
    have ea2 : pa ^ 2 * qb ^ 2 = Real.exp (-τ) * Real.exp (-τ) := by
      have h : pa * qb * (pa * qb) = Real.exp (-τ) * Real.exp (-τ) :=
        congrArg (fun x => x * x) ea
      calc pa ^ 2 * qb ^ 2 = pa * qb * (pa * qb) := by simp only [sq]; ring
        _ = Real.exp (-τ) * Real.exp (-τ) := h
    have eb2 : qa ^ 2 * pb ^ 2 = Real.exp τ * Real.exp τ := by
      have h : qa * pb * (qa * pb) = Real.exp τ * Real.exp τ :=
        congrArg (fun x => x * x) eb
      calc qa ^ 2 * pb ^ 2 = qa * pb * (qa * pb) := by simp only [sq]; ring
        _ = Real.exp τ * Real.exp τ := h
    have he1 : Real.exp (-τ) * Real.exp (-τ) = Real.exp (-τ * 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp τ * Real.exp τ = Real.exp (τ * 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ea2, eb2, Real.cosh_eq]
    rw [show (2:ℝ) * ((Real.exp (2 * τ) + Real.exp (-(2 * τ))) / 2)
        = Real.exp (2 * τ) + Real.exp (-(2 * τ)) from by ring]
    rw [he1, he2]
    ring
  have hbracket : Real.cosh τ * Real.cosh τ
      - Real.exp (-2 * τ ^ 2) * (3 * Real.cosh τ - 2) ^ 2 ≥ 0 := by
    have h2 : 0 ≤ 3 * Real.cosh τ - 2 := by
      have h1c := Real.one_le_cosh |τ|
      rw [Real.cosh_abs] at h1c
      linarith
    have h3 : Real.exp (-τ ^ 2) * (3 * Real.cosh τ - 2) ≤ Real.cosh τ := by
      have hc : Real.cosh τ ≠ 0 := by positivity
      have key : Real.exp (-τ ^ 2) * (3 - 2 / Real.cosh τ) * Real.cosh τ
          = Real.exp (-τ ^ 2) * (3 * Real.cosh τ - 2) := by
        field_simp
      calc Real.exp (-τ ^ 2) * (3 * Real.cosh τ - 2)
          = Real.exp (-τ ^ 2) * (3 - 2 / Real.cosh τ) * Real.cosh τ := key.symm
        _ ≤ 1 * Real.cosh τ := mul_le_mul_of_nonneg_right hsech hcoshpos.le
        _ = Real.cosh τ := one_mul _
    have h4 : 0 ≤ Real.exp (-τ ^ 2) := by positivity
    have hsqe : Real.exp (-2 * τ ^ 2) = Real.exp (-τ ^ 2) * Real.exp (-τ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsqe]
    have hnn : 0 ≤ Real.exp (-τ ^ 2) * (3 * Real.cosh τ - 2) := mul_nonneg h4 h2
    nlinarith [h3, hnn, hcoshpos.le,
      sq_nonneg (Real.cosh τ - Real.exp (-τ ^ 2) * (3 * Real.cosh τ - 2))]
  have hK : Sab * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb))
        * (pa * qb + qa * pb) = 2 * Sab * (3 * Real.cosh τ - 2) := by
    rw [hh, hpq]
    field_simp
  have hd : (pa ^ 2 * Saa + pb ^ 2 * Sbb) * (qa ^ 2 * Saa + qb ^ 2 * Sbb)
        - (2 * Sab * (3 * Real.cosh τ - 2)) ^ 2
      = (Saa - Sbb) ^ 2 + 4 * Saa * Sbb
          * (Real.cosh τ * Real.cosh τ
            - Real.exp (-2 * τ ^ 2) * (3 * Real.cosh τ - 2) ^ 2) := by
    have hc2 : Real.cosh (2 * τ) = 2 * Real.cosh τ * Real.cosh τ - 1 := by
      rw [Real.cosh_two_mul, Real.sinh_sq]; ring
    linear_combination Saa * Sbb * e3 + 2 * Saa * Sbb * hc2
      - 4 * (3 * Real.cosh τ - 2) ^ 2 * hSab2 + Saa ^ 2 * e1 + Sbb ^ 2 * e2
  rw [hK]
  have hnn1 : 0 ≤ (Saa - Sbb) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ Saa * Sbb * (Real.cosh τ * Real.cosh τ
      - Real.exp (-2 * τ ^ 2) * (3 * Real.cosh τ - 2) ^ 2) :=
    mul_nonneg (mul_nonneg hSaapos.le hSbbpos.le) hbracket
  nlinarith [hd, hnn1, hnn2]

/-- 源权重的偶性：`S(−x,−y) = S(x,y)`。 -/
theorem ckgSourceWeight_neg_neg (β x y : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-x) (-y) = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight]
  congr 2
  ring

/-! ### R79.4 四和合并（差异分解的算术核） -/

section FourSumMerge

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **四和合并**：`(3/2)·[Σf + Σg] − [Σh + Σi] = Σ((3/2)(f+g) − (h+i))`。 -/
theorem four_sum_merge (f g h i : α → β → ℂ) :
    ((3 / 2 : ℂ) * (∑ x, ∑ y, f x y + ∑ x, ∑ y, g x y)
      - (∑ x, ∑ y, h x y + ∑ x, ∑ y, i x y))
    = ∑ x, ∑ y, ((3 / 2 : ℂ) * (f x y + g x y) - (h x y + i x y)) := by
  have h1 : (3 / 2 : ℂ) * (∑ x, ∑ y, f x y + ∑ x, ∑ y, g x y)
      = ∑ x, ∑ y, (3 / 2 : ℂ) * (f x y + g x y) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : (∑ x, ∑ y, h x y + ∑ x, ∑ y, i x y)
      = ∑ x, ∑ y, (h x y + i x y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_sub_distrib]

end FourSumMerge

/-! ### R79.4 两层标量-差合并 -/

section MergeTwo

variable {ι : Type*} [Fintype ι]

/-- **两层标量-差合并**：`(3/2)·ΣΣ F − ΣΣ H = ΣΣ ((3/2)F − H)`。 -/
theorem two_level_merge (F H : ι ⊕ ι → ι ⊕ ι → ℂ) :
    ((3 / 2 : ℂ) * ∑ x, ∑ y, F x y - ∑ x, ∑ y, H x y)
    = ∑ x, ∑ y, ((3 / 2 : ℂ) * F x y - H x y) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- **内层 split**：`∑_a ∑_{y : α⊕β} g a y = ∑_a (∑_b g a (inl b) + ∑_b g a (inr b))`。 -/
theorem inner_sum_split {α β : Type*} [Fintype α] [Fintype β]
    (g : α → (α ⊕ β) → ℂ) :
    ∑ a, ∑ y : (α ⊕ β), g a y
      = ∑ a, (∑ b, g a (Sum.inl b) + ∑ b, g a (Sum.inr b)) := by
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_sum_type (g a)

end MergeTwo



/-! ### R79.5 对合并与最终合并 -/

section PairMerge

variable {κ : Type*} [Fintype κ]

/-- **对合并**：`(3/2)·ΣΣ F − ΣΣ H = ΣΣ ((3/2)F − H)`（ι 版本）。 -/
theorem pair_merge (F H : κ → κ → ℂ) :
    (3 / 2 : ℂ) * ∑ a, ∑ b, F a b - ∑ a, ∑ b, H a b
    = ∑ a, ∑ b, ((3 / 2 : ℂ) * F a b - H a b) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- **四项最终合并**：M/N 部的 plain−damped 对合并为单一 per-term 系数。 -/
theorem four_term_merge {W PK : κ → κ → ℝ} (GM GN : κ → κ → ℂ) :
    ((3 / 2 : ℂ) * ∑ a, ∑ b, ((W a b * (1 / 2 : ℝ) : ℝ) : ℂ) * 2 * GM a b
       - ∑ a, ∑ b, ((W a b * PK a b : ℝ) : ℂ) * 2 * GM a b)
    + ((3 / 2 : ℂ) * ∑ a, ∑ b, ((W a b * (1 / 2 : ℝ) : ℝ) : ℂ) * 2 * GN a b
       - ∑ a, ∑ b, ((W a b * PK a b : ℝ) : ℂ) * 2 * GN a b)
    = ∑ a, ∑ b, ((W a b * (3 - 4 * PK a b) / 2 : ℝ) : ℂ) * (GM a b + GN a b) := by
  rw [pair_merge, pair_merge, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  field_simp
  ring


end PairMerge

section R794Diff

variable {D : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
/-- **双部和逐项合并**（路径 C）：在纯 ℂ 抽象层完成 sum_add_distrib/sum_congr，
绕开嵌套 coercion 上下文的 `AddCommMonoid` typeclass 解析限制。 -/
theorem step4_pair_merge {κ : Type*} [Fintype κ] (FM FN FR : κ → κ → ℂ)
    (h : ∀ a b, FM a b + FN a b = FR a b) :
    ∑ a, ∑ b, FM a b + ∑ a, ∑ b, FN a b = ∑ a, ∑ b, FR a b := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h a b

/-- **差异分解（R79.4 主结构定理）**：组+孪生的 `(3/2)E₀ − E_g` 化为
按 config 对的双部和 `∑_{a,b} S_ab·(3−4h_ab)/2·(G^M_ab + G^N_ab)`。 -/
theorem siteFlip_diff_eq (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (O : Operator D) :
    ((3 / 2 : ℂ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
          (gibbsDiag lam β) (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
            (gibbsDiag lam β) (siteFlipTwinFam sT tT) O)
      - (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
          (gibbsDiag lam β)
          (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
          (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
            (gibbsDiag lam β)
            (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
            (siteFlipTwinFam sT tT) O))
    = ∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a))
          (lam (tT b) - lam (sT b))
          * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
              ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2 : ℝ) : ℂ)
      * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β)
            (matUnit (sT a) (tT a) (1 : ℂ)) O)
          (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)
        + Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β)
            (matUnit (tT a) (sT a) (1 : ℂ)) O)
          (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)) := by
  classical
  -- Steps 0-1: 展开 + twin_combined 重写
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm]
  simp only [siteFlipTwinFam]
  have hdiv : ∀ x y : ι ⊕ ι,
      ((siteFlipW β (fun a => lam (tT a) - lam (sT a)) x y / 2 : ℝ) : ℂ)
        = (((siteFlipW β (fun a => lam (tT a) - lam (sT a)) x y) * (1 / 2 : ℝ) : ℝ) : ℂ) :=
    fun x y => by rw [mul_one_div]
  simp only [hdiv]
  have hPlain := twin_combined (ι := ι) (D := D)
    (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
    (fun _ _ => (1 / 2 : ℝ)) (gibbsDiag lam β) (siteFlipFam sT tT) O
  have hDamp := twin_combined (ι := ι) (D := D)
    (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
    (fun x y => Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
      (siteFlipNu (fun a => lam (tT a) - lam (sT a)) x
        - siteFlipNu (fun a => lam (tT a) - lam (sT a)) y))
    (gibbsDiag lam β) (siteFlipFam sT tT) O
  rw [hPlain, hDamp]
  -- Step 2: set 抽象 + two_level_merge
  set F : (ι ⊕ ι) → (ι ⊕ ι) → ℂ := fun x y =>
    (((siteFlipW β (fun a => lam (tT a) - lam (sT a)) x y) * (1 / 2 : ℝ) : ℝ) : ℂ)
      * (1 + star (siteFlipCoef x) * siteFlipCoef y)
      * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (siteFlipFam sT tT x) O)
          (parentFactor (gibbsDiag lam β) (siteFlipFam sT tT y) O) with hF
  set H : (ι ⊕ ι) → (ι ⊕ ι) → ℂ := fun x y =>
    (((siteFlipW β (fun a => lam (tT a) - lam (sT a)) x y)
        * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (siteFlipNu (fun a => lam (tT a) - lam (sT a)) x
          - siteFlipNu (fun a => lam (tT a) - lam (sT a)) y) : ℝ) : ℂ)
      * (1 + star (siteFlipCoef x) * siteFlipCoef y)
      * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (siteFlipFam sT tT x) O)
          (parentFactor (gibbsDiag lam β) (siteFlipFam sT tT y) O) with hH
  rw [two_level_merge F H]
  -- Step 3: 象限分拆
  rw [Fintype.sum_sum_type]
  rw [inner_sum_split, inner_sum_split]
  -- 展开 F/H
  rw [hF, hH]
  -- 交叉象限消失 + 同象限系数归一
  simp only [siteFlipW, siteFlipNu, siteFlipFam, siteFlipCoef,
    Sum.elim_inl, Sum.elim_inr, neg_sub,
    mul_zero]
  -- M-部权重/核归一
  have hM : ∀ x : ι, lam (sT x) - lam (tT x) = -(lam (tT x) - lam (sT x)) :=
    fun x => (neg_sub _ _).symm
  simp only [hM]
  simp only [ckgSourceWeight_neg_neg]
  simp only [neg_neg, neg_sub, sub_neg_eq_add]
  have hMk : ∀ x x₁ : ι,
      Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (lam (sT x) - lam (tT x) - (lam (sT x₁) - lam (tT x₁)))
        = Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (lam (tT x) - lam (sT x) - (lam (tT x₁) - lam (sT x₁))) := by
    intro x x₁
    have h : lam (sT x) - lam (tT x) - (lam (sT x₁) - lam (tT x₁))
        = -(lam (tT x) - lam (sT x) - (lam (tT x₁) - lam (sT x₁))) := by ring
    rw [h, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  simp only [hMk]
  -- 四象限系数全评估（含上轮缺失的 N–N 模式）
  have hMM : (1:ℂ) + star (Complex.I : ℂ) * Complex.I = 2 := by
    rw [Complex.star_def]; norm_num
  have hNN : (1:ℂ) + star (-Complex.I : ℂ) * (-Complex.I) = 2 := by
    rw [Complex.star_def]; norm_num
  have hMN : (1:ℂ) + star (Complex.I : ℂ) * (-Complex.I) = 0 := by
    rw [Complex.star_def]; norm_num
  have hNM : (1:ℂ) + star (-Complex.I : ℂ) * Complex.I = 0 := by
    rw [Complex.star_def]; norm_num
  simp only [hMM, hNN, hMN, hNM, zero_mul, mul_zero, sub_self, sub_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  -- 路径 C 接线：抽象层合并引理 + 显式 lambda（树形与目标逐括号对齐）
  have hstep := step4_pair_merge (κ := ι)
    (fun x x₁ =>
      (3 / 2 : ℂ) * ((↑(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT x) - lam (sT x))
              (lam (tT x₁) - lam (sT x₁)) * (1 / 2 : ℝ) : ℝ)) * 2 *
          Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT x) (tT x) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT x₁) (tT x₁) (1 : ℂ)) O))
      - (↑(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT x) - lam (sT x)) (lam (tT x₁) - lam (sT x₁))
            * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (lam (tT x) - lam (sT x) - (lam (tT x₁) - lam (sT x₁))) : ℝ)) * 2 *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT x) (tT x) (1 : ℂ)) O)
          (parentFactor (gibbsDiag lam β) (matUnit (sT x₁) (tT x₁) (1 : ℂ)) O))
    (fun x x₁ =>
      (3 / 2 : ℂ) * ((↑(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT x) - lam (sT x))
              (lam (tT x₁) - lam (sT x₁)) * (1 / 2 : ℝ) : ℝ)) * 2 *
          Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT x) (sT x) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT x₁) (sT x₁) (1 : ℂ)) O))
      - (↑(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT x) - lam (sT x)) (lam (tT x₁) - lam (sT x₁))
            * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (lam (tT x) - lam (sT x) - (lam (tT x₁) - lam (sT x₁))) : ℝ)) * 2 *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT x) (sT x) (1 : ℂ)) O)
          (parentFactor (gibbsDiag lam β) (matUnit (tT x₁) (sT x₁) (1 : ℂ)) O))
    (fun x x₁ =>
      (↑(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT x) - lam (sT x)) (lam (tT x₁) - lam (sT x₁))
          * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
              (lam (tT x) - lam (sT x) - (lam (tT x₁) - lam (sT x₁)))) / 2 : ℝ) : ℂ) *
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT x) (tT x) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT x₁) (tT x₁) (1 : ℂ)) O)
          + Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT x) (sT x) (1 : ℂ)) O)
              (parentFactor (gibbsDiag lam β) (matUnit (tT x₁) (sT x₁) (1 : ℂ)) O)))
    (fun x x₁ => by push_cast; ring)
  exact hstep

end R794Diff



/-!
### R82：主定理 siteFlipGroup_domination

一般 k 的站点翻转分组支配：坐标对两两离散（s、t 各自单射）的单站点翻转分组族，
在对角 Gibbs 态上 `E_g ≤ (3/2)·E₀`。
装配链：块下界（pair_re 联动 + 双 Young + K 界）→ 对角预算（unit_diag_lower + 单射子和）
→ 反对称消零（pairPsi_antisym + antisym_sum_eq_zero）。
-/

section R82Dom

variable {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- re 对 star 乘积对称：`re(star x · y) = re(star y · x)`。 -/
private theorem re_star_mul_comm (x y : ℂ) : (star x * y).re = (star y * x).re := by
  have hc1 : (star x).re = x.re := Complex.conj_re x
  have hc2 : (star x).im = -x.im := Complex.conj_im x
  have hc3 : (star y).re = y.re := Complex.conj_re y
  have hc4 : (star y).im = -y.im := Complex.conj_im y
  rw [Complex.mul_re, Complex.mul_re, hc1, hc2, hc3, hc4]
  ring

/-! ### R82.1 块下界：离散坐标对上 c_ab·re(GM+GN) ≥ −spends -/

omit [Fintype ι] [DecidableEq ι] in
/-- **块下界**：对坐标离散的有序 config 对 (a≠b)，diff_eq 逐项
`c_ab·re(GM+GN) ≥ −Xu·(|O[s_a,s_b]|²+|O[s_b,s_a]|²) − Yu·(|O[t_a,t_b]|²+|O[t_b,t_a]|²)`，
`Xu = (e^{−βνa/2}S_aa + e^{−βνb/2}S_bb)/4`、`Yu = (e^{βνa/2}S_aa + e^{βνb/2}S_bb)/4`。
由 pair_re 联动 + two_mul_K_re_le ×2 + siteFlip_K_sq_le。 -/
theorem siteFlip_block_lower (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (a b : ι) (hsab : sT a ≠ sT b) (htab : tT a ≠ tT b)
    (O : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT b) - lam (sT b))
      * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
          ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2
      * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)).re)
    ≥ -((Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
            * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a))
          + Real.exp (-(β * (lam (tT b) - lam (sT b)) / 4)) ^ 2
            * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT b) - lam (sT b)) (lam (tT b) - lam (sT b))) / 4
        * (Complex.normSq (O (sT a) (sT b)) + Complex.normSq (O (sT b) (sT a)))
      + ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
            * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a))
          + Real.exp (β * (lam (tT b) - lam (sT b)) / 4) ^ 2
            * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT b) - lam (sT b)) (lam (tT b) - lam (sT b))) / 4
        * (Complex.normSq (O (tT a) (tT b)) + Complex.normSq (O (tT b) (tT a)))) := by
  classical
  set νa := lam (tT a) - lam (sT a) with hνa
  set νb := lam (tT b) - lam (sT b) with hνb
  set Saa := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa with hSaa
  set Sbb := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb with hSbb
  set cab := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νb * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb)) / 2 with hcab
  set coeft := Real.exp (-(β * νa / 4)) * Real.exp (β * νb / 4)
      + Real.exp (β * νa / 4) * Real.exp (-(β * νb / 4)) with hcoeft
  set K := cab * coeft with hKdef
  set Xu := (Real.exp (-(β * νa / 4)) ^ 2 * Saa
      + Real.exp (-(β * νb / 4)) ^ 2 * Sbb) / 4 with hXu
  set Yu := (Real.exp (β * νa / 4) ^ 2 * Saa
      + Real.exp (β * νb / 4) ^ 2 * Sbb) / 4 with hYu
  -- pair_re 联动（Δ-形式 → ν-形式桥接）
  have hre := hsInner_unitUnit_pair_re lam β (sT a) (tT a) (sT b) (tT b) hsab htab O
  have e1 : Real.exp (-(β * (lam (sT a) - lam (tT a))) / 4) = Real.exp (β * νa / 4) := by
    congr 1; rw [hνa]; ring
  have e2 : Real.exp (β * (lam (sT a) - lam (tT a)) / 4) = Real.exp (-(β * νa / 4)) := by
    congr 1; rw [hνa]; ring
  have e3 : Real.exp (-(β * (lam (sT b) - lam (tT b))) / 4) = Real.exp (β * νb / 4) := by
    congr 1; rw [hνb]; ring
  have e4 : Real.exp (β * (lam (sT b) - lam (tT b)) / 4) = Real.exp (-(β * νb / 4)) := by
    congr 1; rw [hνb]; ring
  rw [e1, e2, e3, e4] at hre
  have hsum : Real.exp (β * νa / 4) * Real.exp (-(β * νb / 4))
      + Real.exp (-(β * νa / 4)) * Real.exp (β * νb / 4) = coeft := by
    rw [hcoeft]; ring
  rw [hsum] at hre
  -- 非负性
  have hSapos : 0 < Saa := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νa νa
  have hSbpos : 0 < Sbb := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νb νb
  have hSabpos : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νb := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νa νb
  have h3 : (0:ℝ) ≤ 3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb) := by
    have h := Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_le_half β (νa - νb)
    linarith
  have hcoeftpos : 0 < coeft := by
    have t1 : (0:ℝ) < Real.exp (-(β * νa / 4)) * Real.exp (β * νb / 4) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have t2 : (0:ℝ) < Real.exp (β * νa / 4) * Real.exp (-(β * νb / 4)) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [hcoeft]; linarith
  have hK0 : 0 ≤ K := by
    have hc : (0:ℝ) ≤ cab := by
      rw [hcab]
      exact div_nonneg (mul_nonneg hSabpos.le h3) (by norm_num)
    exact mul_nonneg hc hcoeftpos.le
  have hXu0 : 0 ≤ Xu := by
    rw [hXu]
    exact div_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) hSapos.le)
      (mul_nonneg (sq_nonneg _) hSbpos.le)) (by norm_num)
  have hYu0 : 0 ≤ Yu := by
    rw [hYu]
    exact div_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) hSapos.le)
      (mul_nonneg (sq_nonneg _) hSbpos.le)) (by norm_num)
  -- K_sq_le + 折叠
  have hKsq := siteFlip_K_sq_le β νa νb
  rw [← hcoeft] at hKsq
  have h2K : 2 * K = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νb
      * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb)) * coeft := by
    rw [hKdef, hcab]; ring
  rw [← h2K] at hKsq
  have hF1 : Real.exp (-(β * νa / 4)) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa
      + Real.exp (-(β * νb / 4)) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb = 4 * Xu := by
    rw [hXu, hSaa, hSbb]; ring
  have hF2 : Real.exp (β * νa / 4) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa
      + Real.exp (β * νb / 4) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb = 4 * Yu := by
    rw [hYu, hSaa, hSbb]; ring
  rw [hF1, hF2] at hKsq
  -- (K/2)² ≤ Xu·Yu → K/2 ≤ √(Xu·Yu)
  have hKhalf : (K / 2) ^ 2 ≤ Xu * Yu := by
    have hexp : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
    have hbud : (4 * Xu) * (4 * Yu) = 16 * (Xu * Yu) := by ring
    rw [hexp, hbud] at hKsq
    have hdiv : (K / 2) ^ 2 = K ^ 2 / 4 := by ring
    rw [hdiv, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    nlinarith [hKsq]
  have hKsqrt : K / 2 ≤ Real.sqrt (Xu * Yu) :=
    Real.le_sqrt_of_sq_le hKhalf
  -- 代入联动 + 双 Young
  rw [hre, re_star_mul_comm]
  have hY1 := two_mul_K_re_le (K := K / 2) (X := Xu) (Y := Yu)
    (O (sT a) (sT b)) (O (tT a) (tT b)) hXu0 hYu0
    (div_nonneg hK0 two_pos.le) hKsqrt
  have hY2 := two_mul_K_re_le (K := K / 2) (X := Xu) (Y := Yu)
    (O (sT b) (sT a)) (O (tT b) (tT a)) hXu0 hYu0
    (div_nonneg hK0 two_pos.le) hKsqrt
  have h21 : 2 * (K / 2) = K := by ring
  rw [h21] at hY1 hY2
  have hKeq : cab * (-coeft * ((star (O (sT a) (sT b)) * O (tT a) (tT b)).re
          + (star (O (sT b) (sT a)) * O (tT b) (tT a)).re))
      = -(K * (star (O (sT a) (sT b)) * O (tT a) (tT b)).re
          + K * (star (O (sT b) (sT a)) * O (tT b) (tT a)).re) := by
    rw [hKdef]; ring
  rw [hKeq]
  nlinarith [hY1, hY2]

/-! ### R82.2 干净上下文求和引理 -/

/-- 反对称二元函数在 `erase a` 双重求和下为零。 -/
theorem antisym_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ι → ℝ)
    (hanti : ∀ a b : ι, g b a = -g a b) :
    ∑ a, ∑ b ∈ Finset.univ.erase a, g a b = 0 := by
  have hdiag : ∀ a : ι, g a a = 0 := by
    intro a
    have h := hanti a a
    linarith
  have h1 : ∑ a, ∑ b ∈ Finset.univ.erase a, g a b = ∑ a, ∑ b, g a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_erase Finset.univ (hdiag a)
  have hS : (∑ a, ∑ b, g a b) = -∑ a, ∑ b, g a b := by
    have htrans : (∑ a, ∑ b, g a b) = ∑ a, ∑ b, g b a := Finset.sum_comm
    have hinner : ∀ a : ι, ∑ b, g b a = -(∑ b, g a b) := by
      intro a
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hanti a b
    have hc3 : (∑ a, ∑ b, g b a) = -∑ a, ∑ b, g a b := by
      calc (∑ a, ∑ b, g b a) = ∑ a, -(∑ b, g a b) :=
            Finset.sum_congr rfl fun a _ => hinner a
        _ = -∑ a, ∑ b, g a b := Finset.sum_neg_distrib _
    calc (∑ a, ∑ b, g a b) = ∑ a, ∑ b, g b a := htrans
      _ = -∑ a, ∑ b, g a b := hc3
  rw [h1, hS]
  linarith

/-- 非负函数在单射下，像集子和不大于原集合子和：`∑_{b ≠ a} f (s b) ≤ ∑_{n ≠ s a} f n`。 -/
theorem erase_sum_ge_image_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (s : ι → Fin D) (hinj : ∀ b b' : ι, b ≠ b' → s b ≠ s b') (a : ι) (f : Fin D → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ∑ b ∈ Finset.univ.erase a, f (s b) ≤ ∑ n ∈ Finset.univ.erase (s a), f n := by
  have hinj' : Set.InjOn s ↑(Finset.univ.erase a) := by
    intro b hb b' hb' hbe
    by_contra hne
    exact absurd hbe (hinj b b' hne)
  have hsub : Finset.image s (Finset.univ.erase a) ⊆ Finset.univ.erase (s a) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨b, hb, hbx⟩ := hx
    rw [Finset.mem_erase] at hb ⊢
    refine ⟨?_, Finset.mem_univ _⟩
    rw [← hbx]
    exact hinj b a hb.1
  calc ∑ b ∈ Finset.univ.erase a, f (s b)
      = ∑ n ∈ Finset.image s (Finset.univ.erase a), f n :=
        (Finset.sum_image hinj').symm
    _ ≤ ∑ n ∈ Finset.univ.erase (s a), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)

/-! ### R82.3 对角预算：对角项系数 ≥ S_aa/2，配 unit_diag_lower 预算 -/

omit [Fintype ι] [DecidableEq ι] in
/-- **对角预算**：对角项 `c_aa·(reGM_aa + reGN_aa) ≥ (S_aa/2)·(e^{βνa/2}·(行t+列t) + e^{−βνa/2}·(行s+列s))`。 -/
theorem siteFlip_diag_lower (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (a : ι) (O : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a))
      * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
          ((lam (tT a) - lam (sT a)) - (lam (tT a) - lam (sT a)))) / 2
      * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)).re)
    ≥ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a)) / 2
      * ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
          * (∑ n ∈ Finset.univ.erase (tT a), Complex.normSq (O (tT a) n)
            + ∑ m ∈ Finset.univ.erase (tT a), Complex.normSq (O m (tT a)))
        + (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
          * (∑ n ∈ Finset.univ.erase (sT a), Complex.normSq (O (sT a) n)
            + ∑ m ∈ Finset.univ.erase (sT a), Complex.normSq (O m (sT a)))) := by
  classical
  set νa := lam (tT a) - lam (sT a) with hνa
  set Saa := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa with hSaa
  have hGM := unit_diag_lower lam β (sT a) (tT a) O
  have hGN := unit_diag_lower lam β (tT a) (sT a) O
  have b1 : (Real.exp (-(β * (lam (sT a) - lam (tT a))) / 4)) ^ 2
      = (Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2 := by
    rw [show -(β * (lam (sT a) - lam (tT a))) / 4
        = β * (lam (tT a) - lam (sT a)) / 4 from by ring]
  have b2 : (Real.exp (β * (lam (sT a) - lam (tT a)) / 4)) ^ 2
      = (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2 := by
    rw [show β * (lam (sT a) - lam (tT a)) / 4
        = -(β * (lam (tT a) - lam (sT a)) / 4) from by ring]
  have b3 : (Real.exp (-(β * (lam (tT a) - lam (sT a))) / 4)) ^ 2
      = (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2 := by
    rw [show -(β * (lam (tT a) - lam (sT a))) / 4
        = -(β * (lam (tT a) - lam (sT a)) / 4) from by ring]
  rw [b1] at hGM
  rw [b2] at hGM
  rw [b3] at hGN
  -- 非负性
  have hS : 0 ≤ Saa := le_of_lt (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νa νa)
  have h34 : 1 ≤ 3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νa) := by
    have h := Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_le_half β (νa - νa)
    linarith
  have hS2 : 0 ≤ Saa / 2 := div_nonneg hS two_pos.le
  have hA0 : (0:ℝ) ≤ (Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2 := sq_nonneg _
  have hB0 : (0:ℝ) ≤ (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2 := sq_nonneg _
  have hrowT : 0 ≤ ∑ n ∈ Finset.univ.erase (tT a), Complex.normSq (O (tT a) n) :=
    Finset.sum_nonneg fun n _ => Complex.normSq_nonneg _
  have hcolT : 0 ≤ ∑ m ∈ Finset.univ.erase (tT a), Complex.normSq (O m (tT a)) :=
    Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
  have hrowS : 0 ≤ ∑ n ∈ Finset.univ.erase (sT a), Complex.normSq (O (sT a) n) :=
    Finset.sum_nonneg fun n _ => Complex.normSq_nonneg _
  have hcolS : 0 ≤ ∑ m ∈ Finset.univ.erase (sT a), Complex.normSq (O m (sT a)) :=
    Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
  have hbud0 : (0:ℝ)
      ≤ ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
          * ∑ n ∈ Finset.univ.erase (tT a), Complex.normSq (O (tT a) n)
        + (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
          * ∑ m ∈ Finset.univ.erase (sT a), Complex.normSq (O m (sT a)))
        + ((Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
          * ∑ n ∈ Finset.univ.erase (sT a), Complex.normSq (O (sT a) n)
        + (Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
          * ∑ m ∈ Finset.univ.erase (tT a), Complex.normSq (O m (tT a))) :=
    add_nonneg (add_nonneg (mul_nonneg hA0 hrowT) (mul_nonneg hB0 hcolS))
      (add_nonneg (mul_nonneg hB0 hrowS) (mul_nonneg hA0 hcolT))
  have hX0 : 0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)).re
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)).re :=
    le_trans hbud0 (add_le_add hGM hGN)
  -- 系数比较与装配
  have hcle : Saa / 2
      ≤ Saa * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νa)) / 2 := by
    have h := mul_le_mul_of_nonneg_left h34 hS
    linarith
  calc Saa * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νa)) / 2
        * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
              (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)).re
            + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
                (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)).re)
      ≥ Saa / 2
          * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
                (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)).re
              + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
                  (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)).re) :=
        mul_le_mul_of_nonneg_right hcle hX0
    _ ≥ Saa / 2
          * ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
              * ∑ n ∈ Finset.univ.erase (tT a), Complex.normSq (O (tT a) n)
            + (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
              * ∑ m ∈ Finset.univ.erase (sT a), Complex.normSq (O m (sT a))
            + ((Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
                * ∑ n ∈ Finset.univ.erase (sT a), Complex.normSq (O (sT a) n)
              + (Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
                * ∑ m ∈ Finset.univ.erase (tT a), Complex.normSq (O m (tT a)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hGM hGN) hS2
    _ = Saa / 2
          * ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
              * (∑ n ∈ Finset.univ.erase (tT a), Complex.normSq (O (tT a) n)
                + ∑ m ∈ Finset.univ.erase (tT a), Complex.normSq (O m (tT a)))
            + (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
              * (∑ n ∈ Finset.univ.erase (sT a), Complex.normSq (O (sT a) n)
                + ∑ m ∈ Finset.univ.erase (sT a), Complex.normSq (O m (sT a)))) := by
        ring

/-! ### R82.4 装配密度：pairPhi / pairSpend 与逐项桥接 -/

/-- 和的线性拆分（四项）。 -/
theorem sum_linear4 {ι : Type*} (s : Finset ι)
    (c A B : ℝ) (F1 F2 F3 F4 : ι → ℝ) :
    ∑ b ∈ s, c * (A * (F1 b + F2 b) + B * (F3 b + F4 b))
      = c * (A * (∑ b ∈ s, F1 b + ∑ b ∈ s, F2 b)
        + B * (∑ b ∈ s, F3 b + ∑ b ∈ s, F4 b)) := by
  have hpt : ∀ b ∈ s, c * (A * (F1 b + F2 b) + B * (F3 b + F4 b))
      = c * A * F1 b + c * A * F2 b + c * B * F3 b + c * B * F4 b := by
    intro b _
    ring
  calc ∑ b ∈ s, c * (A * (F1 b + F2 b) + B * (F3 b + F4 b))
      = ∑ b ∈ s, (c * A * F1 b + c * A * F2 b + c * B * F3 b + c * B * F4 b) :=
        Finset.sum_congr rfl fun b hb => hpt b hb
    _ = (((∑ b ∈ s, c * A * F1 b) + ∑ b ∈ s, c * A * F2 b)
        + ∑ b ∈ s, c * B * F3 b) + ∑ b ∈ s, c * B * F4 b := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = c * (A * (∑ b ∈ s, F1 b + ∑ b ∈ s, F2 b)
        + B * (∑ b ∈ s, F3 b + ∑ b ∈ s, F4 b)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- 有序对 (a,b) 的对角预算分配密度 `Φ(a,b) = (S_aa/2)·(e^{βνa/2}·(t 坐标) + e^{−βνa/2}·(s 坐标))`。 -/
private noncomputable def pairPhi (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (O : Operator D) (a b : ι) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a)) / 2
    * ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
        * (Complex.normSq (O (tT a) (tT b)) + Complex.normSq (O (tT b) (tT a)))
      + (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4))) ^ 2
        * (Complex.normSq (O (sT a) (sT b)) + Complex.normSq (O (sT b) (sT a))))

/-- 有序对 (a,b) 的 Young 支出密度（块下界右端的被减数）。 -/
private noncomputable def pairSpend (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (O : Operator D) (a b : ι) : ℝ :=
  (Real.exp (-(β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
      * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a))
    + Real.exp (-(β * (lam (tT b) - lam (sT b)) / 4)) ^ 2
      * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT b) - lam (sT b)) (lam (tT b) - lam (sT b))) / 4
    * (Complex.normSq (O (sT a) (sT b)) + Complex.normSq (O (sT b) (sT a)))
  + ((Real.exp (β * (lam (tT a) - lam (sT a)) / 4)) ^ 2
      * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a))
    + Real.exp (β * (lam (tT b) - lam (sT b)) / 4) ^ 2
      * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT b) - lam (sT b)) (lam (tT b) - lam (sT b))) / 4
    * (Complex.normSq (O (tT a) (tT b)) + Complex.normSq (O (tT b) (tT a)))

omit [Fintype ι] [DecidableEq ι] in
/-- **逐项桥接（离对）**：`f a b ≥ −pairSpend a b`，直接展开块下界。 -/
private theorem siteFlip_block_ge_negspend (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (a b : ι) (hsab : sT a ≠ sT b) (htab : tT a ≠ tT b)
    (O : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT b) - lam (sT b))
      * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
          ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2
      * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)).re)
    ≥ -pairSpend β lam sT tT O a b := by
  simp only [pairSpend]
  exact siteFlip_block_lower β lam sT tT a b hsab htab O

/-- **逐项桥接（对角）**：对角项 ≥ `∑_{b ≠ a} pairPhi a b`，由对角预算 + 单射子和。 -/
private theorem siteFlip_diag_ge_phiSum (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (hinjS : ∀ b b' : ι, b ≠ b' → sT b ≠ sT b')
    (hinjT : ∀ b b' : ι, b ≠ b' → tT b ≠ tT b')
    (a : ι) (O : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT a) - lam (sT a))
      * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
          ((lam (tT a) - lam (sT a)) - (lam (tT a) - lam (sT a)))) / 2
      * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)).re)
    ≥ ∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b := by
  classical
  set νa := lam (tT a) - lam (sT a) with hνa
  -- 子和界（单射）
  have e1 := erase_sum_ge_image_sum tT hinjT a
    (fun n => Complex.normSq (O (tT a) n)) (fun n => Complex.normSq_nonneg _)
  have e2 := erase_sum_ge_image_sum tT hinjT a
    (fun n => Complex.normSq (O n (tT a))) (fun n => Complex.normSq_nonneg _)
  have e3 := erase_sum_ge_image_sum sT hinjS a
    (fun n => Complex.normSq (O (sT a) n)) (fun n => Complex.normSq_nonneg _)
  have e4 := erase_sum_ge_image_sum sT hinjS a
    (fun n => Complex.normSq (O n (sT a))) (fun n => Complex.normSq_nonneg _)
  -- 右端展开为四组和
  have hsplit : (∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b)
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa / 2
        * ((Real.exp (β * νa / 4)) ^ 2
            * (∑ b ∈ Finset.univ.erase a, Complex.normSq (O (tT a) (tT b))
              + ∑ b ∈ Finset.univ.erase a, Complex.normSq (O (tT b) (tT a)))
          + (Real.exp (-(β * νa / 4))) ^ 2
            * (∑ b ∈ Finset.univ.erase a, Complex.normSq (O (sT a) (sT b))
              + ∑ b ∈ Finset.univ.erase a, Complex.normSq (O (sT b) (sT a)))) := by
    simp only [pairPhi]
    exact sum_linear4 (Finset.univ.erase a) _ _ _
      (fun b => Complex.normSq (O (tT a) (tT b)))
      (fun b => Complex.normSq (O (tT b) (tT a)))
      (fun b => Complex.normSq (O (sT a) (sT b)))
      (fun b => Complex.normSq (O (sT b) (sT a)))
  rw [hsplit]
  -- 非负系数
  have hS2 : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa / 2 :=
    div_nonneg (le_of_lt (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β νa νa)) two_pos.le
  have hA0 : (0:ℝ) ≤ (Real.exp (β * νa / 4)) ^ 2 := sq_nonneg _
  have hB0 : (0:ℝ) ≤ (Real.exp (-(β * νa / 4))) ^ 2 := sq_nonneg _
  -- 对角预算与中间比较
  have hdiag := siteFlip_diag_lower β lam sT tT a O
  have hmid : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa / 2
        * ((Real.exp (β * νa / 4)) ^ 2
            * (∑ b ∈ Finset.univ.erase a, Complex.normSq (O (tT a) (tT b))
              + ∑ b ∈ Finset.univ.erase a, Complex.normSq (O (tT b) (tT a)))
          + (Real.exp (-(β * νa / 4))) ^ 2
            * (∑ b ∈ Finset.univ.erase a, Complex.normSq (O (sT a) (sT b))
              + ∑ b ∈ Finset.univ.erase a, Complex.normSq (O (sT b) (sT a))))
      ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa / 2
        * ((Real.exp (β * νa / 4)) ^ 2
            * (∑ n ∈ Finset.univ.erase (tT a), Complex.normSq (O (tT a) n)
              + ∑ m ∈ Finset.univ.erase (tT a), Complex.normSq (O m (tT a)))
          + (Real.exp (-(β * νa / 4))) ^ 2
            * (∑ n ∈ Finset.univ.erase (sT a), Complex.normSq (O (sT a) n)
              + ∑ m ∈ Finset.univ.erase (sT a), Complex.normSq (O m (sT a)))) := by
    refine mul_le_mul_of_nonneg_left ?_ hS2
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add e1 e2) hA0)
      (mul_le_mul_of_nonneg_left (add_le_add e3 e4) hB0)
  exact le_trans hmid hdiag

omit [Fintype ι] [DecidableEq ι] in
/-- **反对称性**：`Ψ(a,b) := Φ(a,b) − spend(a,b)` 满足 `Ψ(b,a) = −Ψ(a,b)`。 -/
private theorem pairPsi_antisym (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (O : Operator D) (a b : ι) :
    pairPhi β lam sT tT O b a - pairSpend β lam sT tT O b a
      = -(pairPhi β lam sT tT O a b - pairSpend β lam sT tT O a b) := by
  simp only [pairPhi, pairSpend]
  ring

/-! ### R82.5 主定理：siteFlipGroup_domination -/

/-- diff_eq 和项（re 提取后）。 -/
private noncomputable def diffTerm (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (O : Operator D) (a b : ι) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a)) (lam (tT b) - lam (sT b))
    * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
        ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2
      * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)).re)

/-- **主定理（R82）**：坐标对两两离散（s、t 各自单射）的单站点翻转分组族，
在对角 Gibbs 态上满足 `E_g ≤ (3/2)·E₀`。
装配：对角预算（diag_ge_phiSum）+ 逐对 Young（block_ge_negspend）+ 反对称消零（pairPsi_antisym）。 -/
theorem siteFlipGroup_domination (β : ℝ) (lam : Fin D → ℝ) (sT tT : ι → Fin D)
    (hdisj : ∀ a b : ι, a ≠ b → sT a ≠ sT b ∧ tT a ≠ tT b) (O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
        (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipFam sT tT) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
          (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipTwinFam sT tT) O).re
    ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
        (gibbsDiag lam β) (siteFlipFam sT tT) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
          (gibbsDiag lam β) (siteFlipTwinFam sT tT) O).re := by
  classical
  have hinjS : ∀ b b' : ι, b ≠ b' → sT b ≠ sT b' := fun b b' h => (hdisj b b' h).1
  have hinjT : ∀ b b' : ι, b ≠ b' → tT b ≠ tT b' := fun b b' h => (hdisj b b' h).2
  have hdiff := siteFlip_diff_eq β lam sT tT O
  -- Step 1：把 (ΣΣ) 的 re 推入和内
  have hcoe : ∀ (r : ℝ) (z : ℂ), (↑r * z).re = r * z.re := by
    intro r z
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  set S : ℂ := ∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a))
          (lam (tT b) - lam (sT b))
        * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
            ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2 : ℝ) : ℂ)
      * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)
          + Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)) with hSdef
  have hSre : S.re = ∑ a, ∑ b, diffTerm β lam sT tT O a b := by
    rw [hSdef]
    have h1 : ∀ a : ι, Complex.re (∑ b, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a))
              (lam (tT b) - lam (sT b))
            * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
                ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2 : ℝ) : ℂ)
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (sT a) (tT a) (1 : ℂ)) O)
                (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)
              + Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit (tT a) (sT a) (1 : ℂ)) O)
                (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)))
        = ∑ b, diffTerm β lam sT tT O a b := by
      intro a
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcoe, Complex.add_re]
      rfl
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => h1 a
  -- Step 2：目标化为 0 ≤ S.re
  have hmove : (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
        (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
        (siteFlipFam sT tT) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
          (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipTwinFam sT tT) O).re
      + S.re
      = 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
          (gibbsDiag lam β) (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
            (gibbsDiag lam β) (siteFlipTwinFam sT tT) O).re := by
    have h1 : (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
          (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
          (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
            (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipTwinFam sT tT) O)
        + S = ((3 / 2 : ℂ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
            (gibbsDiag lam β) (siteFlipFam sT tT) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
              (gibbsDiag lam β) (siteFlipTwinFam sT tT) O)) := by
      rw [← hdiff]; ring
    calc (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
          (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
          (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
            (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipTwinFam sT tT) O).re
        + S.re
        = ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
              (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
              (siteFlipFam sT tT) O
            + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
                (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
                (siteFlipTwinFam sT tT) O)
          + S).re := (Complex.add_re _ _).symm
      _ = ((3 / 2 : ℂ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
            (gibbsDiag lam β) (siteFlipFam sT tT) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
              (gibbsDiag lam β) (siteFlipTwinFam sT tT) O)).re := by rw [h1]
      _ = 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
            (gibbsDiag lam β) (siteFlipFam sT tT) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
              (gibbsDiag lam β) (siteFlipTwinFam sT tT) O).re := by
            norm_num [Complex.mul_re]
  -- Step 3：核心 0 ≤ ∑ diffTerm
  have hcore : 0 ≤ ∑ a, ∑ b, diffTerm β lam sT tT O a b := by
    have hsplit : ∀ a : ι, ∑ b, diffTerm β lam sT tT O a b
        = diffTerm β lam sT tT O a a
          + ∑ b ∈ Finset.univ.erase a, diffTerm β lam sT tT O a b := by
      intro a
      rw [← Finset.sum_erase_add Finset.univ (diffTerm β lam sT tT O a)
        (Finset.mem_univ a)]
      exact add_comm _ _
    have htot : ∑ a, ∑ b, diffTerm β lam sT tT O a b
        = ∑ a, diffTerm β lam sT tT O a a
          + ∑ a, ∑ b ∈ Finset.univ.erase a, diffTerm β lam sT tT O a b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hsplit a
    -- Part A：对角预算
    have hA : ∑ a, diffTerm β lam sT tT O a a
        ≥ ∑ a, ∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b :=
      Finset.sum_le_sum fun a _ => siteFlip_diag_ge_phiSum β lam sT tT hinjS hinjT a O
    -- Part B：逐对 Young
    have hB : ∀ a : ι, ∑ b ∈ Finset.univ.erase a, diffTerm β lam sT tT O a b
        ≥ -∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b := by
      intro a
      have h1 : ∑ b ∈ Finset.univ.erase a, diffTerm β lam sT tT O a b
          ≥ ∑ b ∈ Finset.univ.erase a, -pairSpend β lam sT tT O a b :=
        Finset.sum_le_sum fun b hb =>
          siteFlip_block_ge_negspend β lam sT tT a b
            (hdisj a b (Ne.symm (Finset.mem_erase.1 hb).1)).1
            (hdisj a b (Ne.symm (Finset.mem_erase.1 hb).1)).2 O
      calc ∑ b ∈ Finset.univ.erase a, diffTerm β lam sT tT O a b
          ≥ ∑ b ∈ Finset.univ.erase a, -pairSpend β lam sT tT O a b := h1
        _ = -∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b :=
              Finset.sum_neg_distrib _
    have hB' : ∑ a, ∑ b ∈ Finset.univ.erase a, diffTerm β lam sT tT O a b
        ≥ ∑ a, -∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b :=
      Finset.sum_le_sum fun a _ => hB a
    have hneg : (∑ a, -∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b : ℝ)
        = -∑ a, ∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b :=
      Finset.sum_neg_distrib _
    -- 反对称消零
    have hzero := antisym_sum_eq_zero
      (fun a b => pairPhi β lam sT tT O a b - pairSpend β lam sT tT O a b)
      (fun a b => pairPsi_antisym β lam sT tT O a b)
    have hsub : ∑ a, ∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b
        - ∑ a, ∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b = 0 := by
      have houter : (∑ a, ∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b
          - ∑ a, ∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b)
          = ∑ a, (∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b
            - ∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b) :=
        (Finset.sum_sub_distrib _ _).symm
      have h1 : ∀ a : ι, (∑ b ∈ Finset.univ.erase a, pairPhi β lam sT tT O a b
            - ∑ b ∈ Finset.univ.erase a, pairSpend β lam sT tT O a b)
          = ∑ b ∈ Finset.univ.erase a,
              (pairPhi β lam sT tT O a b - pairSpend β lam sT tT O a b) :=
        fun a => (Finset.sum_sub_distrib _ _).symm
      rw [houter, Finset.sum_congr rfl fun a _ => h1 a]
      exact hzero
    -- 合并
    have hsum := add_le_add hA hB'
    rw [htot]
    linarith [hsum, hsub, hneg]
  -- Step 4：收尾
  have hS0 : 0 ≤ S.re := by rw [hSre]; exact hcore
  linarith [hmove, hS0]

end R82Dom

end QuantumAlgorithmResearch.GibbsParentHamiltonian
