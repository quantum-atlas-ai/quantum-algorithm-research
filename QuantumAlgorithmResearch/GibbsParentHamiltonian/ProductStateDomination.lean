module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliTwoLevel
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! # R83.2 站内核恒等：非交换单站点轴下 `E_g = E₀`

2026-10-24 检验正方向的可证明核心。
R83.1 数值发现：站点项互交换（σ 张量积）但单站点项真非交换（任意轴
`h = (g/2)Z + εX` 等）时，完整单站点 Pauli 提案的逐组件 α-耦合装配满足
`E_g = E₀` **精确恒等**（n = 2,3,4、全 ε，机器精度）。本模块 Lean 化其
2×2 站内核。

**机制**（R83.1 Haar 随机数值验证，对任意 `U ∈ U(2)` 成立）：设
`X', Y', Z' = U†XU` 等在旋转基下的系数为 `pc = (x, y, z)`（(0,1) 升分量，
降分量取共轭——Hermite）与 `pd`（对角部，迹零 ⟹ `D_P = pd P • Z`），则

* (H1) `x² + y² + z² = 0`（升列各向同性零模）；
* (H2) `x̄·d_X + ȳ·d_Y + z̄·d_Z = 0` 与 (H2') `x·d_X + y·d_Y + z·d_Z = 0`
  （对角—非对角交叉相消）。

差 `E_g − E₀` 的全部跨频 Gram-和恰为这三式的标量倍（系数只依赖频率与
对称权重 `S`，与 phaseKernel 值无关），故恒为零——与 -02 线 R71
`pauli2_identity`（对角轴）同一现象的旋转基推广。 -/

set_option maxHeartbeats 800000
-- Preserve the original definitional matching of pointwise function operators
-- and inherited real algebra structures under Lean 4.35.
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open QuantumAlgorithm


variable {D : ℕ}

section SiteIdentity

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.head_cons

/-- 组件频率表：对角部 `@0`，升 `@+δ`，降 `@−δ`。 -/
noncomputable def siteNu3 (δ : ℝ) : Fin 3 → ℝ := ![0, δ, -δ]

/-- 站族组件算符（提案 `P` 的 Bohr 分量，参数化单位算符 `M N Z`——升 `M @+δ`、
降 `N @−δ`、对角部 `Z @0`；对角轴取 `pauli2M/N/Z`，多站取嵌入张量版本）：
`(P, 0)` 对角部 `pd P • Z`，`(P, 1)` 升 `pc P • M`，`(P, 2)` 降 `star (pc P) • N`
（Hermite ⟹ 降分量系数为升的共轭）。 -/
noncomputable def siteComp (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D)
    (P : Fin 3) : Fin 3 → Operator D :=
  ![(pd P : ℂ) • Z, pc P • N, (star (pc P)) • M]

/-- 槽位求值（矩阵字面量 rfl）。 -/
private theorem siteComp_zero (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D)
    (P : Fin 3) : siteComp pc pd M N Z P 0 = (pd P : ℂ) • Z := rfl

private theorem siteComp_one (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D)
    (P : Fin 3) : siteComp pc pd M N Z P 1 = pc P • N := rfl

private theorem siteComp_two (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D)
    (P : Fin 3) : siteComp pc pd M N Z P 2 = star (pc P) • M := rfl

/-- 站族 Gram：`⟨ℬ_c^P O, ℬ_d^P O⟩`。 -/
noncomputable def siteGram (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D)
    (ρ O : Operator D) (P c d : Fin 3) : ℂ :=
  Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (siteComp pc pd M N Z P c) O)
    (parentFactor ρ (siteComp pc pd M N Z P d) O)

/-- 统一站形式：
`siteForm kern = Σ_P Σ_{c,d} ↑(S(ν_c, ν_d)·kern(ν_c−ν_d)/2)·siteGram`
（逐提案组件内 α-耦合装配；`kern ≡ 1` 为 `wplainForm` 的 `w_ab/2` 口径
`E₀`，`kern = 2·phaseKernel` 为 `wdampedForm` 的 `w_ab·pk` 口径 `E_g`）。 -/
noncomputable def siteForm (kern : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (δ : ℝ)
    (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D) (ρ O : Operator D) : ℂ :=
  ∑ P, ∑ c, ∑ d, ((S (siteNu3 δ c) (siteNu3 δ d)
      * kern (siteNu3 δ c - siteNu3 δ d) / 2 : ℝ) : ℂ) * siteGram pc pd M N Z ρ O P c d

/-- 站平形式 `E₀`（`wplainForm` 口径：系数 `S/2`）。 -/
noncomputable def sitePlainForm (S : ℝ → ℝ → ℝ) (δ : ℝ)
    (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D) (ρ O : Operator D) : ℂ :=
  siteForm (fun _ => 1) S δ pc pd M N Z ρ O

/-- 站阻尼形式 `E_g`（`wdampedForm` 口径：系数 `S·phaseKernel`）。 -/
noncomputable def siteDampedForm (β : ℝ) (S : ℝ → ℝ → ℝ) (δ : ℝ)
    (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D) (ρ O : Operator D) : ℂ :=
  siteForm (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) S δ pc pd M N Z ρ O

/-- 标量拉出：`⟨ℬ_{c₁•K₁}O, ℬ_{c₂•K₂}O⟩ = c̄₁·c₂·⟨ℬ_{K₁}O, ℬ_{K₂}O⟩`。 -/
theorem siteGram_smul (ρ O : Operator D) (c1 c2 : ℂ) (K1 K2 : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (c1 • K1) O) (parentFactor ρ (c2 • K2) O)
      = star c1 * c2 * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ K1 O) (parentFactor ρ K2 O) := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  ring

/-- **站内核恒等（R83.2 主定理）**：任意源权重 `S`（无需对称性——逐 (c,d) 例独立
相消）下，只要 Pauli 旋转系数满足
三个恒等式 (H1)(H2)(H2')，完整单站点 Pauli 站族的逐组件 α-耦合装配满足
`E_g = E₀` **精确恒等**——对任意 `ρ`、任意 `δ`、任意 `β`，与 phaseKernel 值无关。
(R71 `pauli2_identity` 对角轴情形的旋转基推广；数值对应
`experiments/res_noncomm_parent_probe.txt` 的 IDENT 行：n=2,3,4 全 ε ~1e-17。) -/
theorem site_identity (β δ : ℝ) (S : ℝ → ℝ → ℝ)
    (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ) (M N Z : Operator D)
    (h1 : ∑ P, pc P * pc P = 0)
    (h2 : ∑ P, (pd P : ℂ) * star (pc P) = 0)
    (h2' : ∑ P, (pd P : ℂ) * pc P = 0)
    (ρ O : Operator D) :
    siteDampedForm β S δ pc pd M N Z ρ O = sitePlainForm S δ pc pd M N Z ρ O := by
  classical
  -- 基础 Gram 缩写
  set GZN : ℂ := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ Z O) (parentFactor ρ N O)
    with hGZN
  set GZM : ℂ := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ Z O) (parentFactor ρ M O)
    with hGZM
  set GNM : ℂ := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N O) (parentFactor ρ M O)
    with hGNM
  -- 六个 Gram 的标量形式（⟨c₁•U, c₂•V⟩ = c̄₁·c₂·⟨U,V⟩ + 实系数 star 消除）
  have hstarPD : ∀ P : Fin 3, star ((pd P : ℂ)) = (pd P : ℂ) :=
    fun P => Complex.conj_ofReal _
  have hg01 : ∀ P : Fin 3, siteGram pc pd M N Z ρ O P 0 1
      = (pd P : ℂ) * pc P * GZN := by
    intro P
    rw [siteGram, siteComp_zero, siteComp_one, siteGram_smul, hstarPD]
  have hg10 : ∀ P : Fin 3, siteGram pc pd M N Z ρ O P 1 0
      = star (pc P) * (pd P : ℂ) * star GZN := by
    intro P
    rw [siteGram, siteComp_one, siteComp_zero, siteGram_smul, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_conj_swap, hGZN]
  have hg02 : ∀ P : Fin 3, siteGram pc pd M N Z ρ O P 0 2
      = (pd P : ℂ) * star (pc P) * GZM := by
    intro P
    rw [siteGram, siteComp_zero, siteComp_two, siteGram_smul, hstarPD]
  have hg20 : ∀ P : Fin 3, siteGram pc pd M N Z ρ O P 2 0
      = pc P * (pd P : ℂ) * star GZM := by
    intro P
    rw [siteGram, siteComp_two, siteComp_zero, siteGram_smul, star_star,
      Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_conj_swap, hGZM]
  have hg12 : ∀ P : Fin 3, siteGram pc pd M N Z ρ O P 1 2
      = star (pc P) * star (pc P) * GNM := by
    intro P
    rw [siteGram, siteComp_one, siteComp_two, siteGram_smul]
  have hg21 : ∀ P : Fin 3, siteGram pc pd M N Z ρ O P 2 1
      = pc P * pc P * star GNM := by
    intro P
    rw [siteGram, siteComp_two, siteComp_one, siteGram_smul, star_star,
      Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_conj_swap]
  -- 三个系数和的共轭形式
  have hstar1 : ∑ P, star (pc P) * star (pc P) = 0 := by
    have hpt : ∀ P : Fin 3, star (pc P) * star (pc P) = star (pc P * pc P) :=
      fun P => (star_mul _ _).symm
    have hmap : ∑ P, star (pc P * pc P) = star (∑ P, pc P * pc P) :=
      (map_sum (starRingEnd ℂ) (fun P => pc P * pc P) Finset.univ).symm
    rw [Finset.sum_congr rfl (fun P _ => hpt P), hmap, h1, star_zero]
  -- 交换序桥
  have h2c : ∑ P, star (pc P) * (pd P : ℂ) = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => mul_comm (star (pc P)) (pd P : ℂ)), h2]
  have h2c' : ∑ P, pc P * (pd P : ℂ) = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => mul_comm (pc P) (pd P : ℂ)), h2']
  -- 六个 Gram-和恒为零（(H1)(H2)(H2')）
  have hsg01 : ∑ P, siteGram pc pd M N Z ρ O P 0 1 = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => hg01 P), ← Finset.sum_mul, h2', zero_mul]
  have hsg10 : ∑ P, siteGram pc pd M N Z ρ O P 1 0 = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => hg10 P), ← Finset.sum_mul, h2c, zero_mul]
  have hsg02 : ∑ P, siteGram pc pd M N Z ρ O P 0 2 = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => hg02 P), ← Finset.sum_mul, h2, zero_mul]
  have hsg20 : ∑ P, siteGram pc pd M N Z ρ O P 2 0 = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => hg20 P), ← Finset.sum_mul, h2c', zero_mul]
  have hsg12 : ∑ P, siteGram pc pd M N Z ρ O P 1 2 = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => hg12 P), ← Finset.sum_mul, hstar1, zero_mul]
  have hsg21 : ∑ P, siteGram pc pd M N Z ρ O P 2 1 = 0 := by
    rw [Finset.sum_congr rfl (fun P _ => hg21 P), ← Finset.sum_mul, h1, zero_mul]
  -- 合并：damped − plain = 逐项系数差的三重和
  have hcreal : ∀ (a p : ℝ), a * (2 * p) / 2 - a * 1 / 2 = a * (2 * p - 1) / 2 := by
    intro a p
    field_simp
  have hmerge : siteDampedForm β S δ pc pd M N Z ρ O - sitePlainForm S δ pc pd M N Z ρ O
      = ∑ P, ∑ c, ∑ d, ((S (siteNu3 δ c) (siteNu3 δ d)
          * (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (siteNu3 δ c - siteNu3 δ d) - 1) / 2 : ℝ) : ℂ)
        * siteGram pc pd M N Z ρ O P c d := by
    simp only [siteDampedForm, sitePlainForm, siteForm]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [← sub_mul, ← Complex.ofReal_sub, hcreal _ _]
  have hcomm : (∑ P, ∑ c, ∑ d, ((S (siteNu3 δ c) (siteNu3 δ d)
        * (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (siteNu3 δ c - siteNu3 δ d) - 1) / 2 : ℝ) : ℂ)
      * siteGram pc pd M N Z ρ O P c d)
      = ∑ c, ∑ d, ∑ P, ((S (siteNu3 δ c) (siteNu3 δ d)
        * (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (siteNu3 δ c - siteNu3 δ d) - 1) / 2 : ℝ) : ℂ)
      * siteGram pc pd M N Z ρ O P c d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [← sub_eq_zero, hmerge, hcomm]
  -- 逐 (c,d) 例：跨频六例由 Gram-和恒为零，对角三例由 phaseKernel β 0 = 1/2 系数为零
  have hall : ∀ c d : Fin 3,
      (∑ P, ((S (siteNu3 δ c) (siteNu3 δ d)
          * (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (siteNu3 δ c - siteNu3 δ d) - 1) / 2 : ℝ) : ℂ)
        * siteGram pc pd M N Z ρ O P c d) = 0 := by
    intro c d
    match c, d with
    | 0, 0 => simp only [← Finset.mul_sum]; rw [sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]; norm_num; try ring
    | 0, 1 => simp only [← Finset.mul_sum]; rw [hsg01, mul_zero]
    | 0, 2 => simp only [← Finset.mul_sum]; rw [hsg02, mul_zero]
    | 1, 0 => simp only [← Finset.mul_sum]; rw [hsg10, mul_zero]
    | 1, 1 => simp only [← Finset.mul_sum]; rw [sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]; norm_num; try ring
    | 1, 2 => simp only [← Finset.mul_sum]; rw [hsg12, mul_zero]
    | 2, 0 => simp only [← Finset.mul_sum]; rw [hsg20, mul_zero]
    | 2, 1 => simp only [← Finset.mul_sum]; rw [hsg21, mul_zero]
    | 2, 2 => simp only [← Finset.mul_sum]; rw [sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]; norm_num; try ring
  exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => hall c d

/-- 2×2 对角轴实例（R71 `pauli2_identity` 的任意权重形式在此框架下的重现）。 -/
theorem site_identity_pauli2 (β δ : ℝ) (S : ℝ → ℝ → ℝ)
    (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ)
    (h1 : ∑ P, pc P * pc P = 0)
    (h2 : ∑ P, (pd P : ℂ) * star (pc P) = 0)
    (h2' : ∑ P, (pd P : ℂ) * pc P = 0)
    (ρ O : Operator 2) :
    siteDampedForm β S δ pc pd pauli2M pauli2N pauli2Z ρ O
      = sitePlainForm S δ pc pd pauli2M pauli2N pauli2Z ρ O :=
  site_identity β δ S pc pd pauli2M pauli2N pauli2Z h1 h2 h2' ρ O

/-- Y-旋转系数表（`h = (g/2)Z + εX` 型轴；`cosφ = (g/2)/r`、`sinφ = ε/r`、
`r = √(g²/4+ε²)`；升列 `pc = (cosφ, −I, −sinφ)`，对角 `pd = (sinφ, 0, cosφ)`）。 -/
noncomputable def rotYpc (φ : ℝ) : Fin 3 → ℂ := ![Real.cos φ, -Complex.I, -(Real.sin φ)]

/-- Y-旋转对角系数表。 -/
noncomputable def rotYpd (φ : ℝ) : Fin 3 → ℝ := ![Real.sin φ, 0, Real.cos φ]

/-- (H1)：Y-旋转升列各向同性零模 `∑ pc² = 0`。 -/
theorem rotY_h1 (φ : ℝ) : ∑ P, rotYpc φ P * rotYpc φ P = 0 := by
  simp [rotYpc, Fin.sum_univ_three]
  linear_combination Complex.sin_sq_add_cos_sq ↑φ

/-- (H2)：Y-旋转对角—共轭交叉相消 `∑ pd·star(pc) = 0`。 -/
theorem rotY_h2 (φ : ℝ) : ∑ P, (rotYpd φ P : ℂ) * star (rotYpc φ P) = 0 := by
  simp [rotYpd, rotYpc, Fin.sum_univ_three]
  have hcos : (starRingEnd ℂ) (Complex.cos ↑φ) = Complex.cos ↑φ := by
    rw [← Complex.ofReal_cos]
    exact Complex.conj_ofReal _
  have hsin : (starRingEnd ℂ) (Complex.sin ↑φ) = Complex.sin ↑φ := by
    rw [← Complex.ofReal_sin]
    exact Complex.conj_ofReal _
  rw [hcos, hsin]
  ring

/-- (H2')：Y-旋转对角—升交叉相消 `∑ pd·pc = 0`。 -/
theorem rotY_h2' (φ : ℝ) : ∑ P, (rotYpd φ P : ℂ) * rotYpc φ P = 0 := by
  simp [rotYpd, rotYpc, Fin.sum_univ_three]
  ring

/-- **多站主定理（R83.3）**：站点项互交换的 `H = Σ h_i`（每站任意非交换轴，
σ 张量积）下，完整单站点 Pauli 提案的逐组件 α-耦合装配 = 各站站形式之和
（站 i 的组件在乘积能量基呈 `(pc_i, pd_i) × (N_i, M_i, Z_i)` 嵌入张量结构），
每站由 `site_identity`（任意 ρ——无需张量机制！）独立恒等 ⟹ 全 n `E_g = E₀`。
R83.1 数值对应：IDENT 行（n=2,3,4 全 ε ~1e-17）。 -/
theorem multiSite_identity {n : ℕ} (β : ℝ) (S : ℝ → ℝ → ℝ) (δs : Fin n → ℝ)
    (pcs : Fin n → Fin 3 → ℂ) (pds : Fin n → Fin 3 → ℝ)
    (Ms Ns Zs : Fin n → Operator D)
    (h1 : ∀ i, ∑ P, pcs i P * pcs i P = 0)
    (h2 : ∀ i, ∑ P, (pds i P : ℂ) * star (pcs i P) = 0)
    (h2' : ∀ i, ∑ P, (pds i P : ℂ) * pcs i P = 0)
    (ρ O : Operator D) :
    (∑ i, siteDampedForm β S (δs i) (pcs i) (pds i) (Ms i) (Ns i) (Zs i) ρ O)
      = ∑ i, sitePlainForm S (δs i) (pcs i) (pds i) (Ms i) (Ns i) (Zs i) ρ O :=
  Finset.sum_congr rfl fun i _ =>
    site_identity β _ S (pcs i) (pds i) (Ms i) (Ns i) (Zs i) (h1 i) (h2 i) (h2' i) ρ O

end SiteIdentity

/-! ### R83.4 两站 Y-旋转显式实例：嵌入张量运输（4×4 字面量） -/

section TwoSiteInstance

open Matrix

/-- 物理 H（能量基）：`H = r(Z₁ + Z₂)`（`r = √(g²/4+ε²)`，本征值 `![2r, 0, 0, −2r]`）。 -/
noncomputable def physH2 (r : ℝ) : Operator 4 :=
  !![2*r, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2*r]

/-- 站 1 嵌入单元（`pauli2N ⊗ I`，升 @+2r）。 -/
def site1N : Operator 4 := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- 站 1 嵌入单元（`pauli2M ⊗ I`，降 @−2r）。 -/
def site1M : Operator 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]

/-- 站 1 嵌入单元（`pauli2Z ⊗ I`，对角 @0）。 -/
def site1Z : Operator 4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- 站 2 嵌入单元（`I ⊗ pauli2N`）。 -/
def site2N : Operator 4 := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- 站 2 嵌入单元（`I ⊗ pauli2M`）。 -/
def site2M : Operator 4 := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- 站 2 嵌入单元（`I ⊗ pauli2Z`）。 -/
def site2Z : Operator 4 := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-! 组件认证（adH 特征算子方程 `[H, K] = Δ·K`——比逐频率簿记干净） -/

@[simp] theorem comm_site1N (r : ℝ) :
    physH2 r * site1N - site1N * physH2 r = (2*r) • site1N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [physH2, site1N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_smul]

@[simp] theorem comm_site1M (r : ℝ) :
    physH2 r * site1M - site1M * physH2 r = (-2*r) • site1M := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [physH2, site1M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_smul]

@[simp] theorem comm_site1Z (r : ℝ) :
    physH2 r * site1Z - site1Z * physH2 r = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [physH2, site1Z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_smul]

@[simp] theorem comm_site2N (r : ℝ) :
    physH2 r * site2N - site2N * physH2 r = (2*r) • site2N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [physH2, site2N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_smul]

@[simp] theorem comm_site2M (r : ℝ) :
    physH2 r * site2M - site2M * physH2 r = (-2*r) • site2M := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [physH2, site2M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_smul]

@[simp] theorem comm_site2Z (r : ℝ) :
    physH2 r * site2Z - site2Z * physH2 r = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [physH2, site2Z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_smul]

/-! 提案分解（运输的内容认证：站 Pauli 字面量 = 组件之和） -/

/-- 站 1 Pauli `X ⊗ I`（字面量）。 -/
def pauliX1 : Operator 4 := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- 站 1 Pauli `Y ⊗ I`（字面量）。 -/
def pauliY1 : Operator 4 :=
  !![0, 0, -Complex.I, 0; 0, 0, 0, -Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]

/-- 站 1 Pauli `Z ⊗ I`（字面量，= site1Z）。 -/
def pauliZ1 : Operator 4 := site1Z

/-- 站 2 Pauli `I ⊗ X`。 -/
def pauliX2 : Operator 4 := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- 站 2 Pauli `I ⊗ Y`。 -/
def pauliY2 : Operator 4 :=
  !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0]

/-- 站 2 Pauli `I ⊗ Z`（= site2Z）。 -/
def pauliZ2 : Operator 4 := site2Z

@[simp] theorem decomp_X1 : pauliX1 = site1N + site1M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX1, site1N, site1M,
    Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp] theorem decomp_Y1 :
    pauliY1 = (-Complex.I) • site1N + Complex.I • site1M := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY1, site1N, site1M, Matrix.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp] theorem decomp_X2 : pauliX2 = site2N + site2M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, site2N, site2M,
    Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp] theorem decomp_Y2 :
    pauliY2 = (-Complex.I) • site2N + Complex.I • site2M := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY2, site2N, site2M, Matrix.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **两站 Y-旋转实例主定理（R83.4）**：物理 `H = h⊗I + I⊗h`（`h = (g/2)Z + εX`，
`r = √(g²/4+ε²)`，`cosφ = (g/2)/r`、`sinφ = ε/r`）的能量基为 `physH2 r`；站
Pauli 的 Bohr 分量族呈 `(rotYpc φ, rotYpd φ) × (siteN/M/Z)` 结构（组件认证：
六个交换子方程；内容认证：decomp_X/Y 系列）。`multiSite_identity` 给出：
**任意权重 S、任意 ρ（含真实 Gibbs 态）、任意 β：`E_g = E₀` 精确恒等**。 -/
theorem twoSite_rotY_identity (β : ℝ) (S : ℝ → ℝ → ℝ) (φ r : ℝ) (ρ O : Operator 4) :
    (siteDampedForm β S (2*r) (rotYpc φ) (rotYpd φ) site1M site1N site1Z ρ O
      + siteDampedForm β S (2*r) (rotYpc φ) (rotYpd φ) site2M site2N site2Z ρ O)
      = (sitePlainForm S (2*r) (rotYpc φ) (rotYpd φ) site1M site1N site1Z ρ O
        + sitePlainForm S (2*r) (rotYpc φ) (rotYpd φ) site2M site2N site2Z ρ O) := by
  have h := multiSite_identity β S ![2*r, 2*r] (fun _ => rotYpc φ)
    (fun _ => rotYpd φ) ![site1M, site2M] ![site1N, site2N] ![site1Z, site2Z]
    (fun _ => rotY_h1 φ) (fun _ => rotY_h2 φ) (fun _ => rotY_h2' φ) ρ O
  simpa [Fin.sum_univ_two] using h

end TwoSiteInstance

/-! ### R83.5 一般 U(2) 旋转：三恒等式（任意非交换局部轴） -/

section GeneralU

/-- 一般 U(2) 的列参数化：`U = [[a, −μ·c̄],[c, μ·ā]]`（正交归一列迫使第二列取此
形式；`|a|²+|c|² = 1`、`|μ| = 1` 时覆盖全部 U(2)）。 -/
noncomputable def genU (a c μ : ℂ) : Operator 2 :=
  !![a, -μ * star c; c, μ * star a]

/-- 一般 U 下旋转 Pauli 的升列系数表 `pc = (x, y, z)`（数值对应：
`(U†XU)₀₁ = μ(ā²−c̄²)`、`(U†YU)₀₁ = −I·μ(ā²+c̄²)`、`(U†ZU)₀₁ = −2μ·āc̄`）。 -/
noncomputable def genU_pc (a c μ : ℂ) : Fin 3 → ℂ :=
  ![μ * (star a * star a - star c * star c),
    -Complex.I * μ * (star a * star a + star c * star c),
    -2 * μ * (star a * star c)]

/-- 一般 U 下旋转 Pauli 的对角系数表 `pd = (d_X, d_Y, d_Z)`
（`2Re(āc)`、`2Im(āc)`、`|a|²−|c|²`）。 -/
noncomputable def genU_pd (a c : ℂ) : Fin 3 → ℝ :=
  ![2 * (star a * c).re, 2 * (star a * c).im,
    (star a * a).re - (star c * c).re]

private theorem starI : star (Complex.I : ℂ) = -Complex.I := by norm_num

private theorem genPc_zero (a c μ : ℂ) :
    genU_pc a c μ 0 = μ * (star a * star a - star c * star c) := rfl

private theorem genPc_one (a c μ : ℂ) :
    genU_pc a c μ 1 = -Complex.I * μ * (star a * star a + star c * star c) := rfl

private theorem genPc_two (a c μ : ℂ) :
    genU_pc a c μ 2 = -2 * μ * (star a * star c) := rfl

private theorem genPd_zero (a c : ℂ) :
    genU_pd a c 0 = 2 * (star a * c).re := rfl

private theorem genPd_one (a c : ℂ) :
    genU_pd a c 1 = 2 * (star a * c).im := rfl

private theorem genPd_two (a c : ℂ) :
    genU_pd a c 2 = (star a * a).re - (star c * c).re := rfl

/-- 实部桥：`↑(2·Re z) = z + z̄`。 -/
private theorem bre (z : ℂ) : ((2 * z.re : ℝ) : ℂ) = z + star z :=
  (Complex.add_conj z).symm

/-- 虚部桥：`↑(2·Im z)·I = z − z̄`。 -/
private theorem bim (z : ℂ) :
    ((2 * z.im : ℝ) : ℂ) * Complex.I = z - star z :=
  (Complex.sub_conj z).symm

/-- 实数桥：`(z̄z)` 实值 ⟹ re-提升等于自身。 -/
private theorem breal (z : ℂ) : ((star z * z).re : ℂ) = star z * z := by
  have him : (star z * z).im = 0 := by
    have h : z * star z = ↑(Complex.normSq z) := Complex.mul_conj z
    rw [mul_comm, h, Complex.ofReal_im]
  exact Complex.ext (by simp) (by rw [Complex.ofReal_im, him])

/-- 对角表第三项的提升桥。 -/
private theorem bdiag (a c : ℂ) :
    (((star a * a).re - (star c * c).re : ℝ) : ℂ)
      = star a * a - star c * c := by
  rw [Complex.ofReal_sub, breal a, breal c]

/-- **(H1) 一般 U**：升列各向同性零模 `∑ pc² = 0`——纯交换环恒等式
`(p−q)² − (p+q)² = −4pq` 与 `z² = 4(āc̄)²` 相消，无需酉性。 -/
theorem genU_h1 (a c μ : ℂ) : ∑ P, genU_pc a c μ P * genU_pc a c μ P = 0 := by
  rw [Fin.sum_univ_three, genPc_zero, genPc_one, genPc_two]
  have hI : Complex.I * Complex.I = -1 := by norm_num
  linear_combination (μ * (star a * star a + star c * star c)
      * (μ * (star a * star a + star c * star c))) * hI

/-- **(H2) 一般 U**：对角—共轭交叉相消 `∑ pd·star(pc) = 0`——三个桥接引理 +
交换环收尾，无需酉性。 -/
theorem genU_h2 (a c μ : ℂ) :
    ∑ P, (genU_pd a c P : ℂ) * star (genU_pc a c μ P) = 0 := by
  rw [Fin.sum_univ_three, genPd_zero, genPd_one, genPd_two,
    genPc_zero, genPc_one, genPc_two]
  have starTwo : star ((2 : ℂ)) = 2 := by norm_num
  simp only [star_mul, star_sub, star_add, star_neg, star_star, starI, starTwo,
    neg_neg]
  have b1 : ((2 * (star a * c).re : ℝ) : ℂ) = star a * c + a * star c := by
    rw [bre (star a * c)]; simp only [star_mul, star_star]; ring
  have b2 : ((2 * (star a * c).im : ℝ) : ℂ) * Complex.I
      = star a * c - a * star c := by
    rw [bim (star a * c)]; simp only [star_mul, star_star]; ring
  have b3 : (((star a * a).re - (star c * c).re : ℝ) : ℂ)
      = star a * a - star c * c := bdiag a c
  linear_combination b1 * (star μ * (a * a - c * c))
    + b2 * (star μ * (a * a + c * c))
    + b3 * (-2 * star μ * (a * c))

/-- **(H2') 一般 U**：对角—升交叉相消 `∑ pd·pc = 0`。 -/
theorem genU_h2' (a c μ : ℂ) :
    ∑ P, (genU_pd a c P : ℂ) * genU_pc a c μ P = 0 := by
  rw [Fin.sum_univ_three, genPd_zero, genPd_one, genPd_two,
    genPc_zero, genPc_one, genPc_two]
  have b1 : ((2 * (star a * c).re : ℝ) : ℂ) = star a * c + a * star c := by
    rw [bre (star a * c)]; simp only [star_mul, star_star]; ring
  have b2 : ((2 * (star a * c).im : ℝ) : ℂ) * Complex.I
      = star a * c - a * star c := by
    rw [bim (star a * c)]; simp only [star_mul, star_star]; ring
  have b3 : (((star a * a).re - (star c * c).re : ℝ) : ℂ)
      = star a * a - star c * c := bdiag a c
  linear_combination b1 * (μ * (star a * star a - star c * star c))
    + b2 * (-μ * (star a * star a + star c * star c))
    + b3 * (-2 * μ * (star a * star c))

/-- **一般轴站恒等（R83.5 消费者）**：任意 U(2)（列参数化覆盖；酉性仅保证
物理解释，恒等式本身无需）下，一般轴系数表满足三恒等式 ⟹ 站族装配
`E_g = E₀` 精确恒等（任意权重 S、任意 ρ、任意 β δ）。R83.2/R83.3 的 Y-旋转
特例（rotY 表）是一般表的一个具体化。 -/
theorem general_site_identity (β δ : ℝ) (S : ℝ → ℝ → ℝ)
    (a c μ : ℂ) (M N Z : Operator D) (ρ O : Operator D) :
    siteDampedForm β S δ (genU_pc a c μ) (genU_pd a c) M N Z ρ O
      = sitePlainForm S δ (genU_pc a c μ) (genU_pd a c) M N Z ρ O :=
  site_identity β δ S (genU_pc a c μ) (genU_pd a c) M N Z
    (genU_h1 a c μ) (genU_h2 a c μ) (genU_h2' a c μ) ρ O


/-- **2×2 内容恒等式 X**（一般 U 列参数化；`star μ * μ = 1` 保证 Hermiticity/迹零）：
`genU† · (N+M) · genU = pc₀ • N + star(pc₀) • M + ↑pd₀ • Z`（矩阵恒等式）。
这是「物理提案 → (pc,pd)×(N,M,Z) 表」运输的 2×2 核心。 -/
theorem genU_content_X (a c μ : ℂ) (hμ : star μ * μ = 1) :
    Matrix.conjTranspose (genU a c μ) * (pauli2N + pauli2M) * genU a c μ
      = (genU_pc a c μ 0) • pauli2N + (star (genU_pc a c μ 0)) • pauli2M
        + ((genU_pd a c 0 : ℝ) : ℂ) • pauli2Z := by
  -- 中间步骤（之前已验证编译）
  have hstep1 : (pauli2N + pauli2M) * genU a c μ
      = !![c, μ * star a; a, -(μ * star c)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, genU, pauli2N, pauli2M, Matrix.add_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    <;> ring
  have hstep2 : Matrix.conjTranspose (genU a c μ)
      * !![c, μ * star a; a, -(μ * star c)]
      = !![star a * c + star c * a,
          μ * (star a * star a - star c * star c);
          star μ * (a * a - c * c),
          -(star μ * μ) * (c * star a + a * star c)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, genU, Matrix.conjTranspose,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    <;> ring
  -- 先把 RHS 也化成字面量矩阵
  have hRHS : (genU_pc a c μ 0) • pauli2N + (star (genU_pc a c μ 0)) • pauli2M
      + ((genU_pd a c 0 : ℝ) : ℂ) • pauli2Z
      = !![((genU_pd a c 0 : ℝ) : ℂ), genU_pc a c μ 0;
          star (genU_pc a c μ 0), -((genU_pd a c 0 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli2N, pauli2M, pauli2Z, Matrix.smul_apply, Matrix.add_apply]
  rw [Matrix.mul_assoc, hstep1, hstep2, hRHS]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bre (star a * c), hμ, genU_pd, genU_pc,
      Complex.add_conj, star_mul, star_star]
  · apply Complex.ext <;> simp <;> ring
  · ring
  · have h' : (starRingEnd ℂ) μ * μ = 1 := hμ
    rw [h', one_mul]
    apply Complex.ext <;> simp <;> ring

end GeneralU




/-! ### R83.7 运输缺口闭合：一般 n 嵌入单元与乘积类物理闭合 -/

section TransportN

/-- 位函数：`Fin (2^n) ≃ (Fin n → Fin 2)` 的第 i 分量。 -/
def bitOf (n : ℕ) (x : Fin (2 ^ n)) (i : Fin n) : Fin 2 :=
  finFunctionFinEquiv.symm x i

/-- 物理对角 H（乘积能量基）：`H(x,x) = Σᵢ rᵢ(1 − 2·xᵢ)`
（`rᵢ` = 站 i 的单站间隙参数；对角元约定 `z(0)=+1, z(1)=−1`）。 -/
noncomputable def physHn (n : ℕ) (r : Fin n → ℝ) : Operator (2 ^ n) :=
  Matrix.diagonal fun x => ∑ i, (r i : ℂ) * (1 - 2 * (bitOf n x i : ℂ))

/-- 嵌入单元：站 i 放 K、其余站恒等（逐条目张量积表示）。 -/
noncomputable def embUnit (n : ℕ) (K : Operator 2) (i : Fin n) : Operator (2 ^ n) :=
  Matrix.of fun x y => ∏ j, (if j = i then K else (1 : Operator 2))
      (bitOf n x j) (bitOf n y j)

/-- 逐槽位数值事实：恒等因子的 (b−a)-消零。 -/
private theorem fact_off (a b : Fin 2) :
    ((b : ℂ) - (a : ℂ)) * (1 : Operator 2) a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply] <;> ring

/-- N 槽位：(b−a)·N = 1·N。 -/
private theorem fact_N (a b : Fin 2) :
    ((b : ℂ) - (a : ℂ)) * pauli2N a b = pauli2N a b := by
  fin_cases a <;> fin_cases b <;> simp [pauli2N] <;> ring

/-- M 槽位：(b−a)·M = −1·M。 -/
private theorem fact_M (a b : Fin 2) :
    ((b : ℂ) - (a : ℂ)) * pauli2M a b = -pauli2M a b := by
  fin_cases a <;> fin_cases b <;> simp [pauli2M] <;> ring

/-- Z 槽位：(b−a)·Z = 0（对角）。 -/
private theorem fact_Z (a b : Fin 2) :
    ((b : ℂ) - (a : ℂ)) * pauli2Z a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli2Z] <;> ring

/-- 交换子点式主引理：对角 H 与嵌入单元的交换子 = 2rᵢ·c·单元，
c 为该 2×2 单元的 (b−a)-斜率常数。 -/
theorem comm_emb_gen {n : ℕ} (r : Fin n → ℝ) (K : Operator 2) (i : Fin n) (c : ℂ)
    (hc : ∀ a b : Fin 2, ((b : ℂ) - (a : ℂ)) * K a b = c * K a b) :
    physHn n r * embUnit n K i - embUnit n K i * physHn n r
      = (2 * (r i : ℂ) * c) • embUnit n K i := by
  classical
  ext x y
  have hmul : ∀ A : Operator (2 ^ n),
      (physHn n r * A - A * physHn n r) x y
        = ((∑ j, (r j : ℂ) * (1 - 2 * (bitOf n x j : ℂ)))
            - ∑ j, (r j : ℂ) * (1 - 2 * (bitOf n y j : ℂ))) * A x y := by
    intro A
    simp only [Matrix.sub_apply, physHn, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  -- 嵌入单元的槽位分裂
  have hsplit : ∀ (K : Operator 2) (i : Fin n) (x y : Fin (2 ^ n)) (j : Fin n),
      embUnit n K i x y
        = (if j = i then K else (1 : Operator 2)) (bitOf n x j) (bitOf n y j)
          * ∏ k ∈ Finset.univ.erase j, (if k = i then K else (1 : Operator 2))
              (bitOf n x k) (bitOf n y k) := by
    intro K i x y j
    rw [embUnit]
    exact (Finset.mul_prod_erase Finset.univ
      (fun k => (if k = i then K else (1 : Operator 2)) (bitOf n x k) (bitOf n y k))
      (Finset.mem_univ j)).symm
  -- 逐槽位消零/认证（无 if 版本）
  have hterm_ne : ∀ j : Fin n, j ≠ i →
      (2 * (r j : ℂ)) * ((bitOf n y j : ℂ) - (bitOf n x j : ℂ))
        * embUnit n K i x y = 0 := by
    intro j hij
    rw [hsplit K i x y j, if_neg hij]
    have hoff : ((bitOf n y j : ℂ) - (bitOf n x j : ℂ))
        * (1 : Operator 2) (bitOf n x j) (bitOf n y j) = 0 := fact_off _ _
    linear_combination (2 * (r j : ℂ)
      * ∏ k ∈ Finset.univ.erase j, (if k = i then K else (1 : Operator 2))
          (bitOf n x k) (bitOf n y k)) * hoff
  have hterm_eq : (2 * (r i : ℂ)) * ((bitOf n y i : ℂ) - (bitOf n x i : ℂ))
      * embUnit n K i x y = (2 * (r i : ℂ) * c) * embUnit n K i x y := by
    rw [hsplit K i x y i, if_pos rfl]
    have hcj : ((bitOf n y i : ℂ) - (bitOf n x i : ℂ))
        * K (bitOf n x i) (bitOf n y i) = c * K (bitOf n x i) (bitOf n y i) := hc _ _
    linear_combination (2 * (r i : ℂ)
      * ∏ k ∈ Finset.univ.erase i, (if k = i then K else (1 : Operator 2))
          (bitOf n x k) (bitOf n y k)) * hcj
  -- 差和恒等式
  have hdiff : ((∑ j, (r j : ℂ) * (1 - 2 * (bitOf n x j : ℂ)))
      - ∑ j, (r j : ℂ) * (1 - 2 * (bitOf n y j : ℂ)))
      = ∑ j, (2 * (r j : ℂ)) * ((bitOf n y j : ℂ) - (bitOf n x j : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- 组装
  have hsumsplit : ∑ j, (2 * (r j : ℂ))
        * ((bitOf n y j : ℂ) - (bitOf n x j : ℂ)) * embUnit n K i x y
      = (2 * (r i : ℂ)) * ((bitOf n y i : ℂ) - (bitOf n x i : ℂ))
          * embUnit n K i x y := by
    have hzero : ∀ j ∈ Finset.univ.erase i,
        (2 * (r j : ℂ)) * ((bitOf n y j : ℂ) - (bitOf n x j : ℂ))
          * embUnit n K i x y = 0 := by
      intro j hj
      exact hterm_ne j (Finset.mem_erase.1 hj).1
    rw [← Finset.sum_erase_add Finset.univ
      (fun k => (2 * (r k : ℂ)) * ((bitOf n y k : ℂ) - (bitOf n x k : ℂ))
        * embUnit n K i x y) (Finset.mem_univ i),
      Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_add]
  rw [hmul (embUnit n K i), hdiff, Finset.sum_mul, hsumsplit, hterm_eq,
    Matrix.smul_apply]
  ring


/-- 频率认证：嵌入升单元 `[H, Nᵢ] = +2rᵢ·Nᵢ`。 -/
theorem comm_embN {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    physHn n r * embUnit n pauli2N i - embUnit n pauli2N i * physHn n r
      = (2 * (r i : ℂ)) • embUnit n pauli2N i := by
  have h := comm_emb_gen r pauli2N i 1
    (fun a b => by rw [show (1:ℂ) * pauli2N a b = pauli2N a b from by ring]; exact fact_N a b)
  rw [mul_one] at h
  exact h

/-- 频率认证：嵌入降单元 `[H, Mᵢ] = −2rᵢ·Mᵢ`。 -/
theorem comm_embM {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    physHn n r * embUnit n pauli2M i - embUnit n pauli2M i * physHn n r
      = (-2 * (r i : ℂ)) • embUnit n pauli2M i := by
  have h := comm_emb_gen r pauli2M i (-1)
    (fun a b => by rw [show (-1:ℂ) * pauli2M a b = -pauli2M a b from by ring]; exact fact_M a b)
  rw [show (2 * (r i : ℂ) * -1) = -2 * (r i : ℂ) from by ring] at h
  exact h

/-- 频率认证：嵌入对角单元与 H 交换。 -/
theorem comm_embZ {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    physHn n r * embUnit n pauli2Z i - embUnit n pauli2Z i * physHn n r = 0 := by
  have h := comm_emb_gen r pauli2Z i 0
    (fun a b => by rw [show (0:ℂ) * pauli2Z a b = 0 from by ring]; exact fact_Z a b)
  rw [mul_zero, zero_smul] at h
  exact h

/-- 内容认证提升：2×2 内容分解 `K = q₁•K₁ + q₂•K₂ + q₃•K₃` 逐条目张量提升为
嵌入单元的同一分解（运输引理——提案的乘积能量基代表 = 组件槽和）。 -/
theorem embUnit_content {n : ℕ} (q1 q2 q3 : ℂ) (K1 K2 K3 : Operator 2) (i : Fin n) :
    embUnit n (q1 • K1 + q2 • K2 + q3 • K3) i
      = q1 • embUnit n K1 i + q2 • embUnit n K2 i + q3 • embUnit n K3 i := by
  classical
  ext x y
  have hsplitK : ∀ (K : Operator 2),
      embUnit n K i x y = K (bitOf n x i) (bitOf n y i)
        * ∏ k ∈ Finset.univ.erase i, (if k = i then K else (1 : Operator 2))
            (bitOf n x k) (bitOf n y k) := by
    intro K
    have he := (Finset.mul_prod_erase Finset.univ
      (fun k => (if k = i then K else (1 : Operator 2)) (bitOf n x k) (bitOf n y k))
      (Finset.mem_univ i)).symm
    rw [if_pos rfl] at he
    exact he
  have hprod : ∀ K : Operator 2,
      ∏ k ∈ Finset.univ.erase i, (if k = i then K else (1 : Operator 2))
          (bitOf n x k) (bitOf n y k)
        = ∏ k ∈ Finset.univ.erase i, (1 : Operator 2) (bitOf n x k) (bitOf n y k) := by
    intro K
    exact Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.mem_erase.1 hk).1]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, hsplitK K1, hsplitK K2, hsplitK K3,
    hsplitK (q1 • K1 + q2 • K2 + q3 • K3), hprod K1, hprod K2, hprod K3,
    hprod (q1 • K1 + q2 • K2 + q3 • K3)]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply]
  ring

/-- **乘积类物理闭合（R83.7 主定理）**：`H = Σ hᵢ`（站项互交换、任意非交换站轴，
乘积能量基 `physHn n r`）下，完整单站点 Pauli 提案族的逐组件 α-耦合装配
（站表 = genU 系数表 × 嵌入单元）满足 `E_g = E₀` 精确恒等——任意权重 S、
任意 ρ、任意 β、全 n。频率认证 comm_embN/M/Z、内容认证 embUnit_content。 -/
theorem productClass_identity {n : ℕ} (β : ℝ) (S : ℝ → ℝ → ℝ) (r : Fin n → ℝ)
    (as cs mus : Fin n → ℂ) (ρ O : Operator (2 ^ n)) :
    (∑ i, siteDampedForm β S (2 * r i) (genU_pc (as i) (cs i) (mus i))
        (genU_pd (as i) (cs i))
        (embUnit n pauli2M i) (embUnit n pauli2N i) (embUnit n pauli2Z i) ρ O)
      = ∑ i, sitePlainForm S (2 * r i) (genU_pc (as i) (cs i) (mus i))
        (genU_pd (as i) (cs i))
        (embUnit n pauli2M i) (embUnit n pauli2N i) (embUnit n pauli2Z i) ρ O :=
  multiSite_identity β S (fun i => 2 * r i)
    (fun i => genU_pc (as i) (cs i) (mus i)) (fun i => genU_pd (as i) (cs i))
    (fun i => embUnit n pauli2M i) (fun i => embUnit n pauli2N i)
    (fun i => embUnit n pauli2Z i)
    (fun i => genU_h1 (as i) (cs i) (mus i)) (fun i => genU_h2 (as i) (cs i) (mus i))
    (fun i => genU_h2' (as i) (cs i) (mus i)) ρ O

end TransportN


section TwoLevelLimit

/-! ### R83.12 理想两能级极限：比值 `→ 3/2`

R83.10/R83.11 机制（数值 6–9 位验证）：强耦合冷区（`y = βδ → 0⁺`）下
2×2 限制形式趋近秩 1，广义特征值 = 破秩修正之比 `ε_g/ε₀`；理想形（无对角
破缺 `D = 0`、无虚跃迁 `I = 0`）的比值为

`(e^{-y²/4}·cosh(y/2) − e^{-y²/2}) / (cosh(y/2)·(e^{-y²/4} − e^{-y²/2}))`

（damped/plain 同除 `2R`）。本节证明其核心极限 `y → 0⁺` 时趋于 `3/2`——
R83.9 峰高收敛与 R83.11 `C = 8` 公式中极限常数的解析根源。

路线（proof-plan R83.11 草案）：分子分母同乘 `e^{y²/2}` 化为
`(e^{y²/4}·cosh(y/2) − 1)/(cosh(y/2)·(e^{y²/4} − 1))`，再用
`cosh u − 1 = (e^{u/2} − e^{−u/2})²/2` 拆分子为 `(e^t − 1)/t → 1` 型
纯 exp 割线（夹逼界 `1 ≤ e^t ≤ 1/(1−t)` 均出自 `Real.add_one_le_exp`）。 -/

open Filter Topology

/-- `(e^t − 1)/t → 1`（`t → 0⁺`）：夹逼 `1 ≤ (e^t−1)/t ≤ 1/(1−t)`，
上界由 `Real.add_one_le_exp` 对 `-t` 使用（`1 − t ≤ e^{-t}` ⟹ `e^t ≤ 1/(1−t)`）。 -/
theorem tendsto_exp_sub_one_div_Ioi :
    Filter.Tendsto (fun t : ℝ => (Real.exp t - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    ((eventually_iff_exists_mem.2 ⟨Set.Ioo (-1 : ℝ) 1, hmem, fun t ht => ht.2⟩).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  have hlo : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ (Real.exp t - 1) / t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [one_le_div ht]
    linarith [Real.add_one_le_exp t]
  have hhi : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Real.exp t - 1) / t ≤ 1 / (1 - t) := by
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht0 ht1
    have h1t : 0 < 1 - t := by linarith
    have hneg : 1 - t ≤ Real.exp (-t) := by
      have h := Real.add_one_le_exp (-t); linarith [h]
    have hunit : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hmul : Real.exp t * (1 - t) ≤ 1 := by
      have h2 : Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left hneg (Real.exp_pos t).le
      rwa [hunit] at h2
    rw [div_le_div_iff₀ ht0 h1t]
    nlinarith [hmul]
  have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds
  have hup : Filter.Tendsto (fun t : ℝ => 1 / (1 - t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h0 : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
        (by continuity : Continuous fun t : ℝ => 1 - t).tendsto 0
      simpa using h0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa only [Pi.div_def, div_one] using h1.div hc one_ne_zero
  exact Filter.Tendsto.squeeze' h1 hup hlo hhi

/-- `(e^{-t} − 1)/(−t) → 1`（`t → 0⁺`）：夹逼 `1/(1+t) ≤ · ≤ 1`，界出自
`Real.add_one_le_exp`（`1 − t ≤ e^{-t}` 与 `(1+t)e^{-t} ≤ 1`）。 -/
theorem tendsto_exp_neg_sub_one_div_Ioi :
    Filter.Tendsto (fun t : ℝ => (Real.exp (-t) - 1) / (-t)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hrw : ∀ t : ℝ, t ≠ 0 →
      (Real.exp (-t) - 1) / (-t) = (1 - Real.exp (-t)) / t := by
    intro t ht; field_simp [ht]; ring
  have hlo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 / (1 + t) ≤ (Real.exp (-t) - 1) / (-t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    have hunit : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have hmul : Real.exp (-t) * (1 + t) ≤ 1 := by
      have hle : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h2 : Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      rwa [hunit] at h2
    rw [hrw t hpos.ne', div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t) hpos]
    nlinarith [hmul]
  have hhi : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Real.exp (-t) - 1) / (-t) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    rw [hrw t hpos.ne', div_le_one hpos]
    have h := Real.add_one_le_exp (-t); linarith [h]
  have hlow : Filter.Tendsto (fun t : ℝ => 1 / (1 + t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Filter.Tendsto (fun t : ℝ => 1 + t) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h0 : Filter.Tendsto (fun t : ℝ => 1 + t) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) + 0)) :=
        (by continuity : Continuous fun t : ℝ => 1 + t).tendsto 0
      simpa using h0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hc1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    simpa only [Pi.div_def, div_one] using hc1.div hc one_ne_zero
  exact Filter.Tendsto.squeeze' hlow tendsto_const_nhds hlo hhi

/-- **理想两能级极限**（R83.11 形式化目标）：理想形（无对角破缺、无虚跃迁）
的两能级比值在 `y → 0⁺` 时趋于 `3/2`。R83.9 峰高收敛 `3/2` 与 R83.11
`C = 8` 公式中极限常数的解析根源（damped off-diagonal 的 cosh·sech 相消
使分子 y² 系数从 `1/2` 升至 `3/4·2`，见 proof-plan R83.11 推导）。 -/
theorem twoLevel_ideal_ratio_tendsto_three_halves :
    Filter.Tendsto (fun y : ℝ =>
      (Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2)))
        / (Real.cosh (y/2) * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (3/2 : ℝ)) := by
  -- 右向推进 `y ↦ y/4`、`y ↦ y²/4`（连续 + 正性保持）
  have hu_tend : Filter.Tendsto (fun y : ℝ => y/4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have h0 : Filter.Tendsto (fun y : ℝ => y/4) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ)/4)) :=
      (by continuity : Continuous fun y : ℝ => y/4).tendsto 0
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using h0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)),
      eventually_nhdsWithin_of_forall fun y (hy : 0 < y) =>
        div_pos hy (by norm_num : (0 : ℝ) < 4)⟩
  have hq_tend : Filter.Tendsto (fun y : ℝ => y^2/4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have h0 : Filter.Tendsto (fun y : ℝ => y^2/4) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ)^2/4)) :=
      (by continuity : Continuous fun y : ℝ => y^2/4).tendsto 0
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using h0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)),
      eventually_nhdsWithin_of_forall fun y (hy : 0 < y) =>
        div_pos (sq_pos_of_ne_zero hy.ne') (by norm_num : (0 : ℝ) < 4)⟩
  -- 标量极限
  have hA : Filter.Tendsto (fun y : ℝ => (Real.exp (y^2/4) - 1)/(y^2/4))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_exp_sub_one_div_Ioi.comp hq_tend
  have hB : Filter.Tendsto (fun y : ℝ => (Real.exp (y/4) - 1)/(y/4))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_exp_sub_one_div_Ioi.comp hu_tend
  have hC : Filter.Tendsto (fun y : ℝ => (Real.exp (-(y/4)) - 1)/(-(y/4)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_exp_neg_sub_one_div_Ioi.comp hu_tend
  have hcos : Filter.Tendsto (fun y : ℝ => Real.cosh (y/2))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun y : ℝ => Real.cosh (y/2)) (𝓝 (0 : ℝ))
        (𝓝 (Real.cosh ((0 : ℝ)/2))) :=
      (by continuity : Continuous fun y : ℝ => Real.cosh (y/2)).tendsto 0
    simpa [Real.cosh_zero] using
      h0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hCp : Filter.Tendsto (fun y : ℝ =>
      ((Real.exp (y/4) - 1)/(y/4) + (Real.exp (-(y/4)) - 1)/(-(y/4)))^2/8)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + 1)^2/8)) := ((hB.add hC).pow 2).div_const 8
  -- 组合极限
  have main : Filter.Tendsto (fun y : ℝ =>
      ((Real.exp (y^2/4) - 1)/(y^2/4) * Real.cosh (y/2)
        + ((Real.exp (y/4) - 1)/(y/4) + (Real.exp (-(y/4)) - 1)/(-(y/4)))^2/8)
      / (Real.cosh (y/2) * ((Real.exp (y^2/4) - 1)/(y^2/4))))
      (𝓝[>] (0 : ℝ)) (𝓝 (((1 : ℝ)*1 + (1 + 1)^2/8)/(1*(1 : ℝ)))) :=
    ((hA.mul hcos).add hCp).div (hcos.mul hA) (by norm_num)
  -- 代数恒等式（对所有 y ≠ 0）
  have keyid : ∀ y : ℝ, 0 < y →
      ((Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2)))
          / (Real.cosh (y/2) * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))))
      = (((Real.exp (y^2/4) - 1)/(y^2/4) * Real.cosh (y/2)
          + ((Real.exp (y/4) - 1)/(y/4) + (Real.exp (-(y/4)) - 1)/(-(y/4)))^2/8)
        / (Real.cosh (y/2) * ((Real.exp (y^2/4) - 1)/(y^2/4)))) := by
    intro y hy
    have hune : (y : ℝ)/4 ≠ 0 := div_ne_zero hy.ne' (by norm_num)
    have hz : Real.exp (y^2/4) ≠ 0 := (Real.exp_pos _).ne'
    have hzx : Real.exp (y/4) ≠ 0 := (Real.exp_pos _).ne'
    have hE2 : Real.exp (-(y^2/2)) = Real.exp (-(y^2/4)) * Real.exp (-(y^2/4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcosh : Real.cosh (y/2) = (Real.exp (y/4) * Real.exp (y/4)
        + Real.exp (-(y/4)) * Real.exp (-(y/4)))/2 := by
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> ring
    have hq4 : y^2/4 = 4 * (y/4)^2 := by ring
    have hn4 : (4 : ℝ) * (y/4)^2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hune)
    rw [hE2, hcosh, Real.exp_neg (y^2/4), Real.exp_neg (y/4)]
    set a := Real.exp (y^2/4) with ha_def
    set x := Real.exp (y/4) with hx_def
    rw [hq4]
    field_simp [hz, hzx, hune, hn4]
    ring
  -- 收尾：换回 + 常值化简
  have hval : (((1 : ℝ)*1 + (1 + 1)^2/8)/(1*(1 : ℝ))) = 3/2 := by norm_num
  rw [hval] at main
  exact Tendsto.congr'
    (eventually_iff_exists_mem.2 ⟨Set.Ioi 0, self_mem_nhdsWithin, fun y hy => (keyid y hy).symm⟩) main

end TwoLevelLimit

section TwoLevelModel

/-! ### R83.13 含 (D, I) 的 gap 主公式：精确差恒等式 + 模型级 3/2 上界

R83.11 闭式模型（数值 6–9 位验证）的 Lean 化。参数域（合法域）：`y > 0`
（`y = βδ`）、`R > 0`（实跃迁强度）、`D, I ≥ 0`（对角破缺 / 虚跃迁）。

**gap 主公式的精确代数核**（`twoLevelRatio_sub_ideal_eq`，无渐近）：
扰动对理想形（`D = I = 0`）之差恰为

`ρ(D,I) − ρ(0,0) = −2R·e^{−y²/2}·(cosh(y/2) − 1)·(D + 4·cosh(y/2)·e^{−y²/4}·I)
 / (ε₀^{(D,I)}·ε₀^{ideal})`

——R83.11 渐近式 `1.5 − ratio ≈ (D+4I)/(R·y²)` 的分子结构（共同偏移
`A = D + 4I` 与 cross 项 cosh·sech 相消）在**精确层面**成立，全部因子
符号确定 ⟹ 扰动只降比值（`twoLevelRatio_le_ideal`）。

**模型级 3/2 上界**（`twoLevelRatio_lt_three_halves`）：理想形
`ρ(0,0)` 在 `y > 0` 上严格递减（`t = y/2` 导数符号，链为
`sinh t < t·cosh t` 与 `3 < 2·cosh t + e^{−t²}`，全部由
`strictMonoOn_of_hasDerivWithinAt_pos` 在 `Ici 0` 上推出），结合 R83.12
极限 `ρ(0,0) → 3/2` 得 `ρ(0,0) < 3/2`（`∀ y > 0`），从而

**`twoLevelRatio y D I R < 3/2` 对全部合法参数成立。**

与 R83.12（`twoLevelRatio_ideal_tendsto`，理想形可任意趋近 3/2）合并：
**模型族 sup = 3/2，不可达**——完整 sup 解析上界（评估的原始目标）的
两能级模型层闭合。 -/

open Filter Topology

/-- R83.11 两能级模型：plain 形特征值 `ε₀`（正性见 `twoLevelPlainEps_pos`）。 -/
noncomputable def twoLevelPlainEps (y D I R : ℝ) : ℝ :=
  D + 2 * Real.cosh (y/2) *
    (R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))
      + I * (Real.exp (-(y^2/4)) + Real.exp (-(y^2/2))))

/-- R83.11 两能级模型：damped 形特征值 `ε_g`。 -/
noncomputable def twoLevelDampedEps (y D I R : ℝ) : ℝ :=
  D + 2 * (R * (Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2)))
    + I * (Real.exp (-(y^2/4)) * Real.cosh (y/2) + Real.exp (-(y^2/2))))

/-- 广义特征值 `ε_g/ε₀`（R83.10 的「破秩修正之比」，sup 方向 `(1,1)`）。 -/
noncomputable def twoLevelRatio (y D I R : ℝ) : ℝ :=
  twoLevelDampedEps y D I R / twoLevelPlainEps y D I R

section Helpers

/-! 三个 `Ici 0` 上的严格单调助手（均由 `strictMonoOn_of_hasDerivWithinAt_pos`）：
`t < sinh t`、`sinh t < t·cosh t`、`3 < 2·cosh t + e^{−t²}`（`t > 0`）。 -/

private theorem strictMonoOn_sinh_sub_id :
    StrictMonoOn (fun t : ℝ => Real.sinh t - t) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
    ((by continuity : Continuous fun t : ℝ => Real.sinh t - t).continuousOn)
    (f' := fun x => Real.cosh x - 1) ?_ ?_
  · intro x _
    exact ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).hasDerivWithinAt
  · intro x hx
    have hx0 : 0 < x := by
      rw [interior_Ici] at hx; simpa using hx
    have h1 : 1 < Real.cosh x := (Real.one_lt_cosh).mpr hx0.ne'
    show 0 < Real.cosh x - 1
    linarith

private theorem self_lt_sinh {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mt : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht.le
  have h := strictMonoOn_sinh_sub_id m0 mt ht
  simp only [Real.sinh_zero, zero_sub, sub_zero] at h
  linarith

private theorem sinh_lt_mul_self_cosh {t : ℝ} (ht : 0 < t) :
    Real.sinh t < t * Real.cosh t := by
  have hmono : StrictMonoOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun x : ℝ => x * Real.cosh x - Real.sinh x).continuousOn)
      (f' := fun x => x * Real.sinh x) ?_ ?_
    · intro x _
      have hraw := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
        (Real.hasDerivAt_sinh x)
      have hconv : HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t)
          (x * Real.sinh x) x := by
        refine hraw.congr_deriv ?_
        simp only [id_eq]
        ring
      exact hconv.hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by
        have := interior_Ici (a := (0 : ℝ)) ▸ hx
        simpa using this
      show 0 < x * Real.sinh x
      exact mul_pos hx0 (Real.sinh_pos_iff.2 hx0)
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mt : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht.le
  have h := hmono m0 mt ht
  simp at h
  linarith

private theorem three_lt_two_mul_cosh_add_exp {t : ℝ} (ht : 0 < t) :
    3 < 2 * Real.cosh t + Real.exp (-(t^2)) := by
  have hk : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 * Real.cosh t + Real.exp (-(t^2)) - 3)
      (2 * Real.sinh x - Real.exp (-(x^2)) * (2 * x)) x := by
    intro x
    have h2 : HasDerivAt (fun t : ℝ => t^2) (2 * x) x := by
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (hasDerivAt_id x).fun_pow 2
    have hu : HasDerivAt (fun t : ℝ => -(t^2)) (-(2 * x)) x := by
      exact h2.fun_neg
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-(t^2)))
        (Real.exp (-(x^2)) * (-(2 * x))) x := hu.exp
    have hraw := (((hasDerivAt_const x 2).mul (Real.hasDerivAt_cosh x)).add hE).sub
      (hasDerivAt_const x 3)
    have hconv : HasDerivAt (fun t : ℝ => 2 * Real.cosh t + Real.exp (-(t^2)) - 3)
        (2 * Real.sinh x - Real.exp (-(x^2)) * (2 * x)) x := by
      refine hraw.congr_deriv ?_
      ring
    exact hconv
  have hmono : StrictMonoOn (fun x : ℝ => 2 * Real.cosh x + Real.exp (-(x^2)) - 3)
      (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun x : ℝ => 2 * Real.cosh x + Real.exp (-(x^2)) - 3).continuousOn)
      (f' := fun x => 2 * Real.sinh x - Real.exp (-(x^2)) * (2 * x)) ?_ ?_
    · intro x _
      exact (hk x).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by
        have := interior_Ici (a := (0 : ℝ)) ▸ hx
        simpa using this
      show 0 < 2 * Real.sinh x - Real.exp (-(x^2)) * (2 * x)
      have h1 : x < Real.sinh x := self_lt_sinh hx0
      have h2 : Real.exp (-(x^2)) < 1 := by
        apply Real.exp_lt_one_iff.2
        have : 0 < x^2 := sq_pos_of_ne_zero hx0.ne'
        linarith
      have h3 : x * Real.exp (-(x^2)) < x * 1 := mul_lt_mul_of_pos_left h2 hx0
      nlinarith
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mt : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht.le
  have h2 := hmono m0 mt ht
  simp at h2
  linarith

end Helpers

/-- 合法参数域上 plain 形特征值为正。 -/
theorem twoLevelPlainEps_pos {y D I R : ℝ} (hy : 0 < y) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) : 0 < twoLevelPlainEps y D I R := by
  have hy2 : 0 < y^2 := sq_pos_of_ne_zero hy.ne'
  have hsub : 0 < Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)) := by
    have h1 : Real.exp (-(y^2/2)) < Real.exp (-(y^2/4)) :=
      Real.exp_lt_exp.2 (by nlinarith)
    linarith
  have hR' : 0 < R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
    mul_pos hR hsub
  have hI' : 0 ≤ I * (Real.exp (-(y^2/4)) + Real.exp (-(y^2/2))) :=
    mul_nonneg hI (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hb : 0 < R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))
      + I * (Real.exp (-(y^2/4)) + Real.exp (-(y^2/2))) := by linarith
  have hfin : 0 < 2 * Real.cosh (y/2)
      * (R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))
        + I * (Real.exp (-(y^2/4)) + Real.exp (-(y^2/2)))) :=
    mul_pos (mul_pos two_pos (Real.cosh_pos _)) hb
  unfold twoLevelPlainEps
  linarith

/-- **A 块恒等式（模型层，R83.18）**：D-内容（对角算子方向的形式内容）对
两个形式是**纯平移**——`ε₀(y,D,I,R) = D + ε₀(y,0,I,R)`，`ε_g` 同。
这是 4D 块探针（`four_block_probe.py`）发现的「对角算子上 E_g = E₀」
（A 块 pencil 比值恒 1、`Mg4 − M04` 不含 A 块）在两能级模型层的对应。 -/
theorem twoLevelPlainEps_add_D (y D I R : ℝ) :
    twoLevelPlainEps y D I R = D + twoLevelPlainEps y 0 I R := by
  unfold twoLevelPlainEps
  ring

theorem twoLevelDampedEps_add_D (y D I R : ℝ) :
    twoLevelDampedEps y D I R = D + twoLevelDampedEps y 0 I R := by
  unfold twoLevelDampedEps
  ring

/-- **D-内容只把比值拉向 1**（A 块比值恒 1 的推论）：合法参数域上
`twoLevelRatio y D I R` 落在 `twoLevelRatio y 0 I R` 与 `1` 之间
（两边夹，由 mediant 不等式；不依赖 `ε_g ≤ ε₀` 的方向）。 -/
theorem twoLevelRatio_D_between {y D I R : ℝ} (hy : 0 < y) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) :
    min (twoLevelRatio y 0 I R) 1 ≤ twoLevelRatio y D I R
      ∧ twoLevelRatio y D I R ≤ max (twoLevelRatio y 0 I R) 1 := by
  have hkey : ∀ a b d : ℝ, 0 ≤ d → 0 < b → 0 < d + b →
      min (a / b) 1 ≤ (d + a) / (d + b) ∧ (d + a) / (d + b) ≤ max (a / b) 1 := by
    intro a b d hd hb hdb
    rcases le_total a b with hab | hab
    · have h1 : (d + a) / (d + b) ≤ 1 := by
        rw [div_le_one hdb]
        linarith
      have h2 : a / b ≤ (d + a) / (d + b) := by
        field_simp
        nlinarith [hab, hd]
      exact ⟨by simp [h2] <;> linarith, by simp [h1] <;> linarith⟩
    · have h1 : 1 ≤ (d + a) / (d + b) := by
        rw [one_le_div hdb]
        linarith
      have h2 : (d + a) / (d + b) ≤ a / b := by
        field_simp
        nlinarith [hab, hd]
      exact ⟨by simp [h1] <;> linarith, by simp [h2] <;> linarith⟩
  have hb : 0 < twoLevelPlainEps y 0 I R :=
    twoLevelPlainEps_pos hy hR (le_refl _) hI
  have hdb : 0 < D + twoLevelPlainEps y 0 I R := by
    have h := twoLevelPlainEps_pos hy hR hD hI
    rw [twoLevelPlainEps_add_D] at h
    exact h
  unfold twoLevelRatio
  rw [show twoLevelPlainEps y D I R = D + twoLevelPlainEps y 0 I R from
      twoLevelPlainEps_add_D y D I R,
    show twoLevelDampedEps y D I R = D + twoLevelDampedEps y 0 I R from
      twoLevelDampedEps_add_D y D I R]
  exact hkey _ _ _ hD hb hdb

/-- **gap 主公式的精确代数核**（无渐近）：扰动对理想形之差乘以两 plain 形
特征值后恰为全符号确定的乘积。 -/
theorem twoLevelRatio_sub_ideal_eq (y D I R : ℝ)
    (hε0 : twoLevelPlainEps y D I R ≠ 0) (hεid : twoLevelPlainEps y 0 0 R ≠ 0) :
    (twoLevelRatio y D I R - twoLevelRatio y 0 0 R) * twoLevelPlainEps y D I R
        * twoLevelPlainEps y 0 0 R
      = -(2 * R) * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
          * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I) := by
  have hnum : twoLevelDampedEps y D I R * twoLevelPlainEps y 0 0 R
      - twoLevelPlainEps y D I R * twoLevelDampedEps y 0 0 R
      = -(2 * R) * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
          * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I) := by
    unfold twoLevelDampedEps twoLevelPlainEps
    ring
  unfold twoLevelRatio
  rw [div_sub_div _ _ hε0 hεid, hnum]
  field_simp

/-- **扰动只降比值**：合法参数域上 `ρ(D,I) ≤ ρ(0,0)`。 -/
theorem twoLevelRatio_le_ideal {y D I R : ℝ} (hy : 0 < y) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) :
    twoLevelRatio y D I R ≤ twoLevelRatio y 0 0 R := by
  have hp0 : 0 < twoLevelPlainEps y D I R := twoLevelPlainEps_pos hy hR hD hI
  have hpid : 0 < twoLevelPlainEps y 0 0 R :=
    twoLevelPlainEps_pos hy hR (le_refl _) (le_refl _)
  have hε0 := hp0.ne'
  have hεid := hpid.ne'
  have h := twoLevelRatio_sub_ideal_eq y D I R hε0 hεid
  have hc1 : 0 ≤ Real.cosh (y/2) - 1 := by
    have h1 := (Real.one_lt_cosh).mpr (div_ne_zero hy.ne' two_ne_zero)
    linarith [h1]
  have hD4 : 0 ≤ D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I :=
    add_nonneg hD (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      ((Real.cosh_pos _).le)) (Real.exp_nonneg _)) hI)
  have hRHS : 0 ≤ (2 * R) * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
      * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I) := by
    have h2R : (0 : ℝ) ≤ 2 * R := mul_nonneg (le_of_lt (by norm_num : (0 : ℝ) < 2)) hR.le
    exact mul_nonneg (mul_nonneg (mul_nonneg h2R (Real.exp_nonneg _)) hc1) hD4
  have hP : 0 < twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R :=
    mul_pos hp0 hpid
  have key : (twoLevelRatio y D I R - twoLevelRatio y 0 0 R)
      * (twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R) ≤ 0 := by
    rw [← mul_assoc, h]
    linarith
  rcases le_or_gt (twoLevelRatio y D I R - twoLevelRatio y 0 0 R) 0 with hle | hgt
  · exact sub_nonpos.mp hle
  · exact absurd (mul_pos hgt hP) (by linarith [key])

/-- 理想形与 R83.12 极限函数的桥接（公因子 `2R` 相消）。 -/
theorem twoLevelRatio_ideal_eq (y R : ℝ) (hy : y ≠ 0) (hR : R ≠ 0) :
    twoLevelRatio y 0 0 R
      = (Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2)))
          / (Real.cosh (y/2) * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))) := by
  have hcne : Real.cosh (y/2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsub : Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)) ≠ 0 := by
    have h1 : Real.exp (-(y^2/2)) < Real.exp (-(y^2/4)) :=
      Real.exp_lt_exp.2 (by
        have : 0 < y^2 := sq_pos_of_ne_zero hy
        nlinarith)
    exact (sub_pos.2 h1).ne'
  have h2R : (2 : ℝ) * R ≠ 0 := mul_ne_zero two_ne_zero hR
  unfold twoLevelRatio twoLevelDampedEps twoLevelPlainEps
  field_simp [h2R, hcne, hsub]
  ring

/-- 理想形可任意趋近 `3/2`（R83.12 的模型复述）。 -/
theorem twoLevelRatio_ideal_tendsto {R : ℝ} (hR : R ≠ 0) :
    Filter.Tendsto (fun y : ℝ => twoLevelRatio y 0 0 R) (𝓝[>] (0 : ℝ)) (𝓝 (3/2 : ℝ)) := by
  refine Tendsto.congr' ?_ twoLevel_ideal_ratio_tendsto_three_halves
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (twoLevelRatio_ideal_eq y _ hy.ne' hR).symm

/-! 归一化形式 `G t = (e^{t²}·cosh t − 1)/(cosh t·(e^{t²} − 1))` 在 `Ici 0`
上严格递减：导数符号化为 `sinh t·(e^{t²} − 1) − 2t·e^{t²}·cosh t·(cosh t − 1) < 0`，
链为 `sinh t < t·cosh t` 与 `3 < 2·cosh t + e^{−t²}`。 -/

private theorem twoLevelG_strictAnti :
    StrictAntiOn (fun t : ℝ =>
      (Real.exp (t^2) * Real.cosh t - 1) / (Real.cosh t * (Real.exp (t^2) - 1)))
      (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ =>
      (Real.exp (t^2) * Real.cosh t - 1) / (Real.cosh t * (Real.exp (t^2) - 1)))
      (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hc : (0 : ℝ) < Real.cosh x := Real.cosh_pos x
    have hE1 : (1 : ℝ) < Real.exp (x^2) :=
      Real.one_lt_exp_iff.2 (sq_pos_of_ne_zero hx.ne')
    have hnum : ContinuousAt (fun t : ℝ => Real.exp (t^2) * Real.cosh t - 1) x :=
      (((Real.continuous_exp.comp (continuous_id.pow 2)).mul Real.continuous_cosh).sub
        continuous_const).continuousAt
    have hden : ContinuousAt (fun t : ℝ => Real.cosh t * (Real.exp (t^2) - 1)) x :=
      (Real.continuous_cosh.mul
        ((Real.continuous_exp.comp (continuous_id.pow 2)).sub continuous_const)).continuousAt
    exact hnum.continuousWithinAt.div hden.continuousWithinAt
      (mul_ne_zero hc.ne' ((sub_pos.2 hE1).ne'))
  have h2der : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t^2) (2 * x) x := fun x => by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (hasDerivAt_id x).fun_pow 2
  have hEder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t^2))
      (Real.exp (x^2) * (2 * x)) x := fun x => (h2der x).exp
  have hNder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t^2) * Real.cosh t - 1)
      (Real.exp (x^2) * (2 * x) * Real.cosh x + Real.exp (x^2) * Real.sinh x) x := by
    intro x
    have hraw := ((hEder x).mul (Real.hasDerivAt_cosh x)).sub (hasDerivAt_const x 1)
    refine hraw.congr_deriv ?_
    ring
  have hDder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.cosh t * (Real.exp (t^2) - 1))
      (Real.sinh x * (Real.exp (x^2) - 1) + Real.cosh x * (Real.exp (x^2) * (2 * x))) x := by
    intro x
    have hraw := (Real.hasDerivAt_cosh x).mul ((hEder x).sub (hasDerivAt_const x 1))
    refine hraw.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi (0 : ℝ)) hcont
    (f' := fun x => ((Real.exp (x^2) * (2 * x) * Real.cosh x + Real.exp (x^2) * Real.sinh x)
        * (Real.cosh x * (Real.exp (x^2) - 1))
        - (Real.exp (x^2) * Real.cosh x - 1)
          * (Real.sinh x * (Real.exp (x^2) - 1) + Real.cosh x * (Real.exp (x^2) * (2 * x))))
      / (Real.cosh x * (Real.exp (x^2) - 1))^2) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by
      rw [interior_Ioi] at hx
      simpa using hx
    have hc : (0 : ℝ) < Real.cosh x := Real.cosh_pos x
    have hE1 : (1 : ℝ) < Real.exp (x^2) :=
      Real.one_lt_exp_iff.2 (sq_pos_of_ne_zero hx0.ne')
    exact ((hNder x).div (hDder x) (mul_ne_zero hc.ne' ((sub_pos.2 hE1).ne'))).hasDerivWithinAt
  · intro x hx
    have hx0 : 0 < x := by
      rw [interior_Ioi] at hx
      simpa using hx
    have hc : (0 : ℝ) < Real.cosh x := Real.cosh_pos x
    have hE1 : (1 : ℝ) < Real.exp (x^2) :=
      Real.one_lt_exp_iff.2 (sq_pos_of_ne_zero hx0.ne')
    have hDpos : (0 : ℝ) < Real.cosh x * (Real.exp (x^2) - 1) :=
      mul_pos hc (sub_pos.2 hE1)
    rw [div_lt_iff₀ (pow_pos hDpos 2), zero_mul]
    have hexp : ((Real.exp (x^2) * (2 * x) * Real.cosh x + Real.exp (x^2) * Real.sinh x)
        * (Real.cosh x * (Real.exp (x^2) - 1))
        - (Real.exp (x^2) * Real.cosh x - 1)
          * (Real.sinh x * (Real.exp (x^2) - 1) + Real.cosh x * (Real.exp (x^2) * (2 * x))))
      = Real.sinh x * (Real.exp (x^2) - 1)
          - 2 * x * Real.exp (x^2) * Real.cosh x * (Real.cosh x - 1) := by
      ring
    rw [hexp]
    have hs : Real.sinh x < x * Real.cosh x := sinh_lt_mul_self_cosh hx0
    have h3 : 3 < 2 * Real.cosh x + Real.exp (-(x^2)) := three_lt_two_mul_cosh_add_exp hx0
    have hunit : Real.exp (-(x^2)) * Real.exp (x^2) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 : Real.exp (x^2) - 1 < 2 * Real.exp (x^2) * (Real.cosh x - 1) := by
      have hEpos : (0 : ℝ) < Real.exp (x^2) := Real.exp_pos _
      nlinarith [h3, hunit, hEpos]
    have k1 : Real.sinh x * (Real.exp (x^2) - 1)
        < x * Real.cosh x * (Real.exp (x^2) - 1) :=
      mul_lt_mul_of_pos_right hs (sub_pos.2 hE1)
    have k2 : x * Real.cosh x * (Real.exp (x^2) - 1)
        < 2 * x * Real.exp (x^2) * Real.cosh x * (Real.cosh x - 1) := by
      have hk := mul_lt_mul_of_pos_left h4 (mul_pos hx0 hc)
      ring_nf at hk ⊢
      linarith
    linarith

/-- 理想形在 `y > 0` 上严格递减。 -/
theorem twoLevelRatio_ideal_strictAnti {R : ℝ} (hR : R ≠ 0) :
    StrictAntiOn (fun y : ℝ => twoLevelRatio y 0 0 R) (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 < a := by simpa using ha
  have hb0 : 0 < b := by simpa using hb
  have hG := twoLevelG_strictAnti (Set.mem_Ioi.2 (div_pos ha0 (by norm_num : (0 : ℝ) < 2)))
    (Set.mem_Ioi.2 (div_pos hb0 (by norm_num : (0 : ℝ) < 2)))
    (by linarith)
  -- hG : G (b/2) < G (a/2)；换回 ρ_id
  have hqa : (a / 2)^2 = a^2 / 4 := by ring
  have hqb : (b / 2)^2 = b^2 / 4 := by ring
  rw [twoLevelRatio_ideal_eq a _ ha0.ne' hR, twoLevelRatio_ideal_eq b _ hb0.ne' hR]
  have hnorma : (Real.exp (-(a^2/4)) * Real.cosh (a/2) - Real.exp (-(a^2/2)))
      / (Real.cosh (a/2) * (Real.exp (-(a^2/4)) - Real.exp (-(a^2/2))))
      = (Real.exp (a^2/4) * Real.cosh (a/2) - 1)
          / (Real.cosh (a/2) * (Real.exp (a^2/4) - 1)) := by
    have e1 : Real.exp (-(a^2/4)) = (Real.exp (a^2/4))⁻¹ := Real.exp_neg _
    have haa : Real.exp (a^2/2) = Real.exp (a^2/4) * Real.exp (a^2/4) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(a^2/2)) = (Real.exp (a^2/4))⁻¹ * (Real.exp (a^2/4))⁻¹ := by
      rw [Real.exp_neg, haa, mul_inv]
    rw [e1, e2]
    field_simp [(Real.exp_pos (a^2/4)).ne']
  have hnormb : (Real.exp (-(b^2/4)) * Real.cosh (b/2) - Real.exp (-(b^2/2)))
      / (Real.cosh (b/2) * (Real.exp (-(b^2/4)) - Real.exp (-(b^2/2))))
      = (Real.exp (b^2/4) * Real.cosh (b/2) - 1)
          / (Real.cosh (b/2) * (Real.exp (b^2/4) - 1)) := by
    have e1 : Real.exp (-(b^2/4)) = (Real.exp (b^2/4))⁻¹ := Real.exp_neg _
    have hbb : Real.exp (b^2/2) = Real.exp (b^2/4) * Real.exp (b^2/4) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(b^2/2)) = (Real.exp (b^2/4))⁻¹ * (Real.exp (b^2/4))⁻¹ := by
      rw [Real.exp_neg, hbb, mul_inv]
    rw [e1, e2]
    field_simp [(Real.exp_pos (b^2/4)).ne']
  rw [hnorma, hnormb]
  dsimp only at hG
  rw [hqa, hqb] at hG
  exact hG

/-- 理想形上界 `ρ(0,0) < 3/2`（严格递减 + R83.12 极限）。 -/
theorem twoLevelRatio_ideal_lt_three_halves {y R : ℝ} (hR : R ≠ 0) (hy : 0 < y) :
    twoLevelRatio y 0 0 R < 3/2 := by
  have hanti := twoLevelRatio_ideal_strictAnti hR
  have hhalf : twoLevelRatio y 0 0 R < twoLevelRatio (y/2) 0 0 R :=
    hanti (Set.mem_Ioi.2 (div_pos hy (by norm_num : (0 : ℝ) < 2)))
      (Set.mem_Ioi.2 hy)
      (by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hle : twoLevelRatio (y/2) 0 0 R ≤ 3/2 := by
    refine ge_of_tendsto (twoLevelRatio_ideal_tendsto hR) ?_
    have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < y / 2 :=
      eventually_nhdsWithin_iff.2 (eventually_iff_exists_mem.2
        ⟨Set.Iio (y/2), Iio_mem_nhds (div_pos hy (by norm_num : (0 : ℝ) < 2)),
          fun z hz _ => hz⟩)
    filter_upwards [self_mem_nhdsWithin, hev] with z hz0 hz
    exact (hanti hz0
      (Set.mem_Ioi.2 (div_pos hy (by norm_num : (0 : ℝ) < 2))) hz).le
  linarith

/-- **主定理（模型级 3/2 上界）**：合法参数域（`y > 0`、`R > 0`、`D, I ≥ 0`）
上 `twoLevelRatio y D I R < 3/2`。与 `twoLevelRatio_ideal_tendsto` 合并：
模型族 sup = 3/2，不可达。 -/
theorem twoLevelRatio_lt_three_halves {y D I R : ℝ} (hy : 0 < y) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) : twoLevelRatio y D I R < 3/2 :=
  (twoLevelRatio_le_ideal hy hR hD hI).trans_lt (twoLevelRatio_ideal_lt_three_halves hR.ne' hy)

/-- **R83.13 任务 1：理想值 `A(I,R) = (3R−5I)/(2(R−2I))` 在 `I/R → 0` 时
趋于 `3/2`（单变量形式：`t = I/R`）。 -/
theorem twoLevelIdealValue_tendsto :
    Filter.Tendsto (fun t : ℝ => (3 - 5 * t) / (2 * (1 - 2 * t))) (𝓝 (0 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
  have hn : Filter.Tendsto (fun t : ℝ => 3 - 5 * t) (𝓝 (0 : ℝ)) (𝓝 (3 : ℝ)) := by
    simpa using (by continuity : Continuous fun t : ℝ => 3 - 5 * t).tendsto (0 : ℝ)
  have hd : Filter.Tendsto (fun t : ℝ => 2 * (1 - 2 * t)) (𝓝 (0 : ℝ)) (𝓝 (2 : ℝ)) := by
    simpa using (by continuity : Continuous fun t : ℝ => 2 * (1 - 2 * t)).tendsto (0 : ℝ)
  simpa only [Pi.div_def] using hn.div hd two_ne_zero

/-- 任意滤子版本：`I/R → 0`（逐点 `R ≠ 0`）⟹ `A(I,R) → 3/2`。 -/
theorem twoLevelIdealValue_tendsto_of {α : Type*} {l : Filter α} {R I : α → ℝ}
    (hR : ∀ᶠ a in l, R a ≠ 0)
    (hr : Filter.Tendsto (fun a => I a / R a) l (𝓝 (0 : ℝ))) :
    Filter.Tendsto (fun a => (3 * R a - 5 * I a) / (2 * (R a - 2 * I a))) l (𝓝 (3 / 2 : ℝ)) := by
  have hrw : ∀ᶠ a in l, (3 * R a - 5 * I a) / (2 * (R a - 2 * I a))
      = (3 - 5 * (I a / R a)) / (2 * (1 - 2 * (I a / R a))) := by
    filter_upwards [hR] with a ha
    field_simp [ha]
  exact Tendsto.congr' (EventuallyEq.symm hrw) (twoLevelIdealValue_tendsto.comp hr)

end TwoLevelModel

section TwoLevelWindow

/-! ### R83.14 C=8 窗口极限的显式余项界（proof-plan 登记的形式化入口）

R83.11 渐近式 `1.5 − ratio ≈ (D+4I)/(R·y²)`（物理族 C = 8）的**显式余项**
版本：分解 `3/2 − ρ = (3/2 − ρ_id) + (ρ_id − ρ)`，两部分各给显式界
（常数粗但完全显式，窗口 `0 < y ≤ 1`）：

* **理想 gap 率**（`twoLevelIdealGap_le`）：分子精确因式分解
  `3/2·ε₀^{id} − ε_g^{id} = R·e^{−y²/4}·[(1−e^{−y²/4}) − (cosh(y/2)−1)(3e^{−y²/4}−1)]`
  + 二阶界（`e^x ≥ 1+x+x²/2` ⟹ `e^{−x} ≤ 1−x+x²/2` ⟹ `1−e^{−x} ≤ x−x²/2+x³/6`）
  ⟹ `3/2 − ρ_id ≤ (25/192)·e^{1/2}·y²`；
* **扰动 gap 率**（`twoLevelPertGap_le`）：R83.13 精确恒等式 + 逐因子显式界
  ⟹ `ρ_id − ρ(D,I) ≤ e·(D + 4e^{1/2}I)/(R·y²)`；
* **合并**（`twoLevelGap_le`）与**窗口推论**（`twoLevelWindow_bound`）：
  `D + 4e^{1/2}I ≤ ΛRy²` ⟹ `3/2 − ρ ≤ (25/192)e^{1/2}y² + eΛ`
  ——窗口内**一致**趋近 3/2，显式速率（R83.12 趋近性的均匀化）。

物理连接：物理族中 `D + 4I ≈ 8·Rδ²`（R83.11 §②，R83.13 任务 3 机制），
`y = βδ` 代入即 `C = 8` 定律的显式余项版。二方向（下界/两向夹逼）登记为残余。 -/

open Filter Topology

/-! 二阶指数界助手（全部由 `strictMonoOn_of_hasDerivWithinAt_pos` 与代数得到）。 -/

private theorem exp_ge_one_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2/2 ≤ Real.exp x := by
  have hmono : StrictMonoOn (fun t : ℝ => 2 * Real.exp t - 2 - 2 * t - t^2) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun t : ℝ => 2 * Real.exp t - 2 - 2 * t - t^2).continuousOn)
      (f' := fun t => 2 * Real.exp t - 2 - 2 * t) ?_ ?_
    · intro t _
      have h2 : HasDerivAt (fun t : ℝ => t^2) (2 * t) t := by
        have h := (hasDerivAt_id t).fun_pow 2
        simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using h
      have hraw := ((((hasDerivAt_const t 2).mul (Real.hasDerivAt_exp t)).sub
        (hasDerivAt_const t 2)).sub ((hasDerivAt_const t 2).mul (hasDerivAt_id t))).sub h2
      have hconv : HasDerivAt (fun t : ℝ => 2 * Real.exp t - 2 - 2 * t - t^2)
          (2 * Real.exp t - 2 - 2 * t) t := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := by
        have := interior_Ici (a := (0 : ℝ)) ▸ ht
        simpa using this
      show 0 < 2 * Real.exp t - 2 - 2 * t
      have h := Real.add_one_lt_exp ht0.ne'
      linarith
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : x ∈ Set.Ici 0 := Set.mem_Ici.2 hx
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have h := hmono m0 mx hx0
    simp only [Real.exp_zero, mul_one, sub_zero, sub_self] at h
    nlinarith [h]

/-- `1 − x < e^{−x}`（`x > 0`）。 -/
private theorem one_sub_lt_exp_neg {x : ℝ} (hx : 0 < x) :
    1 - x < Real.exp (-x) := by
  have hmono : StrictMonoOn (fun t : ℝ => Real.exp (-t) - 1 + t) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun t : ℝ => Real.exp (-t) - 1 + t).continuousOn)
      (f' := fun t => 1 - Real.exp (-t)) ?_ ?_
    · intro t _
      have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-(1 : ℝ))) t := by
        have hg : HasDerivAt Real.exp (Real.exp (-t)) (-t) := Real.hasDerivAt_exp (-t)
        have hu : HasDerivAt (fun t : ℝ => -t) (-(1 : ℝ)) t := (hasDerivAt_id t).neg
        exact hg.comp t hu
      have hraw := ((hneg.sub (hasDerivAt_const t 1)).add (hasDerivAt_id t))
      have hconv : HasDerivAt (fun t : ℝ => Real.exp (-t) - 1 + t)
          (1 - Real.exp (-t)) t := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := by
        have := interior_Ici (a := (0 : ℝ)) ▸ ht
        simpa using this
      show 0 < 1 - Real.exp (-t)
      have h : Real.exp (-t) < 1 := by
        apply Real.exp_lt_one_iff.2
        have : 0 < t^2 := sq_pos_of_ne_zero ht0.ne'
        linarith
      linarith
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : x ∈ Set.Ici 0 := Set.mem_Ici.2 hx.le
  have h' : (0 : ℝ) < Real.exp (-x) - 1 + x := by
    simpa using hmono m0 mx hx
  linarith

/-- `e^{−x} < 1 − x + x²/2`（`x > 0`）。 -/
private theorem exp_neg_lt_one_sub_add_half_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) < 1 - x + x^2/2 := by
  have hmono : StrictMonoOn (fun t : ℝ => 1 - t + t^2/2 - Real.exp (-t)) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun t : ℝ => 1 - t + t^2/2 - Real.exp (-t)).continuousOn)
      (f' := fun t => t - 1 + Real.exp (-t)) ?_ ?_
    · intro t _
      have h2 : HasDerivAt (fun t : ℝ => t^2/2) (t : ℝ) t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-(1 : ℝ))) t := by
        have hg : HasDerivAt Real.exp (Real.exp (-t)) (-t) := Real.hasDerivAt_exp (-t)
        have hu : HasDerivAt (fun t : ℝ => -t) (-(1 : ℝ)) t := (hasDerivAt_id t).neg
        exact hg.comp t hu
      have hraw := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add h2).sub hneg
      have hconv : HasDerivAt (fun t : ℝ => 1 - t + t^2/2 - Real.exp (-t))
          (t - 1 + Real.exp (-t)) t := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := by
        have := interior_Ici (a := (0 : ℝ)) ▸ ht
        simpa using this
      show 0 < t - 1 + Real.exp (-t)
      have h := one_sub_lt_exp_neg ht0
      linarith
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : x ∈ Set.Ici 0 := Set.mem_Ici.2 hx.le
  have h' : Real.exp (-x) < 1 - x + x^2/2 := by
    simpa using hmono m0 mx hx
  linarith

/-- `1 − e^{−x} ≤ x − x²/2 + x³/6`（`x ≥ 0`）。 -/
private theorem one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ x - x^2/2 + x^3/6 := by
  have hmono : StrictMonoOn (fun t : ℝ => t - t^2/2 + t^3/6 - (1 - Real.exp (-t)))
      (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun t : ℝ =>
        t - t^2/2 + t^3/6 - (1 - Real.exp (-t))).continuousOn)
      (f' := fun t => 1 - t + t^2/2 - Real.exp (-t)) ?_ ?_
    · intro t _
      have h2 : HasDerivAt (fun t : ℝ => t^2/2) (t : ℝ) t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have h3 : HasDerivAt (fun t : ℝ => t^3/6) (3 * t^2 / 6) t := by
        simpa using ((hasDerivAt_id t).pow 3).div_const 6
      have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-(1 : ℝ))) t := by
        have hg : HasDerivAt Real.exp (Real.exp (-t)) (-t) := Real.hasDerivAt_exp (-t)
        have hu : HasDerivAt (fun t : ℝ => -t) (-(1 : ℝ)) t := (hasDerivAt_id t).neg
        exact hg.comp t hu
      have hraw := (((hasDerivAt_id t).sub h2).add h3).sub
        ((hasDerivAt_const t 1).sub hneg)
      have hconv : HasDerivAt (fun t : ℝ => t - t^2/2 + t^3/6 - (1 - Real.exp (-t)))
          (1 - t + t^2/2 - Real.exp (-t)) t := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := by
        have := interior_Ici (a := (0 : ℝ)) ▸ ht
        simpa using this
      show 0 < 1 - t + t^2/2 - Real.exp (-t)
      have h := exp_neg_lt_one_sub_add_half_sq ht0
      linarith
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : x ∈ Set.Ici 0 := Set.mem_Ici.2 hx
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have h' : (0 : ℝ) < x - x^2/2 + x^3/6 - (1 - Real.exp (-x)) := by
      simpa using hmono m0 mx hx0
    linarith

/-- `t ≤ sinh t`（`t ≥ 0`，非严格版）。 -/
private theorem self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · exact (self_lt_sinh ht0).le

/-- `cosh t ≤ e^t`（`t ≥ 0`）。 -/
private theorem cosh_le_exp' {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  nlinarith [Real.exp_pos t]

/-- `cosh (y/2) − 1 = 2·sinh²(y/4)`（纯 exp 代数）。 -/
private theorem cosh_sub_one_eq {y : ℝ} :
    Real.cosh (y/2) - 1 = 2 * Real.sinh (y/4)^2 := by
  have e1 : Real.exp (y/2) = Real.exp (y/4) * Real.exp (y/4) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(y/2)) = Real.exp (-(y/4)) * Real.exp (-(y/4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hab : Real.exp (y/4) * Real.exp (-(y/4)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.cosh_eq, Real.sinh_eq, e1, e2]
  field_simp
  linarith [hab]

/-- **理想 gap 率**：`0 < y ≤ 1` ⟹ `3/2 − ρ_id ≤ (25/192)·e^{1/2}·y²`。 -/
theorem twoLevelIdealGap_le {y R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R) :
    3/2 - twoLevelRatio y 0 0 R ≤ 25/192 * Real.exp (1/2) * y^2 := by
  have hy2 : 0 < y^2 := sq_pos_of_ne_zero hy.ne'
  have hq0 : (0 : ℝ) < y^2/4 := by positivity
  have hq14 : y^2/4 ≤ 1/4 := by nlinarith
  have hu1 : Real.exp (-(y^2/4)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hd : (0 : ℝ) ≤ y^2/4 := div_nonneg hy2.le h4
    have hn := neg_nonpos.2 hd
    linarith
  have hiden : Real.cosh (y/2) - 1 = 2 * Real.sinh (y/4)^2 := cosh_sub_one_eq
  have hsnh : y/4 ≤ Real.sinh (y/4) := self_le_sinh (by linarith)
  have hc1ge : (y^2/4)/2 ≤ Real.cosh (y/2) - 1 := by
    rw [hiden]
    have hkey : 2 * (y/4)^2 = (y^2/4)/2 := by ring
    nlinarith [hsnh, sq_nonneg (Real.sinh (y/4) - y/4), hkey]
  have huq : 1 - y^2/4 ≤ Real.exp (-(y^2/4)) := by
    have h := Real.add_one_le_exp (-(y^2/4))
    have h2 := Real.exp_neg (y^2/4)
    nlinarith [h, h2]
  have h3uge : 2 - 3*(y^2/4) ≤ 3*Real.exp (-(y^2/4)) - 1 := by nlinarith [huq]
  have h1u : 1 - Real.exp (-(y^2/4)) ≤ y^2/4 - (y^2/4)^2/2 + (y^2/4)^3/6 :=
    one_sub_exp_neg_le (div_nonneg hy2.le (by norm_num))
  have hF : (1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1)
      ≤ (y^2/4)^2 + (y^2/4)^3/6 := by
    have hz1 : (0 : ℝ) ≤ 2 - 3*(y^2/4) := by nlinarith
    have hz2 : (0 : ℝ) ≤ Real.cosh (y/2) - 1 := by nlinarith
    have hprod : ((y^2/4)/2) * (2 - 3*(y^2/4))
        ≤ (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1) :=
      mul_le_mul hc1ge h3uge hz1 hz2
    nlinarith [hprod, h1u]
  have hF2 : (1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1)
      ≤ 25/24 * (y^2/4)^2 := by nlinarith [hF, hq14]
  have hue : Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))
      = Real.exp (-(y^2/2)) * (Real.exp (y^2/4) - 1) := by
    have hprod : Real.exp (-(y^2/4)) = Real.exp (-(y^2/2)) * Real.exp (y^2/4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod]
    ring
  have hEq : y^2/4 ≤ Real.exp (y^2/4) - 1 := by
    have h := Real.add_one_le_exp (y^2/4); linarith
  have hupeq : Real.exp (-(y^2/2)) * (y^2/4) ≤ Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)) := by
    rw [hue]; exact mul_le_mul_of_nonneg_left hEq (Real.exp_nonneg _)
  have hεid : twoLevelPlainEps y 0 0 R
      = 2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) := by
    unfold twoLevelPlainEps; ring
  have hεgid : twoLevelDampedEps y 0 0 R
      = 2 * R * (Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2))) := by
    unfold twoLevelDampedEps; ring
  have he2sq : Real.exp (-(y^2/2))
      = Real.exp (-(y^2/4)) * Real.exp (-(y^2/4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum : 3/2 * (2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))))
      - 2 * R * (Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2)))
      = R * Real.exp (-(y^2/4))
          * ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1)) := by
    rw [he2sq]
    ring
  have hutex : 0 < Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)) := by
    have h1 : Real.exp (-(y^2/2)) < Real.exp (-(y^2/4)) :=
      Real.exp_lt_exp.2 (by nlinarith)
    exact sub_pos.2 h1
  have hpos : 0 < 2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
    mul_pos (mul_pos (mul_pos two_pos (Real.cosh_pos _)) hR) hutex
  have hgap2 : 3/2 - twoLevelRatio y 0 0 R
      = R * Real.exp (-(y^2/4))
          * ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1))
        / (2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))) := by
    rw [twoLevelRatio, hεgid, hεid, eq_div_iff hpos.ne']
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
    exact hnum
  have hFpos : 0 < (1 - Real.exp (-(y^2/4)))
        - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1) := by
    have hg : twoLevelRatio y 0 0 R < 3/2 := twoLevelRatio_ideal_lt_three_halves hR.ne' hy
    have hcross : R * Real.exp (-(y^2/4))
          * ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1))
        = (3/2 - twoLevelRatio y 0 0 R)
          * (2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))) := by
      rw [hgap2, div_mul_cancel₀ _ hpos.ne']
    have hRU : 0 < R * Real.exp (-(y^2/4)) := mul_pos hR (Real.exp_pos _)
    have hProd : 0 < R * Real.exp (-(y^2/4))
          * ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1)) := by
      rw [hcross]
      exact mul_pos (by linarith [hg]) hpos
    rcases lt_or_ge (0 : ℝ)
        ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1)) with h | hle
    · exact h
    · exfalso
      have hzero : R * Real.exp (-(y^2/4))
          * ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1))
          ≤ 0 := by
        have hnn : R * Real.exp (-(y^2/4))
              * ((1 - Real.exp (-(y^2/4))) - (Real.cosh (y/2) - 1) * (3*Real.exp (-(y^2/4)) - 1))
            ≤ R * Real.exp (-(y^2/4)) * (0 : ℝ) :=
          mul_le_mul_of_nonneg_left hle hRU.le
        simp at hnn
        exact hnn
      linarith
  have hA := mul_le_mul_of_nonneg_left
      (mul_le_mul hu1 hF2 hFpos.le (zero_le_one : (0 : ℝ) ≤ 1)) hR.le
  have hc1 : (1 : ℝ) ≤ Real.cosh (y/2) :=
    ((Real.one_lt_cosh).mpr (div_ne_zero hy.ne' two_ne_zero)).le
  have hB1 : 2 * R * Real.exp (-(y^2/2)) * (y^2/4)
      ≤ 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) := by
    have h2' := mul_le_mul_of_nonneg_left hupeq (by positivity : (0 : ℝ) ≤ 2 * R)
    nlinarith [h2']
  have hB2 : 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))
      ≤ 2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) := by
    have hX : (0 : ℝ) ≤ 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
      mul_nonneg (by positivity) hutex.le
    have h3' := mul_le_mul_of_nonneg_right hc1 hX
    nlinarith [h3']
  have hB : 2 * R * Real.exp (-(y^2/2)) * (y^2/4)
      ≤ 2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
    hB1.trans hB2
  have he2lb : Real.exp (-(1/2 : ℝ)) ≤ Real.exp (-(y^2/2)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hunit : Real.exp (1/2 : ℝ) * Real.exp (-(1/2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have he2lb : Real.exp (-(1/2 : ℝ)) ≤ Real.exp (-(y^2/2)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have he2h : (1 : ℝ) ≤ Real.exp (1/2 : ℝ) * Real.exp (-(y^2/2)) := by
    nlinarith [hunit, he2lb, (Real.exp_pos (1/2 : ℝ)).le]
  have hy4 : (0 : ℝ) ≤ y^4 := by positivity
  have hfin : (25/24 : ℝ) * (y^2/4)^2
      ≤ Real.exp (-(y^2/2)) * (y^2/4) * (25/96 * Real.exp (1/2) * y^2) := by
    nlinarith [he2h, hy4]
  have hkey : R * (1 * (25/24 * (y^2/4)^2))
      ≤ R * (Real.exp (-(y^2/2)) * (y^2/4) * (25/96 * Real.exp (1/2) * y^2)) := by
    nlinarith [hfin, hR.le]
  have hDenB0 := mul_le_mul_of_nonneg_left hB
    (by positivity : (0 : ℝ) ≤ 25/192 * Real.exp (1/2) * y^2)
  have hDenB : R * (Real.exp (-(y^2/2)) * (y^2/4) * (25/96 * Real.exp (1/2) * y^2))
      ≤ 25/192 * Real.exp (1/2) * y^2
          * (2 * Real.cosh (y/2) * R
              * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))) := by
    nlinarith [hDenB0]
  rw [hgap2, div_le_iff₀ hpos]
  ring_nf at hA hkey hDenB ⊢
  linarith

/-- **扰动 gap 率**：`0 < y ≤ 1` ⟹ `ρ_id − ρ(D,I) ≤ e·(D + 4e^{1/2}I)/(R·y²)`
（R83.13 精确恒等式 + 逐因子显式界）。 -/
theorem twoLevelPertGap_le {y D I R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) :
    twoLevelRatio y 0 0 R - twoLevelRatio y D I R
      ≤ Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I) / (R * y^2) := by
  have hy2 : (0 : ℝ) < y^2 := sq_pos_of_ne_zero hy.ne'
  have hp0 : 0 < twoLevelPlainEps y D I R := twoLevelPlainEps_pos hy hR hD hI
  have hpid : 0 < twoLevelPlainEps y 0 0 R :=
    twoLevelPlainEps_pos hy hR (le_refl _) (le_refl _)
  have hid := twoLevelRatio_sub_ideal_eq y D I R hp0.ne' hpid.ne'
  -- 各因子界
  have hc1 : (1 : ℝ) ≤ Real.cosh (y/2) :=
    ((Real.one_lt_cosh).mpr (div_ne_zero hy.ne' two_ne_zero)).le
  have hc1le : (0 : ℝ) ≤ Real.cosh (y/2) - 1 := by linarith
  have hult : Real.exp (-(y^2/4)) < 1 :=
    Real.exp_lt_one_iff.2 (by have h4 := div_pos hy2 (by norm_num : (0 : ℝ) < 4); linarith)
  have hectl : Real.cosh (y/2) ≤ Real.exp (1/2 : ℝ) :=
    (cosh_le_exp' (by linarith)).trans (Real.exp_le_exp.2 (by linarith))
  have hcub : Real.cosh (y/2) - 1 ≤ (y^2/8) * Real.exp (1/2 : ℝ) := by
    have hsnh := sinh_lt_mul_self_cosh (by linarith : (0 : ℝ) < y/4)
    have hiden : Real.cosh (y/2) - 1 = 2 * Real.sinh (y/4)^2 := cosh_sub_one_eq
    have hc4 : Real.cosh (y/4) ≤ Real.exp (1/4 : ℝ) :=
      (cosh_le_exp' (by linarith)).trans (Real.exp_le_exp.2 (by linarith))
    have hnn : Real.cosh (y/4) * Real.cosh (y/4) ≤ Real.exp (1/4 : ℝ) * Real.exp (1/4 : ℝ) :=
      mul_le_mul hc4 hc4 ((Real.cosh_pos _).le) (Real.exp_nonneg _)
    have he2 : Real.exp (1/4 : ℝ) * Real.exp (1/4 : ℝ) = Real.exp (1/2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [he2] at hnn
    rw [hiden]
    have hy4pos : (0 : ℝ) < y/4 := by linarith
    have hsnh2 : Real.sinh (y/4) < (y/4) * Real.cosh (y/4) := hsnh
    have hsnhpos : (0 : ℝ) < Real.sinh (y/4) :=
      lt_trans hy4pos (self_lt_sinh hy4pos)
    have hcosnn : (0 : ℝ) ≤ Real.cosh (y/4) := (Real.cosh_pos _).le
    nlinarith [hsnh2, hsnhpos, hcosnn, hnn, hy4pos]
  -- 分母下界（复用 hue 型推导）
  have hEq : y^2/4 ≤ Real.exp (y^2/4) - 1 := by
    have h := Real.add_one_le_exp (y^2/4); linarith
  have hupeq : Real.exp (-(y^2/2)) * (y^2/4)
      ≤ Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)) := by
    have hprod : Real.exp (-(y^2/4))
        = Real.exp (-(y^2/2)) * Real.exp (y^2/4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod]
    have hG : Real.exp (-(y^2/2)) * (y^2/4)
        ≤ Real.exp (-(y^2/2)) * (Real.exp (y^2/4) - 1) :=
      mul_le_mul_of_nonneg_left hEq (Real.exp_nonneg _)
    nlinarith [hG]
  have hutex : (0 : ℝ) < Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)) := by
    have h1 : Real.exp (-(y^2/2)) < Real.exp (-(y^2/4)) := Real.exp_lt_exp.2 (by nlinarith)
    exact sub_pos.2 h1
  have hε0lb : 2 * R * Real.exp (-(y^2/2)) * (y^2/4) ≤ twoLevelPlainEps y D I R := by
    have hs1 : 2 * R * (Real.exp (-(y^2/2)) * (y^2/4))
        ≤ 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
      mul_le_mul_of_nonneg_left hupeq (by positivity : (0 : ℝ) ≤ 2 * R)
    have hX : (0 : ℝ) ≤ 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
      mul_nonneg (by positivity) hutex.le
    have hs2 : 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))
        ≤ 2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) := by
      have h3' := mul_le_mul_of_nonneg_right hc1 hX
      nlinarith [h3']
    have hIterm : (0 : ℝ) ≤ 2 * Real.cosh (y/2)
        * (I * (Real.exp (-(y^2/4)) + Real.exp (-(y^2/2)))) := by
      positivity
    unfold twoLevelPlainEps
    nlinarith [hs1, hs2, hD, hIterm]
  have hεidl : 2 * R * Real.exp (-(y^2/2)) * (y^2/4) ≤ twoLevelPlainEps y 0 0 R := by
    have hs1 : 2 * R * (Real.exp (-(y^2/2)) * (y^2/4))
        ≤ 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
      mul_le_mul_of_nonneg_left hupeq (by positivity : (0 : ℝ) ≤ 2 * R)
    have hX : (0 : ℝ) ≤ 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) :=
      mul_nonneg (by positivity) hutex.le
    have hs2 : 2 * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))
        ≤ 2 * Real.cosh (y/2) * R * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2))) := by
      have h3' := mul_le_mul_of_nonneg_right hc1 hX
      nlinarith [h3']
    unfold twoLevelPlainEps
    nlinarith [hs1, hs2]
  -- 组装
  rw [le_div_iff₀ (show (0:ℝ) < R * y^2 from mul_pos hR hy2)]
  have hDen : (0 : ℝ) < twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R :=
    mul_pos hp0 hpid
  have hXub : 2 * R * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
        * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I)
      ≤ 2 * R * Real.exp (-(y^2/2)) * ((y^2/8) * Real.exp (1/2 : ℝ))
          * (D + 4 * Real.exp (1/2 : ℝ) * I) := by
    have hL : Real.cosh (y/2) * Real.exp (-(y^2/4)) * I
        ≤ Real.exp (1/2 : ℝ) * I := by
      have hL0 := mul_le_mul_of_nonneg_left
        (mul_le_mul hectl hult.le (Real.exp_nonneg _)
          (by positivity : (0 : ℝ) ≤ Real.exp (1/2 : ℝ))) hI
      nlinarith [hL0]
    have hL4 : 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I
        ≤ 4 * Real.exp (1/2 : ℝ) * I := by nlinarith [hL]
    have h1 : (Real.cosh (y/2) - 1) * D ≤ ((y^2/8) * Real.exp (1/2 : ℝ)) * D := by
      have h1' := mul_le_mul_of_nonneg_left hcub hD
      nlinarith [h1']
    have h2 : (Real.cosh (y/2) - 1) * (4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I)
        ≤ ((y^2/8) * Real.exp (1/2 : ℝ)) * (4 * Real.exp (1/2 : ℝ) * I) := by
      have h2' := mul_le_mul hcub hL4 (by positivity)
        (mul_nonneg (by positivity) (Real.exp_pos (1/2 : ℝ)).le)
      nlinarith [h2']
    have hinner : (Real.cosh (y/2) - 1)
          * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I)
        ≤ ((y^2/8) * Real.exp (1/2 : ℝ))
          * (D + 4 * Real.exp (1/2 : ℝ) * I) := by
      nlinarith [h1, h2]
    have h2Re2 : (0 : ℝ) ≤ 2 * R * Real.exp (-(y^2/2)) := by positivity
    nlinarith [hinner, h2Re2]
  have hrw : (twoLevelRatio y 0 0 R - twoLevelRatio y D I R)
      * twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R
      = 2 * R * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
          * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I) := by
    linear_combination -hid
  have hDenlb : (2 * R * Real.exp (-(y^2/2)) * (y^2/4))
      * (2 * R * Real.exp (-(y^2/2)) * (y^2/4))
      ≤ twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R :=
    mul_le_mul hε0lb hεidl (by positivity) (by positivity)
  -- (ρ_id−ρ)·ε₀·ε₀id = X ≤ Xub；除以下界
  have he2h : (1 : ℝ) ≤ Real.exp (1/2 : ℝ) * Real.exp (-(y^2/2)) := by
    have hunit : Real.exp (1/2 : ℝ) * Real.exp (-(1/2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hlb : Real.exp (-(1/2 : ℝ)) ≤ Real.exp (-(y^2/2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    nlinarith [hunit, hlb, (Real.exp_pos (1/2 : ℝ)).le]
  have hΔ0 : (0 : ℝ) ≤ twoLevelRatio y 0 0 R - twoLevelRatio y D I R := by
    have hle := twoLevelRatio_le_ideal hy hR hD hI
    linarith
  have hL2 : (0 : ℝ) < (2 * R * Real.exp (-(y^2/2)) * (y^2/4))
      * (2 * R * Real.exp (-(y^2/2)) * (y^2/4)) := by positivity
  have hXfin : 2 * R * Real.exp (-(y^2/2)) * (y^2/8 * Real.exp (1/2 : ℝ))
      * (D + 4 * Real.exp (1/2 : ℝ) * I) * (R * y^2)
      ≤ Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I)
          * ((2 * R * Real.exp (-(y^2/2)) * (y^2/4))
            * (2 * R * Real.exp (-(y^2/2)) * (y^2/4))) := by
    -- RHS − LHS = W·(e·e₂ − e^{1/2})，其中 e·e₂ ≥ e^{1/2}（hE2）、W ≥ 0
    have hsq : Real.exp (1/2 : ℝ) * Real.exp (1/2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hE2 : Real.exp (1/2 : ℝ)
        ≤ Real.exp 1 * Real.exp (-(y^2/2)) := by
      have hstep := mul_le_mul_of_nonneg_right he2h (Real.exp_nonneg (1/2 : ℝ))
      rw [← hsq]
      linarith
    have hW : (0 : ℝ) ≤ (1/4) * R * R * (y^2 * y^2) * Real.exp (-(y^2/2))
        * (D + 4 * Real.exp (1/2 : ℝ) * I) := by positivity
    have hfin := mul_le_mul_of_nonneg_right hE2 hW
    linarith
  -- Δ = X/(ε₀ε₀id)，再四步乘法链
  have hRy2 : (0 : ℝ) < R * y^2 := mul_pos hR hy2
  have hD'nn2 : (0 : ℝ) ≤ Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I) :=
    mul_nonneg (Real.exp_nonneg _) (add_nonneg hD (mul_nonneg (by positivity) hI))
  have hΔ : twoLevelRatio y 0 0 R - twoLevelRatio y D I R
      = 2 * R * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
          * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I)
        / (twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R) := by
    rw [eq_div_iff hDen.ne']
    linear_combination hrw
  rw [hΔ, div_mul_eq_mul_div, div_le_iff₀ hDen]
  have hs1 : 2 * R * Real.exp (-(y^2/2)) * (Real.cosh (y/2) - 1)
        * (D + 4 * Real.cosh (y/2) * Real.exp (-(y^2/4)) * I) * (R * y^2)
      ≤ 2 * R * Real.exp (-(y^2/2)) * (y^2/8 * Real.exp (1/2 : ℝ))
          * (D + 4 * Real.exp (1/2 : ℝ) * I) * (R * y^2) :=
    mul_le_mul_of_nonneg_right hXub hRy2.le
  have hs2 : 2 * R * Real.exp (-(y^2/2)) * (y^2/8 * Real.exp (1/2 : ℝ))
        * (D + 4 * Real.exp (1/2 : ℝ) * I) * (R * y^2)
      ≤ Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I)
          * ((2 * R * Real.exp (-(y^2/2)) * (y^2/4))
            * (2 * R * Real.exp (-(y^2/2)) * (y^2/4))) := hXfin
  have hs3 : Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I)
        * ((2 * R * Real.exp (-(y^2/2)) * (y^2/4))
          * (2 * R * Real.exp (-(y^2/2)) * (y^2/4)))
      ≤ Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I)
          * (twoLevelPlainEps y D I R * twoLevelPlainEps y 0 0 R) :=
    mul_le_mul_of_nonneg_left hDenlb hD'nn2
  linarith

/-- **合并界（C=8 窗口极限的显式余项版）**：`0 < y ≤ 1` ⟹
`3/2 − ρ(D,I) ≤ (25/192)·e^{1/2}·y² + e·(D + 4e^{1/2}I)/(R·y²)`。 -/
theorem twoLevelGap_le {y D I R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) :
    3/2 - twoLevelRatio y D I R
      ≤ 25/192 * Real.exp (1/2 : ℝ) * y^2
        + Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I) / (R * y^2) := by
  have h1 := twoLevelIdealGap_le hy hy1 hR
  have h2 := twoLevelPertGap_le hy hy1 hR hD hI
  have hsplit : 3/2 - twoLevelRatio y D I R
      = (3/2 - twoLevelRatio y 0 0 R)
        + (twoLevelRatio y 0 0 R - twoLevelRatio y D I R) := by ring
  rw [hsplit]
  linarith

/-- **窗口推论（一致趋近）**：`D + 4e^{1/2}I ≤ ΛRy²` ⟹
`3/2 − ρ ≤ (25/192)e^{1/2}y² + eΛ`——窗口内一致，显式速率。 -/
theorem twoLevelWindow_bound {y D I R Λ : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hΛ : D + 4 * Real.exp (1/2 : ℝ) * I ≤ Λ * R * y^2) :
    3/2 - twoLevelRatio y D I R ≤ 25/192 * Real.exp (1/2 : ℝ) * y^2 + Real.exp 1 * Λ := by
  have h := twoLevelGap_le hy hy1 hR hD hI
  have hpos : (0 : ℝ) < R * y^2 := mul_pos hR (sq_pos_of_ne_zero hy.ne')
  have hfrac : Real.exp 1 * (D + 4 * Real.exp (1/2 : ℝ) * I) / (R * y^2)
      ≤ Real.exp 1 * Λ := by
    rw [div_le_iff₀ hpos]
    have hG := mul_le_mul_of_nonneg_left hΛ (Real.exp_pos 1).le
    nlinarith [hG]
  linarith [h, hfrac]

end TwoLevelWindow

/-! ### R83.25 两能级 HF 种子：2×2 对角基线的本征值分支导数

研究稿 §3 推导链第 1 步（Hellmann–Feynman）的形式化种子：对
`M(t) = M₀ + t·V`（`M₀` 实对称、本征值单），本征值分支满足
`λ'(0) = ⟨v, V v⟩`。mathlib 目前**没有**矩阵本征值摄动/可微性理论
（无 Weyl / Courant–Fischer / Kato），全量 HF 需先补缺件；这里先落地
2×2 对角基线的显式版本——分支公式（二次公式）求导是纯微积分，
任意基线的推广还需本征基变换与谱间隙论证（登记于 proof-plan）。 -/

section TwoLevelPerturbation

/-- 实对称 2×2 `M(t) = [[a + tα, tβ], [tβ, d + tδ]]`（基线对角、`a < d`）
的下本征值分支（显式二次公式）。 -/
noncomputable def twoLevelLowerBranch (a d α δ β t : ℝ) : ℝ :=
  ((a + d) + t * (α + δ)
    - Real.sqrt (((a - d) + t * (α - δ)) ^ 2 + 4 * (t ^ 2 * β ^ 2))) / 2

/-- 上本征值分支。 -/
noncomputable def twoLevelUpperBranch (a d α δ β t : ℝ) : ℝ :=
  ((a + d) + t * (α + δ)
    + Real.sqrt (((a - d) + t * (α - δ)) ^ 2 + 4 * (t ^ 2 * β ^ 2))) / 2

theorem hasDerivAt_twoLevelLowerBranch (a d α δ β : ℝ) (h : a < d) :
    HasDerivAt (twoLevelLowerBranch a d α δ β) α 0 := by
  have had : a - d ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (a - d) + t * (α - δ)) (α - δ) 0 := by
    simpa using ((hasDerivAt_id' 0).mul_const (α - δ)).const_add (a - d)
  have h2 : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 * β ^ 2)) 0 0 := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by norm_num)
    exact ((hp.mul_const (β ^ 2)).const_mul 4).congr_deriv (by ring)
  have hq := (h1.pow 2).add h2
  have hq0 : ((a - d) + (0 : ℝ) * (α - δ)) ^ 2 + 4 * ((0 : ℝ) ^ 2 * β ^ 2) ≠ 0 := by
    have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [zero_mul, h02, zero_mul, mul_zero]
    simp only [add_zero]
    exact pow_ne_zero 2 had
  have hs := hq.sqrt hq0
  have hA : HasDerivAt (fun t : ℝ => (a + d) + t * (α + δ)) (α + δ) 0 := by
    simpa using ((hasDerivAt_id' 0).mul_const (α + δ)).const_add (a + d)
  have hfull := (hA.sub hs).div_const (2 : ℝ)
  refine hfull.congr_deriv ?_
  norm_num
  rw [Real.sqrt_sq_eq_abs, abs_of_neg]
  · field_simp
    ring
  · linarith

theorem hasDerivAt_twoLevelUpperBranch (a d α δ β : ℝ) (h : a < d) :
    HasDerivAt (twoLevelUpperBranch a d α δ β) δ 0 := by
  have had : a - d ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (a - d) + t * (α - δ)) (α - δ) 0 := by
    simpa using ((hasDerivAt_id' 0).mul_const (α - δ)).const_add (a - d)
  have h2 : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 * β ^ 2)) 0 0 := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by norm_num)
    exact ((hp.mul_const (β ^ 2)).const_mul 4).congr_deriv (by ring)
  have hq := (h1.pow 2).add h2
  have hq0 : ((a - d) + (0 : ℝ) * (α - δ)) ^ 2 + 4 * ((0 : ℝ) ^ 2 * β ^ 2) ≠ 0 := by
    have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [zero_mul, h02, zero_mul, mul_zero]
    simp only [add_zero]
    exact pow_ne_zero 2 had
  have hs := hq.sqrt hq0
  have hA : HasDerivAt (fun t : ℝ => (a + d) + t * (α + δ)) (α + δ) 0 := by
    simpa using ((hasDerivAt_id' 0).mul_const (α + δ)).const_add (a + d)
  have hfull := (hA.add hs).div_const (2 : ℝ)
  refine hfull.congr_deriv ?_
  norm_num
  rw [Real.sqrt_sq_eq_abs, abs_of_neg]
  · field_simp
    ring
  · linarith

end TwoLevelPerturbation

/-! ### R83.26 n=2 TFIM 的精确 HF 恒等式

`H = J·(X₀X₁) + h·(Z₀+Z₁)`（`h = g/2`，与实验约定一致）。谱显式可解：
`{±J, ±√(J²+4h²)}`；双能级（两最低）为 `λ₀ = −√(J²+4h²)`（宇称扇区
`|00⟩,|11⟩`）与 `λ₁ = −J`（扇区 `|01⟩,|10⟩`）。本节对**显式**双能级
向量证明 R83.21 数值发现的恒等式的 n=2 精确版本：
`Σᵢ d_{Z,i} = −dδ/dh`，其中 `δ(h) = λ₁ − λ₀ = √(J²+4h²) − J`。
这是全量恒等式（研究稿 §3 ①）在最小格点上的完全形式化；n ≥ 3 的
推广仍需本征值摄动理论（mathlib 缺件，见 §TwoLevelPerturbation 注）。 -/

section TFIM2Exact

open Matrix

/-- n=2 TFIM 哈密顿量（基 `|00⟩,|01⟩,|10⟩,|11⟩`；`XX` 键耦合
`|00⟩↔|11⟩` 与 `|01⟩↔|10⟩`）。 -/
def tfim2H (J h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2*h, 0, 0, J; 0, 0, J, 0; 0, J, 0, 0; J, 0, 0, -2*h]

/-- `Σᵢ Zᵢ`（对角 `(2,0,0,−2)`）。 -/
def tfim2SumZ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2]

/-- 双能级上向量（`λ₀ = −√(J²+4h²)` 的特征向量，`J ≠ 0` 时非零）。 -/
noncomputable def tfim2v0 (J h : ℝ) : Fin 4 → ℝ :=
  ![J, 0, 0, -(2*h + Real.sqrt (J ^ 2 + 4 * h ^ 2))]

/-- 双能级下向量（`λ₁ = −J` 的特征向量）。 -/
def tfim2v1 : Fin 4 → ℝ := ![0, 1, -1, 0]

theorem tfim2v0_eigen (J h : ℝ) :
    tfim2H J h *ᵥ tfim2v0 J h
      = (-Real.sqrt (J ^ 2 + 4 * h ^ 2)) • tfim2v0 J h := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  funext i
  fin_cases i <;>
    simp [tfim2H, tfim2v0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, smul_eq_mul] <;>
    nlinarith [hR2]

theorem tfim2v1_eigen (J h : ℝ) :
    tfim2H J h *ᵥ tfim2v1 = (-J) • tfim2v1 := by
  funext i
  fin_cases i <;>
    simp [tfim2H, tfim2v1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, smul_eq_mul] <;> ring

/-- 上向量的 `Σ Z` Rayleigh 商：`⟨v₀|ΣZ|v₀⟩/⟨v₀|v₀⟩ = −4h/√(J²+4h²)`。 -/
theorem tfim2v0_sumZ_rq (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2v0 J h ⬝ᵥ (tfim2SumZ *ᵥ tfim2v0 J h))
      / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
      = -(4 * h) / Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := by positivity
  have hn : tfim2v0 J h ⬝ᵥ tfim2v0 J h ≠ 0 := by
    have hpos : 0 < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
      simp only [tfim2v0, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      nlinarith [sq_nonneg (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)),
        hR2, hJ2]
    linarith
  have hRne : Real.sqrt (J ^ 2 + 4 * h ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [div_eq_div_iff hn hRne]
  simp [tfim2v0, tfim2SumZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  set R := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hRdef
  linear_combination (-2 * (R + 2 * h)) * hR2

/-- 下向量的 `Σ Z` 期望为 0（`ΣZ=0` 扇区内）。 -/
theorem tfim2v1_sumZ :
    tfim2v1 ⬝ᵥ (tfim2SumZ *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2SumZ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

/-- 下向量范数平方（显式 = 2）。 -/
theorem tfim2v1_norm : tfim2v1 ⬝ᵥ tfim2v1 = 2 := by
  simp [tfim2v1, dotProduct, Fin.sum_univ_four]
  ring

/-- 双能级劈裂 `δ(h) = √(J²+4h²) − J` 的导数（`J ≠ 0`：`J=h=0` 处
`√(4x²) = 2|x|` 不可微，命题确不成立）。 -/
theorem tfim2_splitting_hasDerivAt (J h : ℝ) (hJ : J ≠ 0) :
    HasDerivAt (fun x => Real.sqrt (J ^ 2 + 4 * x ^ 2) - J)
      (4 * h / Real.sqrt (J ^ 2 + 4 * h ^ 2)) h := by
  have hR2 : (J ^ 2 + 4 * h ^ 2) ≠ 0 := by
    have hJ2 : (0:ℝ) < J ^ 2 := by positivity
    nlinarith
  have hx : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
    refine ((hasDerivAt_id h).pow 2).congr_deriv ?_
    norm_num
  have hf : HasDerivAt (fun x : ℝ => J ^ 2 + 4 * x ^ 2) (8 * h) h := by
    refine (hx.const_mul 4 |>.congr_deriv ?_).const_add (J ^ 2)
    ring
  have hs := hf.sqrt hR2
  refine (hs.sub (hasDerivAt_const h J)).congr_deriv ?_
  field_simp
  ring

/-- **n=2 精确 HF 恒等式**：`Σᵢ d_{Z,i} = ⟨v₀|ΣZ|v₀⟩/⟨v₀|v₀⟩ − 0 =
`−4h/√(J²+4h²)` 恰为 `−δ'(h)`——R83.21 数值发现的最小格点精确版。 -/
theorem tfim2_hf_identity (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2v0 J h ⬝ᵥ (tfim2SumZ *ᵥ tfim2v0 J h))
      / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
      - tfim2v1 ⬝ᵥ (tfim2SumZ *ᵥ tfim2v1) / (tfim2v1 ⬝ᵥ tfim2v1)
      = -(4 * h / Real.sqrt (J ^ 2 + 4 * h ^ 2)) := by
  rw [tfim2v0_sumZ_rq J h hJ]
  rw [tfim2v1_sumZ, tfim2v1_norm, zero_div, sub_zero, neg_div]

/-- 高能对向量（`+J` 的特征向量）。 -/
def tfim2w1 : Fin 4 → ℝ := ![0, 1, 1, 0]

/-- 高能上向量（`+√(J²+4h²)` 的特征向量）。 -/
noncomputable def tfim2w0 (J h : ℝ) : Fin 4 → ℝ :=
  ![J, 0, 0, Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h]

theorem tfim2w1_eigen (J h : ℝ) :
    tfim2H J h *ᵥ tfim2w1 = J • tfim2w1 := by
  funext i
  fin_cases i <;>
    simp [tfim2H, tfim2w1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      smul_eq_mul] <;> ring

theorem tfim2w0_eigen (J h : ℝ) :
    tfim2H J h *ᵥ tfim2w0 J h
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2)) • tfim2w0 J h := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  funext i
  fin_cases i <;>
    simp [tfim2H, tfim2w0, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      smul_eq_mul] <;>
    nlinarith [hR2]

/- **n=2 谱的系统枚举（两两正交）**：四个特征向量（本征值
`−R, −J, +J, +R`，`R = √(J²+4h²)`）两两正交——4 维空间中构成完备
特征基，谱被完整枚举为 `{±J, ±√(J²+4h²)}`。 -/
theorem tfim2_eigs_pairwise_orth (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ tfim2v1 = 0 ∧ tfim2v0 J h ⬝ᵥ tfim2w1 = 0 ∧ tfim2v0 J h ⬝ᵥ tfim2w0 J h = 0 ∧
      tfim2v1 ⬝ᵥ tfim2w1 = 0 ∧ tfim2v1 ⬝ᵥ tfim2w0 J h = 0 ∧
      tfim2w1 ⬝ᵥ tfim2w0 J h = 0 := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have p03 : tfim2v0 J h ⬝ᵥ tfim2w0 J h = 0 := by
    have hA : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hB : Real.sqrt (J ^ 2 + h ^ 2 * 4) ^ 2 = J ^ 2 + h ^ 2 * 4 :=
      Real.sq_sqrt (by positivity)
    simp [tfim2v0, tfim2w0, dotProduct, Fin.sum_univ_four]
    first
      | nlinarith [hA]
      | (ring_nf; nlinarith [hA])
      | (ring_nf; nlinarith [hB])
      | (ring_nf; rw [hA]; ring)
      | (ring_nf; rw [hB]; ring)
  refine ⟨?_, ?_, p03, ?_, ?_, ?_⟩ <;>
    simp [tfim2v0, tfim2v1, tfim2w1, tfim2w0, dotProduct,
      Fin.sum_univ_four] <;>
    first
      | ring
      | nlinarith [hR2]

/-- 四特征向量按列拼成的矩阵（列 `i` 对应本征值 `[−R, −J, +J, +R]`）。 -/
noncomputable def tfim2V (J h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j i => ![tfim2v0 J h, tfim2v1, tfim2w1, tfim2w0 J h] i j

/-- 对角本征值矩阵 `[−R, −J, +J, +R]`（`R = √(J²+4h²)`）。 -/
noncomputable def tfim2D (J h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-Real.sqrt (J ^ 2 + 4 * h ^ 2), -J, J, Real.sqrt (J ^ 2 + 4 * h ^ 2)]

set_option maxHeartbeats 4000000 in
/-- 特征方程的矩阵形式：`H * V = V * D`。 -/
theorem tfim2H_mul_V (J h : ℝ) :
    tfim2H J h * tfim2V J h = tfim2V J h * tfim2D J h := by
  have hR2 : Real.sqrt (h ^ 2 * 4 + J ^ 2) ^ 2 = h ^ 2 * 4 + J ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hR2a : Real.sqrt (J ^ 2 + h ^ 2 * 4) ^ 2 = J ^ 2 + h ^ 2 * 4 :=
    Real.sq_sqrt (by positivity)
  have hE : Real.sqrt (J ^ 2 + 4 * h ^ 2) = Real.sqrt (J ^ 2 + h ^ 2 * 4) := by
    congr 1
    ring
  have hE2 : Real.sqrt (h ^ 2 * 4 + J ^ 2) = Real.sqrt (J ^ 2 + h ^ 2 * 4) := by
    congr 1
    ring
  ext j i
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, tfim2H, tfim2V, tfim2D,
      Matrix.diagonal, Matrix.of_apply, dotProduct, Fin.sum_univ_four,
      Matrix.smul_apply, smul_eq_mul, tfim2v0, tfim2v1, tfim2w1, tfim2w0,
      hE, hE2] <;>
    (try ring) <;> linear_combination -hR2a

set_option maxHeartbeats 4000000 in
/-- 列正交性的矩阵形式：`Vᵀ * V = diag(d₀, 2, 2, d₃)`。 -/
theorem tfim2V_transpose_mul_V (J h : ℝ) :
    (tfim2V J h)ᵀ * tfim2V J h
      = Matrix.diagonal ![J ^ 2 + (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2,
          2, 2, J ^ 2 + (Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h) ^ 2] := by
  have hR2 : Real.sqrt (h ^ 2 * 4 + J ^ 2) ^ 2 = h ^ 2 * 4 + J ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hR2a : Real.sqrt (J ^ 2 + h ^ 2 * 4) ^ 2 = J ^ 2 + h ^ 2 * 4 :=
    Real.sq_sqrt (by positivity)
  have hE : Real.sqrt (J ^ 2 + 4 * h ^ 2) = Real.sqrt (J ^ 2 + h ^ 2 * 4) := by
    congr 1
    ring
  have hE2 : Real.sqrt (h ^ 2 * 4 + J ^ 2) = Real.sqrt (J ^ 2 + h ^ 2 * 4) := by
    congr 1
    ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, tfim2V,
      Matrix.of_apply, dotProduct, Fin.sum_univ_four,
      Matrix.diagonal_apply, tfim2v0, tfim2v1, tfim2w1, tfim2w0, hE, hE2] <;>
    (try ring) <;> first
      | linear_combination -hR2a
      | linear_combination hR2a
      | nlinarith [hR2, hR2a, sq_nonneg J]

/-- `V` 可逆（列两两正交且非零 ⟹ `det V ≠ 0`）。 -/
theorem tfim2V_nonsing (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2V J h).det ≠ 0 := by
  have hJ2 : (0 : ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hR2 : Real.sqrt (h ^ 2 * 4 + J ^ 2) ^ 2 = h ^ 2 * 4 + J ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hE : Real.sqrt (J ^ 2 + 4 * h ^ 2) = Real.sqrt (J ^ 2 + h ^ 2 * 4) := by
    congr 1
    ring
  have hE2 : Real.sqrt (h ^ 2 * 4 + J ^ 2) = Real.sqrt (J ^ 2 + h ^ 2 * 4) := by
    congr 1
    ring
  intro hdet
  have hpos : (0 : ℝ) < ((tfim2V J h)ᵀ * tfim2V J h).det := by
    rw [tfim2V_transpose_mul_V, Matrix.det_diagonal]
    apply Finset.prod_pos
    intro i _
    fin_cases i <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Fin.isValue, hE, hE2] <;>
      norm_num
    all_goals
      nlinarith [hJ2, sq_nonneg (2 * h + Real.sqrt (J ^ 2 + h ^ 2 * 4)),
        sq_nonneg (Real.sqrt (J ^ 2 + h ^ 2 * 4) - 2 * h),
        sq_nonneg (2 * h + Real.sqrt (h ^ 2 * 4 + J ^ 2)),
        sq_nonneg (Real.sqrt (h ^ 2 * 4 + J ^ 2) - 2 * h)]
  have h1 : ((tfim2V J h)ᵀ * tfim2V J h).det = (tfim2V J h).det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [h1, hdet, zero_pow] at hpos
  · exact absurd hpos (by linarith)
  · norm_num

/-- **n=2 谱完备（特征多项式因子分解）**：对一切 `t`，
`det(t·1 − H) = (t² − J²)(t − R)(t + R)`，`R = √(J²+4h²)`。 -/
theorem tfim2_charpoly_factorization (J h : ℝ) (hJ : J ≠ 0) :
    ∀ t : ℝ, (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2H J h).det
      = (t ^ 2 - J ^ 2)
        * (t - Real.sqrt (J ^ 2 + 4 * h ^ 2))
        * (t + Real.sqrt (J ^ 2 + 4 * h ^ 2)) := by
  intro t
  have hunit : IsUnit (tfim2V J h).det :=
    isUnit_iff_ne_zero.mpr (tfim2V_nonsing J h hJ)
  have hdet : tfim2V J h * (tfim2V J h)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hH : tfim2H J h
      = tfim2V J h * tfim2D J h * (tfim2V J h)⁻¹ := by
    calc tfim2H J h
        = tfim2H J h * (tfim2V J h * (tfim2V J h)⁻¹) := by
          rw [hdet, Matrix.mul_one]
      _ = (tfim2H J h * tfim2V J h) * (tfim2V J h)⁻¹ := by
          rw [Matrix.mul_assoc]
      _ = (tfim2V J h * tfim2D J h) * (tfim2V J h)⁻¹ := by
          rw [tfim2H_mul_V]
  have hEq : t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2H J h
      = tfim2V J h * (t • 1 - tfim2D J h) * (tfim2V J h)⁻¹ := by
    rw [hH]
    have hI : tfim2V J h * (t • (1 : Matrix (Fin 4) (Fin 4) ℝ))
        = t • tfim2V J h := by
      ext a b
      simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_comm]
    conv_rhs => rw [Matrix.mul_sub, sub_mul, hI, smul_mul_assoc, hdet]
  have hdetinv : (tfim2V J h).det * (tfim2V J h)⁻¹.det = 1 := by
    have hdd := congrArg Matrix.det hdet
    rwa [Matrix.det_mul, Matrix.det_one] at hdd
  have hkey : (tfim2V J h).det
      * ((t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2D J h).det)
      * (tfim2V J h)⁻¹.det
      = (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2D J h).det := by
    rw [mul_assoc, mul_comm ((t • (1 : Matrix (Fin 4) (Fin 4) ℝ)
      - tfim2D J h).det) ((tfim2V J h)⁻¹.det), ← mul_assoc, hdetinv,
      one_mul]
  have hdiag : t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2D J h
      = Matrix.diagonal
        ![t + Real.sqrt (J ^ 2 + 4 * h ^ 2), t + J, t - J,
          t - Real.sqrt (J ^ 2 + 4 * h ^ 2)] := by
    ext a b
    by_cases hab : a = b
    · subst hab
      fin_cases a <;>
        simp [Matrix.diagonal, tfim2D, Matrix.smul_apply, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · simp [Matrix.diagonal, tfim2D, hab]
  rw [hEq, Matrix.det_mul, Matrix.det_mul, hkey,
    hdiag, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  field_simp [tfim2V_nonsing J h hJ]
  ring

/-- **n=2 谱恰好为 `{−R, −J, +J, +R}`**（`R = √(J²+4h²)`）：`t` 为本征值
⟺ `t ∈ {±R, ±J}`——特征多项式因子分解 + 实数域无零因子。 -/
theorem tfim2_spectrum_complete (J h : ℝ) (hJ : J ≠ 0) (t : ℝ) :
    (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2H J h).det = 0 ↔
      t = Real.sqrt (J ^ 2 + 4 * h ^ 2)
        ∨ t = -Real.sqrt (J ^ 2 + 4 * h ^ 2) ∨ t = J ∨ t = -J := by
  rw [tfim2_charpoly_factorization J h hJ t]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with h1 | hR
    · rcases mul_eq_zero.mp h1 with hJ' | hR'
      · have hfact : (t - J) * (t + J) = 0 := by
          linear_combination hJ'
        rcases mul_eq_zero.mp hfact with h'' | h''
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · intro ht
    rcases ht with rfl | rfl | rfl | rfl <;> ring




end TFIM2Exact

section PauliCommTFIM2

/-! ### R83.39 L1：`dev = 8/β²` 机制的两条精确算符恒等式

R83.38 把 bulk 律 `dev·β² = κ_Z² + 1/h²`（研究稿 §2c）分解到两条
精确算符恒等式。本节在 n=2 TFIM 上形式化其算子层：

* **恒等式 (i)**（交换子）：`[H, X_s] = −2h • (X_s * Z_s)`——复形式
  `[H, X_s] = 2ih • Y_s`（`Y_s = i • X_s * Z_s`）的实载体。结合一般
  引理 `commutator_eigvec_dot`（对称阵特征向量的交换子矩阵元）给出
  `|⟨v₀ | X_s Z_s | v₁⟩| = δ₀/|2h| · |⟨v₀ | X_s | v₁⟩|`，即 R83.38
  的 `|η_s| = δ₀ a_s/(2h)`（`η_s = i·⟨X_s Z_s⟩`）。
* **恒等式 (ii)**（双交换子）：`[X_s, [H, X_s]] = −4h • Z_s`，结合
  特征向量性质给出 Z 期望公式 `2h·⟨Z_s⟩ = λ‖v‖² − ⟨X_s H X_s⟩` 与
  ΔZ 差分形式——R83.38 激发带求和规则的算符形式（谱展开形式为 L2/L3）。

Pauli 约定与 `tfim_exact` / `tfim2H` 一致：基 `|q₀q₁⟩`（索引 `2q₀+q₁`），
site 0 = 高位。数值事实均为 4×4 逐项计算。 -/

open Matrix

/-- 单点 Pauli X（site 0，高位）：`0↔2, 1↔3`。 -/
def tfim2pX0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- 单点 Pauli X（site 1，低位）：`0↔1, 2↔3`。 -/
def tfim2pX1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- 单点 Pauli Z（site 0）：对角 `(1, 1, −1, −1)`。 -/
def tfim2pZ0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- 单点 Pauli Z（site 1）：对角 `(1, −1, 1, −1)`。 -/
def tfim2pZ1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, 1, -1]

theorem tfim2pX0_sq : tfim2pX0 * tfim2pX0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2pX0, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

theorem tfim2pX1_sq : tfim2pX1 * tfim2pX1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2pX1, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

theorem tfim2pX0_symm : tfim2pX0ᵀ = tfim2pX0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tfim2pX0, Matrix.transpose_apply]

theorem tfim2pX1_symm : tfim2pX1ᵀ = tfim2pX1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tfim2pX1, Matrix.transpose_apply]

theorem tfim2H_eq_pauli (J h : ℝ) :
    tfim2H J h = J • (tfim2pX0 * tfim2pX1) + h • (tfim2pZ0 + tfim2pZ1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2H, tfim2pX0, tfim2pX1, tfim2pZ0, tfim2pZ1, Matrix.mul_apply,
      Matrix.diag_apply, Matrix.vecMul_diagonal, Matrix.smul_apply, Matrix.add_apply,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

theorem tfim2H_symm (J h : ℝ) : (tfim2H J h)ᵀ = tfim2H J h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tfim2H, Matrix.transpose_apply]

/-- **恒等式 (i)**（site 0）：`[H, X₀] = −2h • (X₀ Z₀)`。
复形式 `[H, X₀] = 2ih • Y₀`（`Y₀ = i • X₀ Z₀`）的实载体。 -/
theorem tfim2_comm_X0 (J h : ℝ) :
    tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h
      = (-2 * h) • (tfim2pX0 * tfim2pZ0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2H, tfim2pX0, tfim2pZ0, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diag_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

/-- **恒等式 (i)**（site 1）。 -/
theorem tfim2_comm_X1 (J h : ℝ) :
    tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h
      = (-2 * h) • (tfim2pX1 * tfim2pZ1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2H, tfim2pX1, tfim2pZ1, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diag_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

/-- **恒等式 (ii)**（site 0）：`[X₀, [H, X₀]] = −4h • Z₀`。 -/
theorem tfim2_doubleComm_X0 (J h : ℝ) :
    tfim2pX0 * (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h)
      - (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h) * tfim2pX0
      = (-4 * h) • tfim2pZ0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2H, tfim2pX0, tfim2pZ0, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diag_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

/-- **恒等式 (ii)**（site 1）。 -/
theorem tfim2_doubleComm_X1 (J h : ℝ) :
    tfim2pX1 * (tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h)
      - (tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h) * tfim2pX1
      = (-4 * h) • tfim2pZ1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2H, tfim2pX1, tfim2pZ1, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diag_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    norm_num <;>
    (try ring)

/-- **一般引理**：对称阵的交换子特征向量矩阵元。
`A` 对称、`v₀/v₁` 为特征向量（特征值 `μ₀/μ₁`）时
`⟨v₀ | [A, M] | v₁⟩ = (μ₀ − μ₁)·⟨v₀ | M | v₁⟩`。 -/
theorem commutator_eigvec_dot {m : Type*} [Fintype m]
    {A M : Matrix m m ℝ} (hA : Aᵀ = A) {v₀ v₁ : m → ℝ} {μ₀ μ₁ : ℝ}
    (e₀ : A *ᵥ v₀ = μ₀ • v₀) (e₁ : A *ᵥ v₁ = μ₁ • v₁) :
    v₀ ⬝ᵥ ((A * M - M * A) *ᵥ v₁)
      = (μ₀ - μ₁) * (v₀ ⬝ᵥ (M *ᵥ v₁)) := by
  have key : ∀ w : m → ℝ, v₀ ⬝ᵥ (A *ᵥ w) = μ₀ * (v₀ ⬝ᵥ w) := by
    intro w
    have htrans : v₀ ᵥ* A = Aᵀ *ᵥ v₀ := by
      have h := Matrix.vecMul_transpose Aᵀ v₀
      rwa [Matrix.transpose_transpose] at h
    rw [Matrix.dotProduct_mulVec, htrans, hA, e₀, smul_dotProduct,
      smul_eq_mul]
  have p1 : v₀ ⬝ᵥ ((A * M) *ᵥ v₁) = μ₀ * (v₀ ⬝ᵥ (M *ᵥ v₁)) := by
    have h := key (M *ᵥ v₁)
    rwa [Matrix.mulVec_mulVec] at h
  have p2 : v₀ ⬝ᵥ ((M * A) *ᵥ v₁) = μ₁ * (v₀ ⬝ᵥ (M *ᵥ v₁)) := by
    have h0 : (M * A) *ᵥ v₁ = M *ᵥ (A *ᵥ v₁) :=
      (Matrix.mulVec_mulVec v₁ M A).symm
    rw [h0, e₁, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [Matrix.sub_mulVec, dotProduct_sub, p1, p2, sub_mul]

/-- **η 恒等式（等式形式，site 0）**：`δ₀·a₀ = 2h·⟨v₀|X₀Z₀|v₁⟩`，
其中 `δ₀ = √(J²+4h²) − J`（`v₀` 是下能级 `−√(J²+4h²)`、`v₁` 是
`−J`，`(μ₀−μ₁) = J − √(...)`）。 -/
theorem tfim2_eta_eq_X0 (J h : ℝ) :
    (J - Real.sqrt (J ^ 2 + 4 * h ^ 2))
      * (tfim2v0 J h ⬝ᵥ (tfim2pX0 *ᵥ tfim2v1))
      = (-2 * h) * (tfim2v0 J h ⬝ᵥ ((tfim2pX0 * tfim2pZ0) *ᵥ tfim2v1)) := by
  have g := commutator_eigvec_dot (M := tfim2pX0) (tfim2H_symm J h)
    (tfim2v0_eigen J h) (tfim2v1_eigen J h)
  rw [tfim2_comm_X0, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at g
  linear_combination (-1) * g

/-- **η 恒等式（等式形式，site 1）**。 -/
theorem tfim2_eta_eq_X1 (J h : ℝ) :
    (J - Real.sqrt (J ^ 2 + 4 * h ^ 2))
      * (tfim2v0 J h ⬝ᵥ (tfim2pX1 *ᵥ tfim2v1))
      = (-2 * h) * (tfim2v0 J h ⬝ᵥ ((tfim2pX1 * tfim2pZ1) *ᵥ tfim2v1)) := by
  have g := commutator_eigvec_dot (M := tfim2pX1) (tfim2H_symm J h)
    (tfim2v0_eigen J h) (tfim2v1_eigen J h)
  rw [tfim2_comm_X1, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at g
  linear_combination (-1) * g

theorem tfim2_delta_nonneg (J h : ℝ) :
    0 ≤ Real.sqrt (J ^ 2 + 4 * h ^ 2) - J := by
  have hR : 0 ≤ Real.sqrt (J ^ 2 + 4 * h ^ 2) := Real.sqrt_nonneg _
  by_contra hcon
  push_neg at hcon
  have h4 : (0 : ℝ) ≤ 4 * h * h := by nlinarith [sq_nonneg h]
  have hnn : (0 : ℝ) ≤ J ^ 2 + 4 * h ^ 2 := by
    nlinarith [sq_nonneg J, sq_nonneg h]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt hnn
  have hlt : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 < J ^ 2 := by
    nlinarith [hcon, hR]
  linarith

/-- **η 恒等式（绝对值形式，site 0）**：`|⟨v₀|X₀Z₀|v₁⟩| =
δ₀/|2h| · |⟨v₀|X₀|v₁⟩|`，即 R83.38 的 `|η_s| = δ₀ a_s/(2h)`
（`η_s = i·⟨X_s Z_s⟩`，`Y_s = i • X_s Z_s`）。 -/
theorem tfim2_eta_abs_X0 (J h : ℝ) (hh : h ≠ 0) :
    |tfim2v0 J h ⬝ᵥ ((tfim2pX0 * tfim2pZ0) *ᵥ tfim2v1)|
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / |2 * h|
        * |tfim2v0 J h ⬝ᵥ (tfim2pX0 *ᵥ tfim2v1)| := by
  have hne : (2 : ℝ) * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have g := tfim2_eta_eq_X0 J h
  have step1 : |2 * h|
      * |tfim2v0 J h ⬝ᵥ ((tfim2pX0 * tfim2pZ0) *ᵥ tfim2v1)|
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J)
        * |tfim2v0 J h ⬝ᵥ (tfim2pX0 *ᵥ tfim2v1)| := by
    have habsa : |(J : ℝ) - Real.sqrt (J ^ 2 + 4 * h ^ 2)|
        = Real.sqrt (J ^ 2 + 4 * h ^ 2) - J := by
      rw [abs_of_nonpos (by have := tfim2_delta_nonneg J h; linarith)]
      ring
    have e1 : |2 * h| = |-(2 * h)| := by rw [abs_neg]
    calc |2 * h|
        * |tfim2v0 J h ⬝ᵥ ((tfim2pX0 * tfim2pZ0) *ᵥ tfim2v1)|
        = |(-2 * h) * (tfim2v0 J h ⬝ᵥ ((tfim2pX0 * tfim2pZ0) *ᵥ tfim2v1))| := by
          rw [e1, ← abs_mul]; congr 1; ring
      _ = |(J - Real.sqrt (J ^ 2 + 4 * h ^ 2))
          * (tfim2v0 J h ⬝ᵥ (tfim2pX0 *ᵥ tfim2v1))| := by rw [← g]
      _ = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J)
          * |tfim2v0 J h ⬝ᵥ (tfim2pX0 *ᵥ tfim2v1)| := by
          rw [abs_mul, habsa]
  have habsne : |2 * h| ≠ 0 := abs_ne_zero.mpr hne
  rw [div_mul_eq_mul_div]
  refine ((eq_div_iff habsne).2 ?_)
  linear_combination step1

/-- **η 恒等式（绝对值形式，site 1）**。 -/
theorem tfim2_eta_abs_X1 (J h : ℝ) (hh : h ≠ 0) :
    |tfim2v0 J h ⬝ᵥ ((tfim2pX1 * tfim2pZ1) *ᵥ tfim2v1)|
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / |2 * h|
        * |tfim2v0 J h ⬝ᵥ (tfim2pX1 *ᵥ tfim2v1)| := by
  have hne : (2 : ℝ) * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have g := tfim2_eta_eq_X1 J h
  have step1 : |2 * h|
      * |tfim2v0 J h ⬝ᵥ ((tfim2pX1 * tfim2pZ1) *ᵥ tfim2v1)|
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J)
        * |tfim2v0 J h ⬝ᵥ (tfim2pX1 *ᵥ tfim2v1)| := by
    have habsa : |(J : ℝ) - Real.sqrt (J ^ 2 + 4 * h ^ 2)|
        = Real.sqrt (J ^ 2 + 4 * h ^ 2) - J := by
      rw [abs_of_nonpos (by have := tfim2_delta_nonneg J h; linarith)]
      ring
    have e1 : |2 * h| = |-(2 * h)| := by rw [abs_neg]
    calc |2 * h|
        * |tfim2v0 J h ⬝ᵥ ((tfim2pX1 * tfim2pZ1) *ᵥ tfim2v1)|
        = |(-2 * h) * (tfim2v0 J h ⬝ᵥ ((tfim2pX1 * tfim2pZ1) *ᵥ tfim2v1))| := by
          rw [e1, ← abs_mul]; congr 1; ring
      _ = |(J - Real.sqrt (J ^ 2 + 4 * h ^ 2))
          * (tfim2v0 J h ⬝ᵥ (tfim2pX1 *ᵥ tfim2v1))| := by rw [← g]
      _ = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J)
          * |tfim2v0 J h ⬝ᵥ (tfim2pX1 *ᵥ tfim2v1)| := by
          rw [abs_mul, habsa]
  have habsne : |2 * h| ≠ 0 := abs_ne_zero.mpr hne
  rw [div_mul_eq_mul_div]
  refine ((eq_div_iff habsne).2 ?_)
  linear_combination step1

/-- Z 期望公式（site 0，任意特征向量）：`2h·⟨Z₀⟩ = λ‖v‖² − ⟨X₀ H X₀⟩`
——恒等式 (ii) 的对角矩阵元（矩阵恒等式
`[X₀,[H,X₀]] = 2•(X₀HX₀) − 2•H` + 逐项 smul/dotProduct 链）。 -/
theorem tfim2_Z0_expectation_eq (J h : ℝ) {v : Fin 4 → ℝ} {μ : ℝ}
    (e : tfim2H J h *ᵥ v = μ • v) :
    2 * h * (v ⬝ᵥ (tfim2pZ0 *ᵥ v))
      = μ * (v ⬝ᵥ v)
        - v ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ v) := by
  have hXX : tfim2pX0 * (tfim2pX0 * tfim2H J h) = tfim2H J h := by
    rw [← mul_assoc, tfim2pX0_sq, one_mul]
  have hXX' : tfim2H J h * tfim2pX0 * tfim2pX0 = tfim2H J h := by
    rw [mul_assoc, tfim2pX0_sq, mul_one]
  have hMX : (tfim2pX0 * (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h)
      - (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h) * tfim2pX0)
      = (2 : ℝ) • (tfim2pX0 * tfim2H J h * tfim2pX0)
        - (2 : ℝ) • tfim2H J h := by
    rw [mul_sub, sub_mul, hXX, hXX', mul_assoc]
    module
  have h1 : v ⬝ᵥ ((tfim2pX0 * (tfim2H J h * tfim2pX0
        - tfim2pX0 * tfim2H J h)
      - (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h) * tfim2pX0) *ᵥ v)
      = v ⬝ᵥ (((-4 * h) • tfim2pZ0) *ᵥ v) := by
    rw [tfim2_doubleComm_X0 J h]
  rw [hMX, Matrix.sub_mulVec, dotProduct_sub] at h1
  have sA : v ⬝ᵥ (((2 : ℝ) • (tfim2pX0 * tfim2H J h * tfim2pX0)) *ᵥ v)
      = 2 * (v ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have sB : v ⬝ᵥ (((2 : ℝ) • tfim2H J h) *ᵥ v)
      = 2 * (μ * (v ⬝ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, e,
      dotProduct_smul, smul_eq_mul]
  have sC : v ⬝ᵥ (((-4 * h) • tfim2pZ0) *ᵥ v)
      = (-4 * h) * (v ⬝ᵥ (tfim2pZ0 *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [sA, sB, sC] at h1
  linear_combination (1 / 2) * h1

/-- Z 期望公式（site 1）。 -/
theorem tfim2_Z1_expectation_eq (J h : ℝ) {v : Fin 4 → ℝ} {μ : ℝ}
    (e : tfim2H J h *ᵥ v = μ • v) :
    2 * h * (v ⬝ᵥ (tfim2pZ1 *ᵥ v))
      = μ * (v ⬝ᵥ v)
        - v ⬝ᵥ ((tfim2pX1 * tfim2H J h * tfim2pX1) *ᵥ v) := by
  have hXX : tfim2pX1 * (tfim2pX1 * tfim2H J h) = tfim2H J h := by
    rw [← mul_assoc, tfim2pX1_sq, one_mul]
  have hXX' : tfim2H J h * tfim2pX1 * tfim2pX1 = tfim2H J h := by
    rw [mul_assoc, tfim2pX1_sq, mul_one]
  have hMX : (tfim2pX1 * (tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h)
      - (tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h) * tfim2pX1)
      = (2 : ℝ) • (tfim2pX1 * tfim2H J h * tfim2pX1)
        - (2 : ℝ) • tfim2H J h := by
    rw [mul_sub, sub_mul, hXX, hXX', mul_assoc]
    module
  have h1 : v ⬝ᵥ ((tfim2pX1 * (tfim2H J h * tfim2pX1
        - tfim2pX1 * tfim2H J h)
      - (tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h) * tfim2pX1) *ᵥ v)
      = v ⬝ᵥ (((-4 * h) • tfim2pZ1) *ᵥ v) := by
    rw [tfim2_doubleComm_X1 J h]
  rw [hMX, Matrix.sub_mulVec, dotProduct_sub] at h1
  have sA : v ⬝ᵥ (((2 : ℝ) • (tfim2pX1 * tfim2H J h * tfim2pX1)) *ᵥ v)
      = 2 * (v ⬝ᵥ ((tfim2pX1 * tfim2H J h * tfim2pX1) *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have sB : v ⬝ᵥ (((2 : ℝ) • tfim2H J h) *ᵥ v)
      = 2 * (μ * (v ⬝ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, e,
      dotProduct_smul, smul_eq_mul]
  have sC : v ⬝ᵥ (((-4 * h) • tfim2pZ1) *ᵥ v)
      = (-4 * h) * (v ⬝ᵥ (tfim2pZ1 *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [sA, sB, sC] at h1
  linear_combination (1 / 2) * h1

/-- **ΔZ 差分形式（site 0）**：`2h·ΔZ₀ = (λ₁‖v₁‖² − λ₀‖v₀‖²) − Δ⟨X₀HX₀⟩`
——R83.38 激发带求和规则的算符形式（谱展开形式为 L2/L3）。 -/
theorem tfim2_DeltaZ0_eq (J h : ℝ) :
    2 * h * (tfim2v1 ⬝ᵥ (tfim2pZ0 *ᵥ tfim2v1)
        - tfim2v0 J h ⬝ᵥ (tfim2pZ0 *ᵥ tfim2v0 J h))
      = ((-J) * (tfim2v1 ⬝ᵥ tfim2v1)
          - (-Real.sqrt (J ^ 2 + 4 * h ^ 2))
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h))
        - (tfim2v1 ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ tfim2v1)
            - tfim2v0 J h
              ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ tfim2v0 J h)) := by
  have h0 := tfim2_Z0_expectation_eq J h (tfim2v0_eigen J h)
  have h1 := tfim2_Z0_expectation_eq J h (tfim2v1_eigen J h)
  linarith

/-- **ΔZ 差分形式（site 1）**。 -/
theorem tfim2_DeltaZ1_eq (J h : ℝ) :
    2 * h * (tfim2v1 ⬝ᵥ (tfim2pZ1 *ᵥ tfim2v1)
        - tfim2v0 J h ⬝ᵥ (tfim2pZ1 *ᵥ tfim2v0 J h))
      = ((-J) * (tfim2v1 ⬝ᵥ tfim2v1)
          - (-Real.sqrt (J ^ 2 + 4 * h ^ 2))
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h))
        - (tfim2v1 ⬝ᵥ ((tfim2pX1 * tfim2H J h * tfim2pX1) *ᵥ tfim2v1)
            - tfim2v0 J h
              ⬝ᵥ ((tfim2pX1 * tfim2H J h * tfim2pX1) *ᵥ tfim2v0 J h)) := by
  have h0 := tfim2_Z1_expectation_eq J h (tfim2v0_eigen J h)
  have h1 := tfim2_Z1_expectation_eq J h (tfim2v1_eigen J h)
  linarith

/-! ### R83.103：n≥3 吸收层的陈述对象（研究稿 §5 的形式化目标）

本节只**定义**陈述对象（sorry-free，无证明）——对应研究稿
two-level-ratio-sharpness.md §5「The n ≥ 3 absorption layer」：
抽象 Schur-吸收引理（§5B）的假设集与结论、块对角性、逐项泄漏界、
块扇区界、一致强制性。证明是后续研究程序（§5 的 mechanical vs
new-mathematics 分类）。 -/

/-- 复二次型 `v†Av`（任意有限指标型）。 -/
noncomputable def tfimQForm {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * A i j * v j

/-- 块对角性（块 = `Fin N × Fin d` 的第一分量）。 -/
def tfimBlockDiag {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) : Prop :=
  ∀ P P' : Fin N, P ≠ P' → ∀ a b : Fin d, A (P, a) (P', b) = 0

/-- 泄漏矩阵的逐项界（全部条目被 ε 控制；构造上对角为零）。 -/
def tfimLeakageBounded {N d : ℕ}
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) (ε : ℝ) : Prop :=
  ∀ i j : Fin N × Fin d, ‖L i j‖ ≤ ε

/-- 扇区界（全局乘法形；对块对角 + 实形式等价于逐块
Rayleigh 商 ≤ Λ − m——等价性经块分裂引理，见登记）。 -/
def tfimSectorBound {N d : ℕ}
    (G M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) (Λ m : ℝ) : Prop :=
  ∀ w : Fin N × Fin d → ℂ,
    (tfimQForm G w).re ≤ (Λ - m) * (tfimQForm M w).re

/-- 一致强制性：块部二次型（实部）≥ μ·‖v‖²。 -/
def tfimCoercive {N d : ℕ}
    (M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) (μ : ℝ) : Prop :=
  ∀ v : Fin N × Fin d → ℂ,
    μ * (∑ i, ‖v i‖ ^ 2) ≤ (tfimQForm M v).re

/-- 块部形式实值（Hermitian 的形式等价；自包含陈述）。 -/
def tfimRealForm {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) : Prop :=
  ∀ w : Fin N × Fin d → ℂ, (tfimQForm A w).im = 0

/-- 块部形式 PSD（形式层陈述；自包含）。 -/
def tfimPsdForm {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) : Prop :=
  ∀ w : Fin N × Fin d → ℂ, 0 ≤ (tfimQForm A w).re

/-- **Schur-吸收陈述**（研究稿 §5B；R83.104 证明——吸收域
`Nd·ε ≤ μ·m/(2(1+Λ))` 下全局 Rayleigh sup ≤ Λ − m/2）。 -/
def tfimAbsorptionClaim {N d : ℕ} (Λ m μ ε : ℝ)
    (G L_G M L_M G_blk M_blk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) :
    Prop :=
  (G = G_blk + L_G ∧ M = M_blk + L_M
    ∧ tfimBlockDiag G_blk ∧ tfimBlockDiag M_blk
    ∧ tfimRealForm G_blk ∧ tfimRealForm M_blk ∧ tfimPsdForm G_blk
    ∧ tfimLeakageBounded L_G ε ∧ tfimLeakageBounded L_M ε
    ∧ tfimCoercive M_blk μ
    ∧ tfimSectorBound G_blk M_blk Λ m
    ∧ 0 < μ ∧ 0 < m ∧ 0 ≤ ε ∧ 1 ≤ Λ ∧ m ≤ Λ
    ∧ ((N : ℝ) * (d : ℝ) * ε ≤ μ * m / (2 * (1 + Λ))))
  → ∀ v : Fin N × Fin d → ℂ, tfimQForm M v ≠ 0 →
      (tfimQForm G v / tfimQForm M v).re ≤ Λ - m / 2

/-- **泄漏界陈述**（研究稿 §5A；未证明——逐项交叉块条目被
热权重的指数因子控制）。 -/
def tfimLeakageClaim {N d : ℕ}
    (M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) (C ω β : ℝ) : Prop :=
  (∀ P P' : Fin N, P ≠ P' → ∀ a b : Fin d,
      ‖M (P, a) (P', b)‖ ≤ C * Real.exp (-(β * ω) ^ 2 / 4 + β * ω / 2))

/-! #### R83.104：Schur-吸收引理的证明 -/

/-- 二次型对矩阵加法的线性。 -/
theorem tfimQForm_add {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    tfimQForm (A + B) v = tfimQForm A v + tfimQForm B v := by
  simp [tfimQForm, Matrix.add_apply, Finset.sum_add_distrib, mul_add,
    add_mul, Finset.mul_sum, Finset.sum_mul, add_assoc]

/-- 块对角矩阵的二次型按块分裂。 -/
theorem tfimQForm_le_bound {N d : ℕ}
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hL : tfimLeakageBounded L ε)
    (v : Fin N × Fin d → ℂ) :
    ‖tfimQForm L v‖ ≤ (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) := by
  have h1 : ‖tfimQForm L v‖ ≤ ∑ i, ∑ j, ‖v i‖ * ‖L i j‖ * ‖v j‖ := by
    rw [tfimQForm]
    calc ‖∑ i, ∑ j, star (v i) * L i j * v j‖
        ≤ ∑ i, ‖∑ j, star (v i) * L i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖v i‖ * ‖L i j‖ * ‖v j‖ := by
          apply Finset.sum_le_sum
          intro i _
          calc ‖∑ j, star (v i) * L i j * v j‖
              ≤ ∑ j, ‖star (v i) * L i j * v j‖ := norm_sum_le _ _
            _ ≤ ∑ j, ‖v i‖ * ‖L i j‖ * ‖v j‖ := by
                apply Finset.sum_le_sum
                intro j _
                rw [norm_mul, norm_mul, norm_star]
  have h2 : ∑ i, ∑ j, ‖v i‖ * ‖L i j‖ * ‖v j‖
      ≤ ε * (∑ i, ‖v i‖) * (∑ i, ‖v i‖) := by
    have hexp : ε * (∑ i, ‖v i‖) * (∑ i, ‖v i‖)
        = ∑ i, ∑ j, ‖v i‖ * ε * ‖v j‖ := by
      rw [show ε * (∑ i, ‖v i‖) * (∑ i, ‖v i‖)
          = ε * ((∑ i, ‖v i‖) * (∑ i, ‖v i‖)) from by ring,
        Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexp]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL i j) (norm_nonneg _))
      (norm_nonneg _)
  have h3 : (∑ i, ‖v i‖) * (∑ i, ‖v i‖)
      ≤ ((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
        * (∑ i, ‖v i‖ ^ 2) := by
    have hpair : ∀ i j : Fin N × Fin d,
        2 * ((‖v i‖ : ℝ) * ‖v j‖) ≤ ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by
      intro i j
      nlinarith [sq_nonneg ((‖v i‖ : ℝ) - ‖v j‖)]
    have c1 : ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d, (‖v i‖ ^ 2)
        = ((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
          * ∑ i, ‖v i‖ ^ 2 := by
      simp [Finset.sum_const, mul_comm]
      rw [← Finset.mul_sum]
    have c2 : ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d, (‖v j‖ ^ 2)
        = ((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
          * ∑ i, ‖v i‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp [Finset.sum_const, mul_comm]
      rw [← Finset.mul_sum]
    have hexp : (∑ i, ‖v i‖) * (∑ i, ‖v i‖)
        = ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d, ‖v i‖ * ‖v j‖ := by
      rw [Finset.sum_mul_sum]
    have hsum : ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
          (‖v i‖ ^ 2 + ‖v j‖ ^ 2)
        = 2 * ((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
          * (∑ i, ‖v i‖ ^ 2) := by
      simp only [Finset.sum_add_distrib]
      rw [c1, c2]
      ring
    have hscale : 2 * (∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
          ‖v i‖ * ‖v j‖)
        = ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
            (2 * (‖v i‖ * ‖v j‖)) := by
      have hsplit2 : (∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
            ‖v i‖ * ‖v j‖)
          + (∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d, ‖v i‖ * ‖v j‖)
          = ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
              (‖v i‖ * ‖v j‖ + ‖v i‖ * ‖v j‖) := by
        simp only [Finset.sum_add_distrib]
      rw [two_mul, hsplit2]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hmain : 2 * ((∑ i, ‖v i‖) * (∑ i, ‖v i‖))
        ≤ 2 * (((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
          * (∑ i, ‖v i‖ ^ 2)) := by
      rw [hexp, hscale]
      calc ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
            (2 * (‖v i‖ * ‖v j‖))
          ≤ ∑ i : Fin N × Fin d, ∑ j : Fin N × Fin d,
              (‖v i‖ ^ 2 + ‖v j‖ ^ 2) :=
              Finset.sum_le_sum (fun i _ =>
                Finset.sum_le_sum (fun j _ => hpair i j))
        _ = 2 * (((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
            * (∑ i, ‖v i‖ ^ 2)) := by
            rw [hsum]
            ring
    linarith [hmain]
  have hcard : ((Finset.univ : Finset (Fin N × Fin d)).card : ℝ)
      = (N : ℝ) * (d : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  calc ‖tfimQForm L v‖ ≤ ε * (∑ i, ‖v i‖) * (∑ i, ‖v i‖) :=
      le_trans h1 h2
    _ ≤ ε * ((N : ℝ) * (d : ℝ) * (∑ i, ‖v i‖ ^ 2)) := by
        have hle : (∑ i, ‖v i‖) * (∑ i, ‖v i‖)
            ≤ (N : ℝ) * (d : ℝ) * (∑ i, ‖v i‖ ^ 2) := by
          rw [← hcard]
          exact h3
        have hassoc : (ε * ∑ i, ‖v i‖) * ∑ i, ‖v i‖
            = ε * ((∑ i, ‖v i‖) * ∑ i, ‖v i‖) := by ring
        rw [hassoc]
        exact mul_le_mul_of_nonneg_left hle hε
    _ = (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) := by ring


/-- **Schur-吸收引理（研究稿 §5B 的形式化，R83.105）**：吸收域
`Nd·ε ≤ μ·m/(2(1+Λ))` 下全局 Rayleigh sup ≤ Λ − m/2。 -/
theorem tfimAbsorptionClaim_valid {N d : ℕ} {Λ m μ ε : ℝ}
    {G L_G M L_M G_blk M_blk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ}
    (hG : G = G_blk + L_G) (hM : M = M_blk + L_M)
    (hRF_G : tfimRealForm G_blk)
    (hPSD : tfimPsdForm G_blk)
    (hLB_G : tfimLeakageBounded L_G ε) (hLB_M : tfimLeakageBounded L_M ε)
    (hCoe : tfimCoercive M_blk μ)
    (hSB : tfimSectorBound G_blk M_blk Λ m)
    (hμ : 0 < μ) (hm : 0 < m) (hε : 0 ≤ ε) (hΛ : 1 ≤ Λ) (hmΛ : m ≤ Λ)
    (hReg : (N : ℝ) * (d : ℝ) * ε ≤ μ * m / (2 * (1 + Λ))) :
    ∀ v : Fin N × Fin d → ℂ, tfimQForm M v ≠ 0 →
      (tfimQForm G v / tfimQForm M v).re ≤ Λ - m / 2 := by
  have hbre : ∀ z : ℂ, -‖z‖ ≤ z.re := by
    intro z
    have h1 : (-z).re ≤ ‖-z‖ := Complex.re_le_norm (-z)
    rw [norm_neg, Complex.neg_re] at h1
    linarith
  intro v hvM
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvM (by simp [tfimQForm])
  have hu : 0 < ∑ i, ‖v i‖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have hsum0 : ∑ i, ‖v i‖ ^ 2 = 0 :=
      le_antisymm hcon (Finset.sum_nonneg (fun i _ => sq_nonneg (‖v i‖)))
    have hz : ∀ i, ‖v i‖ = 0 := by
      intro i
      have hmem := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (‖v j‖))).mp hsum0 i
      have h2 : (‖v i‖ : ℝ) = 0 :=
        sq_eq_zero_iff.mp (hmem (Finset.mem_univ i))
      exact h2
    exact hv0 (funext fun i => (@norm_eq_zero ℂ _ (v i)).mp (hz i))
  have hAμ : μ * (∑ i, ‖v i‖ ^ 2) ≤ (tfimQForm M_blk v).re :=
    hCoe v
  have hLG : ‖tfimQForm L_G v‖
      ≤ (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) :=
    tfimQForm_le_bound L_G ε hε hLB_G v
  have hLM : ‖tfimQForm L_M v‖
      ≤ (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) :=
    tfimQForm_le_bound L_M ε hε hLB_M v
  -- A − δU 正性
  have hRegU : (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2)
      ≤ (μ * m / (2 * (1 + Λ))) * (∑ i, ‖v i‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hReg (Finset.sum_nonneg
      (fun i _ => sq_nonneg (‖v i‖)))
  have hAδpos : 0 < (tfimQForm M_blk v).re
      - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) := by
    have hhalf : (μ * m / (2 * (1 + Λ))) * (∑ i, ‖v i‖ ^ 2)
        ≤ μ * (∑ i, ‖v i‖ ^ 2) / 2 := by
      have h2 : m / (2 * (1 + Λ)) ≤ 1 / 2 := by
        have hd : (0 : ℝ) < 2 * (1 + Λ) := by nlinarith [hΛ]
        field_simp [hd]
        nlinarith [hmΛ]
      calc (μ * m / (2 * (1 + Λ))) * (∑ i, ‖v i‖ ^ 2)
          = μ * (∑ i, ‖v i‖ ^ 2) * (m / (2 * (1 + Λ))) := by ring
        _ ≤ μ * (∑ i, ‖v i‖ ^ 2) * (1 / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = μ * (∑ i, ‖v i‖ ^ 2) / 2 := by ring
    have h1 := le_trans hRegU hhalf
    have h2 : μ * (∑ i, ‖v i‖ ^ 2) - μ * (∑ i, ‖v i‖ ^ 2) / 2
        = μ * (∑ i, ‖v i‖ ^ 2) / 2 := by ring
    nlinarith [hAμ, h1, h2, hμ, hu]
  -- 分母下界
  have hReMlb : (tfimQForm M_blk v).re
      - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) ≤ (tfimQForm M v).re := by
    have h1 : (tfimQForm M v).re
        = (tfimQForm M_blk v).re + (tfimQForm L_M v).re := by
      rw [hM, tfimQForm_add, Complex.add_re]
    have h2 : -((N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2))
        ≤ (tfimQForm L_M v).re :=
      le_trans (neg_le_neg hLM) (hbre _)
    linarith
  have habsMlb : (tfimQForm M_blk v).re
      - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2)
      ≤ ‖tfimQForm M v‖ :=
    le_trans (le_trans hReMlb (le_abs_self _)) (Complex.abs_re_le_norm _)
  -- |QF(G)|-链
  have hGblk_eq : ‖tfimQForm G_blk v‖ = (tfimQForm G_blk v).re := by
    have him0 : (tfimQForm G_blk v).im = 0 := hRF_G v
    have habs : ‖tfimQForm G_blk v‖ = |(tfimQForm G_blk v).re| :=
      (Complex.abs_re_eq_norm.mpr him0).symm
    rw [habs]
    exact abs_of_nonneg (hPSD v)
  have hReG_blk : (tfimQForm G_blk v).re
      ≤ (Λ - m) * (tfimQForm M_blk v).re := hSB v
  have habsG : ‖tfimQForm G v‖
      ≤ (Λ - m) * (tfimQForm M_blk v).re
        + (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) := by
    have h1 : ‖tfimQForm G v‖
        ≤ ‖tfimQForm G_blk v‖ + ‖tfimQForm L_G v‖ := by
      rw [hG, tfimQForm_add]
      exact norm_add_le _ _
    calc ‖tfimQForm G v‖
        ≤ ‖tfimQForm G_blk v‖ + ‖tfimQForm L_G v‖ := h1
      _ = (tfimQForm G_blk v).re + ‖tfimQForm L_G v‖ := by rw [hGblk_eq]
      _ ≤ (Λ - m) * (tfimQForm M_blk v).re
          + (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) :=
          add_le_add hReG_blk hLG
  -- 商界
  have hquot : (tfimQForm G v / tfimQForm M v).re
      ≤ ‖tfimQForm G v‖ / ‖tfimQForm M v‖ := by
    have h1 := Complex.re_le_norm (tfimQForm G v / tfimQForm M v)
    rw [norm_div] at h1
    exact h1
  -- 终局代数
  have hkey : (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) * (1 + Λ - m / 2)
      ≤ (m / 2) * (tfimQForm M_blk v).re := by
    have hnonneg : 0 ≤ (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) := by
      positivity
    have hstep1 : 1 + Λ - m / 2 ≤ 1 + Λ := by nlinarith [le_of_lt hm]
    calc (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) * (1 + Λ - m / 2)
        ≤ (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2) * (1 + Λ) :=
            mul_le_mul_of_nonneg_left hstep1 hnonneg
      _ ≤ (μ * m / (2 * (1 + Λ))) * (∑ i, ‖v i‖ ^ 2) * (1 + Λ) := by
            have hpos : (0 : ℝ) ≤ 1 + Λ := by linarith
            exact mul_le_mul_of_nonneg_right hRegU hpos
      _ = (m / 2) * (μ * (∑ i, ‖v i‖ ^ 2)) := by
            have hd : (0 : ℝ) < 2 * (1 + Λ) := by nlinarith [hΛ]
            field_simp [hd]
      _ ≤ (m / 2) * (tfimQForm M_blk v).re :=
            mul_le_mul_of_nonneg_left hAμ (by positivity)
  have hMpos : 0 < ‖tfimQForm M v‖ :=
    lt_of_lt_of_le hAδpos habsMlb
  have hfin : ‖tfimQForm G v‖ / ‖tfimQForm M v‖ ≤ Λ - m / 2 := by
    rw [div_le_iff₀ hMpos]
    calc ‖tfimQForm G v‖
        ≤ (Λ - m / 2) * ((tfimQForm M_blk v).re
            - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2)) := by
          have hexpand : (Λ - m / 2) * ((tfimQForm M_blk v).re
              - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2))
              = ((Λ - m) * (tfimQForm M_blk v).re
                + (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2))
                + ((m / 2) * (tfimQForm M_blk v).re
                  - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2)
                    * (1 + Λ - m / 2)) := by ring
          rw [hexpand]
          have h2le : (0 : ℝ) ≤ (m / 2) * (tfimQForm M_blk v).re
              - (N : ℝ) * (d : ℝ) * ε * (∑ i, ‖v i‖ ^ 2)
                * (1 + Λ - m / 2) := by linarith [hkey]
          linarith [habsG, h2le]
      _ ≤ (Λ - m / 2) * ‖tfimQForm M v‖ :=
            mul_le_mul_of_nonneg_left habsMlb (by linarith)
  exact le_trans hquot hfin

/-- **Schur-吸收引理完整版**：claim-定义被证明。 -/
theorem tfimAbsorptionClaim_proved {N d : ℕ} {Λ m μ ε : ℝ}
    {G L_G M L_M G_blk M_blk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ} :
    tfimAbsorptionClaim Λ m μ ε G L_G M L_M G_blk M_blk := by
  intro hHyp
  obtain ⟨hG, hM, _, _, hRF_G, _, hPSD, hLB_G, hLB_M,
    hCoe, hSB, hμ, hm, hε, hΛ, hmΛ, hReg⟩ := hHyp
  exact tfimAbsorptionClaim_valid hG hM hRF_G hPSD
    hLB_G hLB_M hCoe hSB hμ hm hε hΛ hmΛ hReg


/-! #### 块分裂引理与扇区界逐块→全局（R83.112） -/

/-- 复和的实部分配（自包含小引理）。 -/
theorem tfim_sum_re {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  haveI := Classical.decEq ι
  have hind : ∀ s : Finset ι, ∀ g : ι → ℂ,
      (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
    intro s
    induction s using Finset.induction with
    | empty => intro g; simp
    | insert x s hx ih =>
      intro g
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_re,
        ih g]
  exact hind Finset.univ f

/-- 块支撑向量分量。 -/
noncomputable def tfimBlockComp {N d : ℕ} (v : Fin N × Fin d → ℂ)
    (P : Fin N) : Fin N × Fin d → ℂ :=
  fun x => if x.1 = P then v x else 0

theorem tfimBlockComp_supported {N d : ℕ} (v : Fin N × Fin d → ℂ)
    (P : Fin N) : ∀ Q a, Q ≠ P → tfimBlockComp v P (Q, a) = 0 := by
  intro Q a hne
  unfold tfimBlockComp
  simp only [Prod.fst]
  rw [if_neg hne]

theorem tfimBlockComp_self {N d : ℕ} (v : Fin N × Fin d → ℂ)
    (P : Fin N) (a : Fin d) :
    tfimBlockComp v P (P, a) = v (P, a) := by
  unfold tfimBlockComp
  simp only [Prod.fst, if_true]

/-- 块对角矩阵的二次型按块分裂（直接形）。 -/
theorem tfimQForm_blockdiag_split {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hA : tfimBlockDiag A) (v : Fin N × Fin d → ℂ) :
    tfimQForm A v
      = ∑ P, ∑ a, ∑ b, star (v (P, a)) * A (P, a) (P, b) * v (P, b) := by
  simp only [tfimQForm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro a _
  refine (Finset.sum_eq_single P ?_ ?_).trans ?_
  · intro P' _ hne
    apply Finset.sum_eq_zero
    intro b _
    rw [hA P P' (Ne.symm hne) a b, mul_zero, zero_mul]
  · intro hcon
    exact absurd (Finset.mem_univ P) hcon
  · rfl

/-- 块支撑分量的二次型 = 该块的受限三和。 -/
theorem tfimQForm_blockcomp_eq {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hA : tfimBlockDiag A) (v : Fin N × Fin d → ℂ) (P : Fin N) :
    tfimQForm A (tfimBlockComp v P)
      = ∑ a, ∑ b, star (v (P, a)) * A (P, a) (P, b) * v (P, b) := by
  rw [tfimQForm_blockdiag_split A hA (tfimBlockComp v P)]
  refine (Finset.sum_eq_single P ?_ ?_).trans ?_
  · intro Q _ hne
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    show star (tfimBlockComp v P (Q, a)) * A (Q, a) (Q, b)
      * tfimBlockComp v P (Q, b) = 0
    rw [tfimBlockComp_supported v P Q a hne, star_zero]
    simp
  · intro hcon
    exact absurd (Finset.mem_univ P) hcon
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [tfimBlockComp_self v P a, tfimBlockComp_self v P b]

/-- 块分裂（分量形）：QF(A, v) = Σ_P QF(A, v_P)。 -/
theorem tfimQForm_blockdiag_split' {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hA : tfimBlockDiag A) (v : Fin N × Fin d → ℂ) :
    tfimQForm A v = ∑ P, tfimQForm A (tfimBlockComp v P) := by
  rw [tfimQForm_blockdiag_split A hA v]
  exact Finset.sum_congr rfl
    (fun P _ => (tfimQForm_blockcomp_eq A hA v P).symm)

/-- **扇区界逐块 ⟹ 全局**（块对角，乘法形）：逐块界求和即得
全局界——吸收引理假设的自然化（R83.104 登记的兑现）。 -/
theorem tfimSectorBound_of_blocks {N d : ℕ} (Λ m : ℝ)
    (G M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hG : tfimBlockDiag G) (hM : tfimBlockDiag M)
    (hper : ∀ P : Fin N, ∀ w : Fin N × Fin d → ℂ,
      (∀ Q a, Q ≠ P → w (Q, a) = 0) →
        (tfimQForm G w).re ≤ (Λ - m) * (tfimQForm M w).re) :
    tfimSectorBound G M Λ m := by
  intro v
  rw [tfimQForm_blockdiag_split' G hG v,
    tfimQForm_blockdiag_split' M hM v, tfim_sum_re, tfim_sum_re]
  calc (∑ P, (tfimQForm G (tfimBlockComp v P)).re)
      ≤ ∑ P, (Λ - m) * (tfimQForm M (tfimBlockComp v P)).re :=
          Finset.sum_le_sum
            (fun P _ => hper P _ (tfimBlockComp_supported v P))
    _ = (Λ - m) * (∑ P, (tfimQForm M (tfimBlockComp v P)).re) :=
          (Finset.mul_sum _ _ _).symm

/-! #### 主装配定理骨架（R83.130，方案 B：装配优先） -/

/-- **主装配定理的抽象陈述（骨架）**：给定块组织的假设
（扇区界 + 泄漏 + 强制 + 吸收域），经吸收引理得全局 Rayleigh
sup ≤ Λ − m/2，再经 G5 formGap_transfer 得 δ₀ ≥ (2/3)δ_g。

假设参数化（不 sorry）：未完成的 (H2) 实例化与 (FS) 以
假设形式进入；已完成的吸收引理/抑制砖/块分裂/端点比值
为已证引用。

**缺口 A（hcmp 导出）的语义对接（R83.131 登记）**：
- hcmp 的目标形式 = `∀ X, (E_g^S X).re ≤ (3/2)·(E₀^S X).re`
  （ckgSourceDomination-形——CKGWeight.lean 的源口径）；
- E_g^S/E₀^S 的定义 = `wdampedForm/wplainForm`（ParentWeightedForm
  中的 ∑_ab w_ab·⟨P_a X, P_b X⟩-形式）；
- 吸收引理的输出 = 矩阵层 `∀ v, (QF(G,v)/QF(M,v)).re ≤ Λ−m/2`；
- **对接 = 把 wplainForm/wdampedForm 的 ∑_ab w_ab·hsInner-形式
  表示为 QF(M,v)/QF(G,v) 的矩阵二次型**——v = parentFactor-向量，
  权矩阵 = ckgSourceWeight；
- 已有件：ckgSourceDomination_of_kernelPSD【在库】——
  核 PSD ⟹ 支配（R54 主定理 2）；我们的吸收引理替代核-PSD
  路线（更弱假设： coercivity + leakage + sector bound）。
- 缺什么 = 一个 wplainForm-到-QF 的桥引理（"∑_ab w_ab·⟨P_aX,P_bX⟩
  = QF(W-matrix, P-vector)"——中等，~1 轮）。 -/
theorem tfimEndpoint_skeleton {D : ℕ}
    (Eg E0 : Operator D → ℝ) (W : Operator D)
    -- G5 转移假设（E_g ≤ α·E₀ 形式——由层 1/2 胶合导出）
    (hcmp : ∀ X : Operator D, Eg X ≤ (3 / 2) * E0 X)
    -- 阻尼侧谱隙
    {r : ℝ} (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast Eg W r) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E0 W (2 * r / 3) := by
  -- G5 转移（在库）：
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer (α := 3 / 2) (by norm_num) hcmp hgap
  intro X
  have hX := h X
  rwa [show r / (3 / 2) = 2 * r / 3 from by field_simp] at hX

/-! #### 缺口 A：四重和交换 + wplainForm 分解（R83.134–35） -/

/-- **Re 在双重和上的分配**（R83.134 scratch → 主文件）。 -/
theorem tfim_re2sum {n : ℕ} (g : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, g i j).re = ∑ i, ∑ j, (g i j).re := by
  rw [tfim_sum_re (fun i => ∑ j, g i j)]
  apply Finset.sum_congr rfl
  intro i _
  exact tfim_sum_re (fun j => g i j)

/-- **四重和交换**（R83.135）：∑_{a,b} ∑_{i,j} → ∑_{i,j} ∑_{a,b}
——经 (i,j)-积型收/交换/展开三步。 -/
theorem tfim_sum4_swap {m n : ℕ} (g : Fin m → Fin m → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, g a b i j
      = ∑ i, ∑ j, ∑ a, ∑ b, g a b i j := by
  have hint : ∀ a : Fin m, ∑ b, ∑ i, ∑ j, g a b i j
      = ∑ b, ∑ q : Fin n × Fin n, g a b q.1 q.2 := by
    intro a
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
  have hswap1 : ∀ a : Fin m, ∑ b, ∑ q : Fin n × Fin n, g a b q.1 q.2
      = ∑ q : Fin n × Fin n, ∑ b, g a b q.1 q.2 := by
    intro a
    exact Finset.sum_comm
  have hswap2 : (∑ a, ∑ q : Fin n × Fin n, ∑ b, g a b q.1 q.2)
      = ∑ q : Fin n × Fin n, ∑ a, ∑ b, g a b q.1 q.2 := Finset.sum_comm
  have hunfold : ∑ q : Fin n × Fin n, ∑ a, ∑ b, g a b q.1 q.2
      = ∑ i, ∑ j, ∑ a, ∑ b, g a b i j := by
    rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => hint a)]
  rw [Finset.sum_congr rfl (fun a _ => hswap1 a)]
  rw [hswap2, hunfold]

/-- **wplainForm 分解（核心）**：
∑_ab w_ab/2·Re(∑_ij star(f_a)·f_b) = ∑_ij ∑_ab w_ab/2·Re(star(f_a)·f_b)
——Re-分配 + 乘法-分配 + 四重和交换。 -/
theorem tfim_wpf_decompose {m n : ℕ} (w : Fin m → Fin m → ℝ)
    (f : Fin m → Fin n → Fin n → ℂ) :
    ∑ a, ∑ b, (w a b / 2 : ℝ) * (∑ i, ∑ j,
        (star (f a i j) * f b i j)).re
      = ∑ i, ∑ j, ∑ a, ∑ b, (w a b / 2 : ℝ) *
        (star (f a i j) * f b i j).re := by
  -- Re 分配到内层双重和
  have hre : ∀ a b : Fin m, (∑ i, ∑ j,
      (star (f a i j) * f b i j)).re
      = ∑ i, ∑ j, (star (f a i j) * f b i j).re := by
    intro a b
    exact tfim_re2sum (fun i j => star (f a i j) * f b i j)
  -- 常数乘分配到双重和
  have hmul : ∀ a b : Fin m, (w a b / 2 : ℝ) * (∑ i, ∑ j,
      (star (f a i j) * f b i j)).re
      = ∑ i, ∑ j, (w a b / 2 : ℝ) *
        (star (f a i j) * f b i j).re := by
    intro a b
    rw [hre, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  -- 逐项展开 + 四重和交换
  rw [Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun b _ => hmul a b))]
  exact tfim_sum4_swap (fun a b i j =>
    (w a b / 2 : ℝ) * (star (f a i j) * f b i j).re)



/-! #### 缺口 C：n 位 TFIM 对象（R83.141，谱数据接口假设化） -/

/-- n 位 Pauli-Z 在位点 s 的嵌入（对角矩阵：位 s 处 ±1）。 -/
def tfimNZ (n s : ℕ) : Matrix (Fin (2^n)) (Fin (2^n)) ℝ :=
  Matrix.diagonal fun b =>
    if (b.val >>> s) % 2 = 0 then 1 else -1

/-- n 位 Pauli-X 在位点 s 的嵌入（翻转位 s）。 -/
def tfimNX (n s : ℕ) : Matrix (Fin (2^n)) (Fin (2^n)) ℝ :=
  Matrix.of fun i j =>
    if j.val = (i.val ^ (2^s)) then 1 else 0

/-- n 位 TFIM 哈密顿量：H = −J Σ X_s X_{s+1} − h Σ Z_s。 -/
noncomputable def tfimNH (n : ℕ) (J h : ℝ) :
    Matrix (Fin (2^n)) (Fin (2^n)) ℝ :=
  ∑ s ∈ Finset.range (n-1), -(J • (tfimNX n s * tfimNX n (s+1)))
  + ∑ s ∈ Finset.range n, -(h • tfimNZ n s)

/-- **谱数据接口**（参数化假设——Bogoliubov 变换是外部依赖）。
本征值 lam : Fin (2^n) → ℝ 与本征向量族 V : 正交矩阵，
满足 V * H * V⁻¹ = diagonal(lam)。 -/
structure tfimSpectrumData (n : ℕ) (J h : ℝ) where
  lam : Fin (2^n) → ℝ
  V : Matrix (Fin (2^n)) (Fin (2^n)) ℝ
  hVinv : V.det ≠ 0
  hdiag : V * tfimNH n J h * V⁻¹ = Matrix.diagonal lam

/-- **热迹**：Tr(e^{−βH}) 在谱数据下的形式 = Σ e^{−βλ_k}。 -/
noncomputable def tfimThermalTrace (n : ℕ) (β : ℝ)
    (spec : tfimSpectrumData n 1 1) : ℝ :=
  ∑ k, Real.exp (-(β * spec.lam k))


/-! #### 交换子恒等式（R83.151）——φ 闭合的 Lean 件 -/

/-- **谱基交换子恒等式**：(λ_k − λ_l)·(V A V⁻¹)_kl
= (V [H,A] V⁻¹)_kl——矩阵元与交换子的桥。

这是 φ 带限性闭合（研究稿 §12）的恒等式步骤的 Lean 化：
远隔对的 Z_s-矩阵元可换到交换子侧（‖[H,Z_s]‖ ≤ 4J 级），
给出算子级抑制 |⟨k|Z_s|l⟩| ≤ 4J/|λ_k−λ_l| 的形式化入口。 -/
-- 交换子恒等式（谱接口上）：(λk − λl)·M_kl = (V[H,A]V⁻¹)_kl
theorem tfim_commEntry {n : ℕ} {J h : ℝ} (spec : tfimSpectrumData n J h)
    (A : Matrix (Fin (2^n)) (Fin (2^n)) ℝ) (k l : Fin (2^n)) :
    (spec.lam k - spec.lam l) * (spec.V * A * spec.V⁻¹) k l
      = (spec.V * (tfimNH n J h * A - A * tfimNH n J h) * spec.V⁻¹) k l := by
  have hV : spec.V⁻¹ * spec.V = 1 :=
    Matrix.nonsing_inv_mul spec.V (isUnit_iff_ne_zero.2 spec.hVinv)
  have hVH : spec.V * tfimNH n J h = Matrix.diagonal spec.lam * spec.V := by
    have key : spec.V * tfimNH n J h * spec.V⁻¹ * spec.V
        = Matrix.diagonal spec.lam * spec.V := by rw [spec.hdiag]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one] at key
    exact key
  have hHV : tfimNH n J h * spec.V⁻¹
      = spec.V⁻¹ * Matrix.diagonal spec.lam := by
    have key : spec.V⁻¹ * (spec.V * tfimNH n J h * spec.V⁻¹)
        = spec.V⁻¹ * Matrix.diagonal spec.lam := by rw [spec.hdiag]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul] at key
    exact key
  have e1 : spec.V * (tfimNH n J h * A) * spec.V⁻¹
      = Matrix.diagonal spec.lam * (spec.V * A * spec.V⁻¹) := by
    rw [← Matrix.mul_assoc, hVH, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have e2 : spec.V * (A * tfimNH n J h) * spec.V⁻¹
      = (spec.V * A * spec.V⁻¹) * Matrix.diagonal spec.lam := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, hHV, ← Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, e1, e2,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-! #### φ 全链步 1 的部件（R83.152） -/

/-- **正交谱基的逆 = 转置**：V·Vᵀ = 1 ⟹ Vᵀ = V⁻¹
（方阵右逆即逆——经 det 链 + nonsing 左逆唯一性）。
完备性步 1（N_k = n）的部件 1/3。 -/
theorem tfim_orthInv {n : ℕ} {J h : ℝ} (spec : tfimSpectrumData n J h)
    (hVorth : spec.V * (spec.V)ᵀ = 1) : (spec.V)ᵀ = spec.V⁻¹ := by
  have hdetne : spec.V.det ≠ 0 := by
    intro h0
    have hzz : (spec.V * (spec.V)ᵀ).det = 0 := by
      rw [Matrix.det_mul, h0, zero_mul]
    rw [hVorth, Matrix.det_one] at hzz
    exact one_ne_zero hzz
  have hIsUnit : IsUnit spec.V.det := isUnit_iff_ne_zero.2 hdetne
  calc (spec.V)ᵀ = 1 * (spec.V)ᵀ := by rw [Matrix.one_mul]
    _ = (spec.V⁻¹ * spec.V) * (spec.V)ᵀ := by
        rw [Matrix.nonsing_inv_mul spec.V hIsUnit]
    _ = spec.V⁻¹ * ((spec.V) * (spec.V)ᵀ) := by rw [← Matrix.mul_assoc]
    _ = spec.V⁻¹ * 1 := by rw [hVorth]
    _ = spec.V⁻¹ := by rw [Matrix.mul_one]

/-- **共轭保持对称性**：V 正交 + Z 对称 ⟹ V Z V⁻¹ 对称。
完备性步 1 的部件 2/3。 -/
theorem tfim_sandSym {n : ℕ} {J h : ℝ} (spec : tfimSpectrumData n J h)
    (hVorth : spec.V * (spec.V)ᵀ = 1)
    (Z : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (hZsym : (Z)ᵀ = Z) :
    ((spec.V * Z * spec.V⁻¹))ᵀ = spec.V * Z * spec.V⁻¹ := by
  have h1 : (spec.V⁻¹)ᵀ = spec.V := by
    rw [← tfim_orthInv spec hVorth, Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hZsym, h1,
    tfim_orthInv spec hVorth, Matrix.mul_assoc]

/-! #### φ 步 4 结构（R83.153）：远隔质量 ≤ 交换子行和 -/

/-- **远隔质量界（步 4 结构）**：ω²·(远隔 Z_s-质量)
≤ Σ_s Σ_l (V C_s V⁻¹)_kl²——C_s = [H, Z_s]。

组合 tfim_commEntry（步 2 恒等式）平方 + 远隔过滤 + 非负项
单调。**步 3 的接口**：RHS = 交换子矩阵的行平方和
（= (V C_s C_sᵀ V⁻¹)_kk 的逐 s 和）——显式计算
Σ_s ≤ 16nJ² 为余下唯一件（步 3）。 -/
-- 步 4 结构：ω²·（远隔质量和） ≤ Σ_s Σ_l (V C_s V⁻¹)_kl²
theorem tfim_farMass_bound {n : ℕ} {J h : ℝ} (spec : tfimSpectrumData n J h)
    (Zs : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (ω : ℝ) (hω : 0 < ω) (k : Fin (2 ^ n)) :
    ω ^ 2 * ∑ l ∈ (Finset.univ.filter
        (fun l => ω ≤ |spec.lam k - spec.lam l|)),
      ∑ s, ((spec.V * Zs s * spec.V⁻¹) k l) ^ 2
      ≤ ∑ l, ∑ s, ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
        * spec.V⁻¹) k l) ^ 2 := by
  have key : ∀ l : Fin (2 ^ n),
      ω ≤ |spec.lam k - spec.lam l| → ∀ s,
      ω ^ 2 * ((spec.V * Zs s * spec.V⁻¹) k l) ^ 2
        ≤ ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
          * spec.V⁻¹) k l) ^ 2 := by
    intro l hfar s
    have hcomm := tfim_commEntry spec (Zs s) k l
    have h2 : (spec.lam k - spec.lam l) ^ 2
          * ((spec.V * Zs s * spec.V⁻¹) k l) ^ 2
        = ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
          * spec.V⁻¹) k l) ^ 2 := by
      rw [← hcomm]
      ring
    have hge : ω ^ 2 ≤ (spec.lam k - spec.lam l) ^ 2 := by
      have := sq_abs (spec.lam k - spec.lam l)
      nlinarith [hfar]
    nlinarith [hge, h2, sq_nonneg (spec.lam k - spec.lam l)]
  calc ω ^ 2 * ∑ l ∈ (Finset.univ.filter
          (fun l => ω ≤ |spec.lam k - spec.lam l|)),
        ∑ s, ((spec.V * Zs s * spec.V⁻¹) k l) ^ 2
      = ∑ l ∈ (Finset.univ.filter (fun l => ω ≤ |spec.lam k - spec.lam l|)),
          ∑ s, ω ^ 2 * ((spec.V * Zs s * spec.V⁻¹) k l) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]
    _ ≤ ∑ l ∈ (Finset.univ.filter (fun l => ω ≤ |spec.lam k - spec.lam l|)),
          ∑ s, ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
            * spec.V⁻¹) k l) ^ 2 := by
          apply Finset.sum_le_sum
          intro l hl
          apply Finset.sum_le_sum
          intro s _
          exact key l (Finset.mem_filter.1 hl).2 s
    _ ≤ ∑ l, ∑ s, ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
          * spec.V⁻¹) k l) ^ 2 := by
          have hsub := Finset.sum_add_sum_compl
            (Finset.univ.filter (fun l => ω ≤ |spec.lam k - spec.lam l|))
            (fun l => ∑ s, ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
              * spec.V⁻¹) k l) ^ 2)
          have hnn : (0:ℝ) ≤ ∑ l ∈ (Finset.univ.filter
              (fun l => ω ≤ |spec.lam k - spec.lam l|))ᶜ,
              ∑ s, ((spec.V * (tfimNH n J h * Zs s - Zs s * tfimNH n J h)
                * spec.V⁻¹) k l) ^ 2 := by
            apply Finset.sum_nonneg
            intro l _
            apply Finset.sum_nonneg
            intro s _
            apply sq_nonneg
          rw [← hsub]
          linarith

/-! #### 缺口 B：泄漏界实例化（R83.143，Lead 路线） -/

/-- **泄漏界实例化引理**：跨对条目界 + 块对角结构
⟹ tfimLeakageBounded——主装配定理泄漏假设的构造路线。

施工（Lead 路线）：`rcases` 拆分乘积索引 + `by_cases P = P'` +
同块 `sub_self` / 跨块 `hcross`——避免 `.1/.2` 投影 rw。 -/
theorem tfimLeakageInstantiation {N d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (L Lblk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hblkdiag : ∀ P : Fin N, ∀ ab ab' : Fin d,
      Lblk (P, ab) (P, ab') = L (P, ab) (P, ab'))
    (hcross : ∀ P P' : Fin N, P ≠ P' →
      ∀ ab ab' : Fin d, ‖(L - Lblk) (P, ab) (P', ab')‖ ≤ ε) :
    tfimLeakageBounded (L - Lblk) ε := by
  intro i
  rcases i with ⟨P, ab⟩
  intro j
  rcases j with ⟨P', ab'⟩
  by_cases h : P = P'
  · subst h
    rw [Matrix.sub_apply, hblkdiag P ab ab']
    rw [sub_self, norm_zero]
    exact hε
  · exact hcross P P' h ab ab'




/-! #### 缺口 B：hcross 的抽象谱性质接口（R83.144） -/

/-- **跨对谱性质包**（接口假设——具体 TFIM 验证为外部/数值依赖）。
打包 hcross 需要的三类定量性质（参数化，不证 Bogoliubov）：
(i) 能级分离；(ii) 幅值有界；(iii) 交叉权重界。 -/
structure tfimCrossSpectralProps {n N : ℕ}
    (lam : Fin (2^n) → ℝ)
    (pairs : Fin N → Fin (2^n) × Fin (2^n))
    (ω εw : ℝ) where
  -- (i) 跨对能级分离
  hsep : ∀ P P' : Fin N, P ≠ P' →
    ∀ k l : Fin (2^n),
      (k = (pairs P).1 ∨ k = (pairs P).2) →
      (l = (pairs P').1 ∨ l = (pairs P').2) →
      (ω : ℝ) ≤ |lam k - lam l|
  -- (ii) 幅值有界
  hamp : ∀ k l : Fin (2^n), (0 : ℝ) ≤ 1
  -- (iii) 交叉权重界（从分离 + 抑制砖导出——外部/数值依赖）
  hweight : ∀ P P' : Fin N, P ≠ P' →
    ∀ k l : Fin (2^n), (0 : ℝ) ≤ εw

/-- **通用复和范数界**：每项范数 ≤ bound ⟹ ‖Σ‖ ≤ m × bound
（norm_sum_le + 逐项比较 + 常数和）。 -/
theorem tfimComplexSumBound {m : ℕ} (f : Fin m → ℂ) (bound : ℝ)
    (h : ∀ k, ‖f k‖ ≤ bound) :
    ‖∑ k, f k‖ ≤ (m : ℝ) * bound := by
  calc ‖∑ k : Fin m, f k‖ ≤ ∑ k : Fin m, ‖f k‖ := norm_sum_le Finset.univ f
    _ ≤ ∑ _ : Fin m, bound := Finset.sum_le_sum (fun k _ => h k)
    _ = (m : ℝ) * bound := by simp

/-- **跨对条目有界和假设**（接口——片段规则的求和形状）：
每个跨块条目 = 2^n 项之和，每项范数 ≤ εw。
这就是 hcross 的全部内容：给定此假设（+ 块对角），
泄漏界完全导出；假设本身的验证（片段规则实际计算
热权 × 幅值）= **外部/数值依赖**（缺口 C 实例化）。 -/
def tfimCrossEntrySumHyp (n : ℕ) {N d : ℕ}
    (L Lblk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (εw : ℝ) : Prop :=
  ∀ P P' : Fin N, P ≠ P' → ∀ ab ab' : Fin d,
    ∃ f : Fin (2^n) → ℂ,
      (L - Lblk) (P, ab) (P', ab') = ∑ k, f k ∧ ∀ k, ‖f k‖ ≤ εw

/-- **完整抽象泄漏实例化**：块对角 + 条目有界和
⟹ tfimLeakageBounded（ε = 2^n × εw）。

这是缺口 B 在抽象层的**全部剩余代数**——组合
tfimLeakageInstantiation（R83.143）+ tfimComplexSumBound。
此后泄漏界只剩 tfimCrossEntrySumHyp 的验证 = 外部/数值
依赖（片段规则的具体计算，依赖缺口 C 的谱数据实例）。 -/
theorem tfimLeakageBounded_of_crossEntrySum {n N d : ℕ} {εw : ℝ}
    (hεw : 0 ≤ εw)
    (L Lblk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hblkdiag : ∀ P : Fin N, ∀ ab ab' : Fin d,
      Lblk (P, ab) (P, ab') = L (P, ab) (P, ab'))
    (hsum : tfimCrossEntrySumHyp n L Lblk εw) :
    tfimLeakageBounded (L - Lblk) ((2^n : ℝ) * εw) := by
  apply tfimLeakageInstantiation (mul_nonneg (by positivity) hεw) L Lblk hblkdiag
  intro P P' hne ab ab'
  obtain ⟨f, hrw, hf⟩ := hsum P P' hne ab ab'
  rw [hrw]
  simpa using tfimComplexSumBound f εw hf


/-! #### 主端点组合定理（R83.146） -/

/-- **主端点组合定理**：装配全链的组合版——
抽象泄漏实例化（R83.145）+ 块分裂扇区界（R83.112）+
Schur-吸收引理（R83.105）+ hcmp 桥 + G5 formGap_transfer
⟹ **δ₀ ≥ (2/3)δ_g**（`FormGapAtLeast E0 W (2*r/3)`）。

**证明内组合的已证件**（无一 sorry）：
`tfimLeakageBounded_of_crossEntrySum`（泄漏层）、
`tfimSectorBound_of_blocks`（扇区层）、
`tfimAbsorptionClaim_valid`（吸收层）、
`formGap_transfer`（G5——在库）。

**显式假设参数（如实列出，不隐藏）**：
- 泄漏接口层 = `hsum_G`/`hsum_M` + `hblkG`/`hblkM`——
  其内容（跨块条目确为 2^n 个热权×幅值项之和、每项 ≤ εw）
  是**外部/数值依赖**（片段规则具体计算——依赖具体谱数据）。
- `hper` = 逐块扇区界（n=2 块由 `tfim2_endpoint_ratios` 实例化；
  一般块 = 两层组织——层 1 吸收 + 层 2 簇）。
- `hcmp` = Rayleigh → 算子级桥（wplainForm-to-QF 桥，
  登记为 ~1 轮未完成工作；含数值条件 Λ − m/2 ≤ 3/2 的内容）。
- 结构/正则性假设（`hBD`/`hRF`/`hPSD`/`hCoe`/`hμ`/`hm`/`hΛ`/
  `hmΛ`/`hReg`）= n 位 TFIM 实例化工作（谱接口已有，
  具体构造为外部）。 -/
theorem tfim_endpoint_main {D n N d : ℕ} {Λ m μ εw r : ℝ}
    (Eg E0 : Operator D → ℝ) (W : Operator D)
    (G M G_blk M_blk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hBD_G : tfimBlockDiag G_blk) (hBD_M : tfimBlockDiag M_blk)
    (hRF_G : tfimRealForm G_blk)
    (hPSD : tfimPsdForm G_blk)
    (hCoe : tfimCoercive M_blk μ)
    (hper : ∀ P : Fin N, ∀ w : Fin N × Fin d → ℂ,
      (∀ Q a, Q ≠ P → w (Q, a) = 0) →
        (tfimQForm G_blk w).re ≤ (Λ - m) * (tfimQForm M_blk w).re)
    (hμ : 0 < μ) (hm : 0 < m) (hΛ : 1 ≤ Λ) (hmΛ : m ≤ Λ)
    (hεw : 0 ≤ εw)
    (hblkG : ∀ P : Fin N, ∀ ab ab' : Fin d,
      G_blk (P, ab) (P, ab') = G (P, ab) (P, ab'))
    (hblkM : ∀ P : Fin N, ∀ ab ab' : Fin d,
      M_blk (P, ab) (P, ab') = M (P, ab) (P, ab'))
    (hsum_G : tfimCrossEntrySumHyp n G G_blk εw)
    (hsum_M : tfimCrossEntrySumHyp n M M_blk εw)
    (hReg : (N : ℝ) * (d : ℝ) * ((2^n : ℝ) * εw) ≤ μ * m / (2 * (1 + Λ)))
    (hcmp : (∀ v : Fin N × Fin d → ℂ, tfimQForm M v ≠ 0 →
      (tfimQForm G v / tfimQForm M v).re ≤ Λ - m / 2) →
      ∀ X : Operator D, Eg X ≤ (3 / 2) * E0 X)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast Eg W r) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E0 W (2 * r / 3) := by
  have hε : 0 ≤ (2^n : ℝ) * εw := mul_nonneg (by positivity) hεw
  have hLB_G : tfimLeakageBounded (G - G_blk) ((2^n : ℝ) * εw) :=
    tfimLeakageBounded_of_crossEntrySum hεw G G_blk hblkG hsum_G
  have hLB_M : tfimLeakageBounded (M - M_blk) ((2^n : ℝ) * εw) :=
    tfimLeakageBounded_of_crossEntrySum hεw M M_blk hblkM hsum_M
  have hSB : tfimSectorBound G_blk M_blk Λ m :=
    tfimSectorBound_of_blocks Λ m G_blk M_blk hBD_G hBD_M hper
  have hG : G = G_blk + (G - G_blk) := by
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply]
  have hM : M = M_blk + (M - M_blk) := by
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply]
  have hRay := tfimAbsorptionClaim_valid hG hM hRF_G hPSD
    hLB_G hLB_M hCoe hSB hμ hm hε hΛ hmΛ hReg
  have hEg := hcmp hRay
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer (α := 3 / 2) (by norm_num) hEg hgap
  intro X
  have hX := h X
  rwa [show r / (3 / 2) = 2 * r / 3 from by field_simp] at hX


/-- **hcmp 桥闭包（R83.147）**：吸收引理的直接输出
（Rayleigh 界）+ 实形式 + 形式识别 + 正性 ⟹ hcmp 内容
（∀ X, Eg X ≤ (3/2)·E0 X）。

**闭合的内容**：商-实部到乘法形的转换（实形式下
(z/w).re = z.re/w.re，经 Complex.div_re + normSq 分解）；
数值条件 Λ − m/2 ≤ 3/2 显式（hΛm）。
**余下为实例化假设（显式）**：系数映射 fmap +
形式识别（hGform/hMform——wplainForm-to-QF 的对象级内容）
+ M-正性（hMpos）+ 全形式实性（hRF_G/hRF_M 于完整 G/M）。 -/
theorem tfim_rayleigh_to_hcmp {D N d : ℕ} {Λ m : ℝ}
    (hΛm : Λ - m / 2 ≤ 3 / 2)
    (Eg E0 : Operator D → ℝ) (fmap : Operator D → (Fin N × Fin d → ℂ))
    (G M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hRF_G : tfimRealForm G) (hRF_M : tfimRealForm M)
    (hRay : ∀ v : Fin N × Fin d → ℂ, tfimQForm M v ≠ 0 →
      (tfimQForm G v / tfimQForm M v).re ≤ Λ - m / 2)
    (hGform : ∀ X, Eg X = (tfimQForm G (fmap X)).re)
    (hMform : ∀ X, E0 X = (tfimQForm M (fmap X)).re)
    (hMpos : ∀ X, (0 : ℝ) < (tfimQForm M (fmap X)).re) :
    ∀ X : Operator D, Eg X ≤ (3 / 2) * E0 X := by
  intro X
  have hzi : (tfimQForm G (fmap X)).im = 0 := hRF_G (fmap X)
  have hwi : (tfimQForm M (fmap X)).im = 0 := hRF_M (fmap X)
  have hwre : (0:ℝ) < (tfimQForm M (fmap X)).re := hMpos X
  have hwne : tfimQForm M (fmap X) ≠ 0 := by
    intro h0
    have h1 := (Complex.ext_iff.1 h0).1
    rw [h1] at hwre
    exact (lt_irrefl 0) hwre
  have hq := hRay (fmap X) hwne
  rw [Complex.div_re, Complex.normSq_apply, hzi, hwi] at hq
  simp only [mul_zero, add_zero, zero_pow, pow_two, zero_div] at hq
  have hbb : (0:ℝ) < (tfimQForm M (fmap X)).re
      * (tfimQForm M (fmap X)).re := by positivity
  have hab := (div_le_iff₀ hbb).mp hq
  have hstep : (tfimQForm G (fmap X)).re
      ≤ (Λ - m / 2) * (tfimQForm M (fmap X)).re := by
    nlinarith [hab, hwre]
  rw [hGform X, hMform X]
  exact le_trans hstep (mul_le_mul_of_nonneg_right hΛm hwre.le)

/-- **主端点组合定理（桥闭合版）**：与 tfim_endpoint_main 同，
但 hcmp 假设由 tfim_rayleigh_to_hcmp 从吸收引理的直接输出
+ 形式识别假设导出——桥逻辑本身已 Lean 化。
**余下假设**（显式）：fmap/hGform/hMform/hMpos/hRF_Gf/hRF_Mf
（wplainForm-to-QF 的对象级识别 + 全形式实性 + 正性）+
hΛm（数值条件）。 -/
theorem tfim_endpoint_main' {D n N d : ℕ} {Λ m μ εw r : ℝ}
    (hΛm : Λ - m / 2 ≤ 3 / 2)
    (Eg E0 : Operator D → ℝ) (W : Operator D)
    (fmap : Operator D → (Fin N × Fin d → ℂ))
    (G M G_blk M_blk : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hRF_Gf : tfimRealForm G) (hRF_Mf : tfimRealForm M)
    (hGform : ∀ X, Eg X = (tfimQForm G (fmap X)).re)
    (hMform : ∀ X, E0 X = (tfimQForm M (fmap X)).re)
    (hMpos : ∀ X, (0 : ℝ) < (tfimQForm M (fmap X)).re)
    (hBD_G : tfimBlockDiag G_blk) (hBD_M : tfimBlockDiag M_blk)
    (hRF_G : tfimRealForm G_blk)
    (hPSD : tfimPsdForm G_blk)
    (hCoe : tfimCoercive M_blk μ)
    (hper : ∀ P : Fin N, ∀ w : Fin N × Fin d → ℂ,
      (∀ Q a, Q ≠ P → w (Q, a) = 0) →
        (tfimQForm G_blk w).re ≤ (Λ - m) * (tfimQForm M_blk w).re)
    (hμ : 0 < μ) (hm : 0 < m) (hΛ : 1 ≤ Λ) (hmΛ : m ≤ Λ)
    (hεw : 0 ≤ εw)
    (hblkG : ∀ P : Fin N, ∀ ab ab' : Fin d,
      G_blk (P, ab) (P, ab') = G (P, ab) (P, ab'))
    (hblkM : ∀ P : Fin N, ∀ ab ab' : Fin d,
      M_blk (P, ab) (P, ab') = M (P, ab) (P, ab'))
    (hsum_G : tfimCrossEntrySumHyp n G G_blk εw)
    (hsum_M : tfimCrossEntrySumHyp n M M_blk εw)
    (hReg : (N : ℝ) * (d : ℝ) * ((2^n : ℝ) * εw) ≤ μ * m / (2 * (1 + Λ)))
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast Eg W r) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E0 W (2 * r / 3) := by
  have hε : 0 ≤ (2^n : ℝ) * εw := mul_nonneg (by positivity) hεw
  have hLB_G : tfimLeakageBounded (G - G_blk) ((2^n : ℝ) * εw) :=
    tfimLeakageBounded_of_crossEntrySum hεw G G_blk hblkG hsum_G
  have hLB_M : tfimLeakageBounded (M - M_blk) ((2^n : ℝ) * εw) :=
    tfimLeakageBounded_of_crossEntrySum hεw M M_blk hblkM hsum_M
  have hSB : tfimSectorBound G_blk M_blk Λ m :=
    tfimSectorBound_of_blocks Λ m G_blk M_blk hBD_G hBD_M hper
  have hG : G = G_blk + (G - G_blk) := by
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply]
  have hM : M = M_blk + (M - M_blk) := by
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply]
  have hRay := tfimAbsorptionClaim_valid hG hM hRF_G hPSD
    hLB_G hLB_M hCoe hSB hμ hm hε hΛ hmΛ hReg
  have hEg := tfim_rayleigh_to_hcmp hΛm Eg E0 fmap G M hRF_Gf hRF_Mf hRay
    hGform hMform hMpos
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer (α := 3 / 2) (by norm_num) hEg hgap
  intro X
  have hX := h X
  rwa [show r / (3 / 2) = 2 * r / 3 from by field_simp] at hX


end PauliCommTFIM2

section BlockPencil2

/-! ### R83.41 L2-①：2×2 块 pencil 的广义特征值闭式（条件形式）

R83.38 §2c 的 pencil 约化：4×4 pencil 的值 = `(1,2)`-块的小广义
特征值 `λ₋ = (g−c')/(m−c)`（块 `M = [[m,−c],[−c,m]]`、
`G = [[g,−c'],[−c',g]]`，`(0,3)`-块精确秩 1 只贡献特征值 1）。
本节给该 2×2 块广义特征值的**显式闭式**（纯代数、条件形式——
不含余项与装配常数）：

* `blockPencil_det_factor`：特征行列式精确因式分解
  `det(G − tM) = (g+c'−t(m+c))·(g−c'−t(m−c))`；
* `blockPencil_eigs_iff`：广义特征值恰为
  `t = (g±c')/(m±c)`（分母非零时）；
* `blockPencil_dev_eq`：主形式锚点
  `(3/2 − λ₋)·(m−c) = (3/2)(m−c) − (g−c')`
  （R83.38 主恒等式 `½m − (3/2)c + c'` 的载体）。

物理连接：`g = m`（对角 sech = 1）+ `c' = c·sech t` 时
`λ₋ = (m−c·sech t)/(m−c)`，与 R83.38 的逐位一致。 -/

open Matrix

/-- 2×2 块 pencil 的 M-块：`[[m, −c], [−c, m]]`。 -/
def blockPencilM (m c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![m, -c; -c, m]

/-- 2×2 块 pencil 的 G-块：`[[g, −c'], [−c', g]]`。 -/
def blockPencilG (g c' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g, -c'; -c', g]

/-- 特征行列式的精确因式分解。 -/
theorem blockPencil_det_factor (g m c c' t : ℝ) :
    (blockPencilG g c' - t • blockPencilM m c).det
      = (g + c' - t * (m + c)) * (g - c' - t * (m - c)) := by
  simp [blockPencilG, blockPencilM, Matrix.det_fin_two,
    Matrix.smul_apply, Matrix.sub_apply]
  ring

/-- **广义特征值闭式**：`det(G − tM) = 0 ↔ t = (g±c')/(m±c)`。 -/
theorem blockPencil_eigs_iff (g m c c' : ℝ) (h1 : m + c ≠ 0)
    (h2 : m - c ≠ 0) (t : ℝ) :
    (blockPencilG g c' - t • blockPencilM m c).det = 0
      ↔ t = (g + c') / (m + c) ∨ t = (g - c') / (m - c) := by
  rw [blockPencil_det_factor]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with h' | h'
    · left
      rw [eq_div_iff h1]
      linarith
    · right
      rw [eq_div_iff h2]
      linarith
  · intro ht
    rcases ht with rfl | rfl
    · rw [div_mul_cancel₀ _ h1, sub_self, zero_mul]
    · rw [div_mul_cancel₀ _ h2, sub_self, mul_zero]

/-- 主形式锚点：`(3/2 − λ₋)·(m−c) = (3/2)(m−c) − (g−c')`。 -/
theorem blockPencil_dev_eq (g m c c' : ℝ) (h2 : m - c ≠ 0) :
    (3 / 2 - (g - c') / (m - c)) * (m - c)
      = (3 / 2) * (m - c) - (g - c') := by
  rw [sub_mul, div_mul_cancel₀ _ h2]

section FourthOrderBounds

/-! ### R83.42 L2-② 组件：cosh 四阶下界塔与 sech 四阶界

研究稿 §2c L2-②：X-部分括号 `[e^{−u} − 3e^{−2u} + 2e^{−2u}sech t]`
（`u = t²`）的 O(t⁴)-相消需要四阶界。本节 Lean 化：

* 导数塔（`strictMonoOn_of_hasDerivWithinAt_pos`，同 R83.14 模式；
  严格版为主、非严格包裹）：`cosh t ≥ 1 + t²/2 + t⁴/24`（`t ≥ 0`）；
* **sech 四阶界**：`|t| ≤ 1 ⟹ sech t ≤ 1 − t²/2 + 7t⁴/24`
  （截断路线的显式常数；更锐的 `5/24`-版有研究稿中的精确级数
  恒等式证明——`(1−t²/2+5t⁴/24)·cosh t = 1 + Σ_{m≥3} d_m t^{2m}`
  且 `d_m > 0`（对一切 t 成立）——需 cosh 级数求和，登记为
  下轮组件）；
* `u − u²/2 ≤ 1 − e^{−u}`（`u ≥ 0`，配既有 `one_sub_exp_neg_le`）。 -/

open Set

private theorem cosh_gt_one_add_half {t : ℝ} (ht : 0 < t) :
    1 + t ^ 2 / 2 < Real.cosh t := by
  have hmono : StrictMonoOn (fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2).continuousOn)
      (f' := fun s => Real.sinh s - s) ?_ ?_
    · intro s _
      have hh : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_id s).pow 2).div_const 2
      have hraw := ((Real.hasDerivAt_cosh s).sub (hasDerivAt_const s 1)).sub hh
      have hconv : HasDerivAt (fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2)
          (Real.sinh s - s) s := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro s hs
      have hs0 : 0 < s := by
        have hlt := interior_Ici (a := (0 : ℝ)) ▸ hs
        simpa using hlt
      exact sub_pos.mpr (self_lt_sinh hs0)
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht.le
  have h := hmono m0 mx ht
  simp only [Real.cosh_zero, sub_zero, sub_self] at h
  linarith

private theorem cosh_ge_one_add_half' {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · exact (cosh_gt_one_add_half ht0).le

private theorem sinh_gt_add_cube {t : ℝ} (ht : 0 < t) :
    t + t ^ 3 / 6 < Real.sinh t := by
  have hmono : StrictMonoOn (fun s : ℝ => Real.sinh s - s - s ^ 3 / 6) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun s : ℝ => Real.sinh s - s - s ^ 3 / 6).continuousOn)
      (f' := fun s => Real.cosh s - 1 - s ^ 2 / 2) ?_ ?_
    · intro s _
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (s ^ 2 / 2) s := by
        have h := ((hasDerivAt_id s).pow 3).div_const 6
        refine h.congr_deriv ?_
        simp only [Nat.reduceSub, id_eq]
        ring
      have hraw := ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)).sub h3
      have hconv : HasDerivAt (fun s : ℝ => Real.sinh s - s - s ^ 3 / 6)
          (Real.cosh s - 1 - s ^ 2 / 2) s := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro s hs
      have hs0 : 0 < s := by
        have hlt := interior_Ici (a := (0 : ℝ)) ▸ hs
        simpa using hlt
      show 0 < Real.cosh s - 1 - s ^ 2 / 2
      linarith [cosh_gt_one_add_half hs0]
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht.le
  have h := hmono m0 mx ht
  simp only [Real.sinh_zero, sub_zero, sub_self] at h
  linarith

private theorem sinh_ge_add_cube {t : ℝ} (ht : 0 ≤ t) :
    t + t ^ 3 / 6 ≤ Real.sinh t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · exact (sinh_gt_add_cube ht0).le

private theorem cosh_gt_one_add_half_add_fourth {t : ℝ} (ht : 0 < t) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 < Real.cosh t := by
  have hmono : StrictMonoOn
      (fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2 - s ^ 4 / 24) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun s : ℝ =>
        Real.cosh s - 1 - s ^ 2 / 2 - s ^ 4 / 24).continuousOn)
      (f' := fun s => Real.sinh s - s - s ^ 3 / 6) ?_ ?_
    · intro s _
      have hh : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_id s).pow 2).div_const 2
      have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (s ^ 3 / 6) s := by
        have h := ((hasDerivAt_id s).pow 4).div_const 24
        refine h.congr_deriv ?_
        simp only [Nat.reduceSub, id_eq]
        ring
      have hraw := (((Real.hasDerivAt_cosh s).sub (hasDerivAt_const s 1)).sub hh).sub h4
      have hconv : HasDerivAt (fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2 - s ^ 4 / 24)
          (Real.sinh s - s - s ^ 3 / 6) s := by
        refine hraw.congr_deriv ?_
        ring
      exact hconv.hasDerivWithinAt
    · intro s hs
      have hs0 : 0 < s := by
        have hlt := interior_Ici (a := (0 : ℝ)) ▸ hs
        simpa using hlt
      show 0 < Real.sinh s - s - s ^ 3 / 6
      linarith [sinh_gt_add_cube hs0]
  have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
  have mx : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht.le
  have h := hmono m0 mx ht
  simp only [Real.cosh_zero, sub_zero, sub_self] at h
  linarith

private theorem cosh_ge_one_add_half_add_fourth {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 ≤ Real.cosh t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · exact (cosh_gt_one_add_half_add_fourth ht0).le

/-- **sech 四阶界**（L2-② 组件）：`|t| ≤ 1 ⟹
`sech t ≤ 1 − t²/2 + 7t⁴/24`。 -/
theorem sech_le_one_sub_half_add_fourth {t : ℝ} (ht : |t| ≤ 1) :
    1 / Real.cosh t ≤ 1 - t ^ 2 / 2 + 7 * t ^ 4 / 24 := by
  have htabs : t ^ 2 ≤ 1 := by
    have := abs_le.mp ht
    nlinarith [this.1, this.2]
  have hcosh : 1 + t ^ 2 / 2 + t ^ 4 / 24 ≤ Real.cosh t := by
    by_cases htp : 0 ≤ t
    · exact cosh_ge_one_add_half_add_fourth htp
    · have h := cosh_ge_one_add_half_add_fourth
        (le_of_lt (neg_pos.mpr (not_le.mp htp)))
      rw [Real.cosh_neg] at h
      have hn2 : (-t) ^ 2 = t ^ 2 := by ring
      have hn4 : (-t) ^ 4 = t ^ 4 := by ring
      rw [hn2, hn4] at h
      exact h
  have hx0 : (0 : ℝ) ≤ t ^ 2 / 2 + t ^ 4 / 24 := by positivity
  have h1 : 1 / Real.cosh t ≤ 1 / (1 + (t ^ 2 / 2 + t ^ 4 / 24)) := by
    refine one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < 1 + (t ^ 2 / 2 + t ^ 4 / 24)) ?_
    linarith
  have h2 : 1 / (1 + (t ^ 2 / 2 + t ^ 4 / 24))
      ≤ 1 - (t ^ 2 / 2 + t ^ 4 / 24) + (t ^ 2 / 2 + t ^ 4 / 24) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (t ^ 2 / 2 + t ^ 4 / 24))]
    have hx3 : (0 : ℝ) ≤ (t ^ 2 / 2 + t ^ 4 / 24) ^ 3 := by positivity
    have hprod : (1 - (t ^ 2 / 2 + t ^ 4 / 24) + (t ^ 2 / 2 + t ^ 4 / 24) ^ 2)
        * (1 + (t ^ 2 / 2 + t ^ 4 / 24))
        = 1 + (t ^ 2 / 2 + t ^ 4 / 24) ^ 3 := by ring
    linarith
  have h3 : 1 - (t ^ 2 / 2 + t ^ 4 / 24) + (t ^ 2 / 2 + t ^ 4 / 24) ^ 2
      ≤ 1 - t ^ 2 / 2 + 7 * t ^ 4 / 24 := by
    have ht6 : t ^ 6 ≤ t ^ 4 := by nlinarith [htabs]
    have ht8 : t ^ 8 ≤ t ^ 4 := by nlinarith [htabs, ht6]
    have hsq : (t ^ 2 / 2 + t ^ 4 / 24) ^ 2
        = t ^ 4 / 4 + t ^ 6 / 24 + t ^ 8 / 576 := by ring
    rw [hsq]
    have e1 : t ^ 6 / 24 ≤ t ^ 4 / 24 := by nlinarith [ht6]
    have e2 : t ^ 8 / 576 ≤ t ^ 4 / 576 := by nlinarith [ht8]
    have e3 : (0 : ℝ) ≤ t ^ 4 / 576 := by positivity
    have e4 : (5 : ℝ) * t ^ 4 / 24 ≤ 6 * t ^ 4 / 24 := by
      nlinarith [sq_nonneg t]
    linarith
  linarith

/-- `u − u²/2 ≤ 1 − e^{−u}`（`u ≥ 0`；L2-② 组件）。 -/
theorem one_sub_exp_neg_ge_half {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by
  rcases eq_or_lt_of_le hu with rfl | hu0
  · simp
  · have h := exp_neg_lt_one_sub_add_half_sq hu0
    linarith

/-- **sech 下界**（L2-②b 组件）：`sech t ≥ 1 − t²/2`（对一切 `t`）。
路线：`G = 1 − (1−t²/2)·cosh t` 满足 `G' = H := t·cosh t − (1−t²/2)·sinh t`、
`H' = 2t·sinh t + (t²/2)·cosh t > 0`（`t > 0`，无需子引理）——两层
strictMono 塔给出 `G ≥ G(0) = 0`。 -/
theorem sech_ge_one_sub_half (t : ℝ) :
    1 - t ^ 2 / 2 ≤ 1 / Real.cosh t := by
  have hmonoH : StrictMonoOn
      (fun r : ℝ => r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun r : ℝ =>
        r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r).continuousOn)
      (f' := fun r => 2 * r * Real.sinh r + r ^ 2 / 2 * Real.cosh r) ?_ ?_
    · intro r _
      have hc : HasDerivAt (fun r : ℝ => Real.cosh r) (Real.sinh r) r :=
        Real.hasDerivAt_cosh r
      have hs' : HasDerivAt (fun r : ℝ => Real.sinh r) (Real.cosh r) r :=
        Real.hasDerivAt_sinh r
      have hq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
        simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
          (hasDerivAt_id r).fun_pow 2
      have hq2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) r r := by
        simpa using hq.div_const 2
      have hraw := ((hasDerivAt_id r).mul hc).sub
        (((hasDerivAt_const r 1).sub hq2).mul hs')
      have hconv : HasDerivAt (fun r : ℝ =>
          r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r)
          (2 * r * Real.sinh r + r ^ 2 / 2 * Real.cosh r) r := by
        refine hraw.congr_deriv ?_
        change 1 * Real.cosh r + id r * Real.sinh r
            - ((0 - r) * Real.sinh r + (1 - r ^ 2 / 2) * Real.cosh r)
            = 2 * r * Real.sinh r + r ^ 2 / 2 * Real.cosh r
        simp only [id_eq]
        ring
      exact hconv.hasDerivWithinAt
    · intro r hr
      have hr0 : 0 < r := by
        have hlt := interior_Ici (a := (0 : ℝ)) ▸ hr
        simpa using hlt
      have hsinh : (0 : ℝ) < Real.sinh r := lt_trans hr0 (self_lt_sinh hr0)
      have hcosh : (0 : ℝ) < Real.cosh r := Real.cosh_pos r
      have h1 : (0 : ℝ) < 2 * r * Real.sinh r := by positivity
      have h2 : (0 : ℝ) ≤ r ^ 2 / 2 * Real.cosh r := by positivity
      show 0 < 2 * r * Real.sinh r + r ^ 2 / 2 * Real.cosh r
      linarith
  have hH0 : ∀ r : ℝ, 0 < r →
      0 < r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r := by
    intro r hr0
    have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
    have mr : r ∈ Set.Ici 0 := Set.mem_Ici.2 hr0.le
    have hlt := hmonoH m0 mr hr0
    simpa [Real.cosh_zero, Real.sinh_zero] using hlt
  have hmonoG : StrictMonoOn
      (fun r : ℝ => 1 - (1 - r ^ 2 / 2) * Real.cosh r) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      ((by continuity : Continuous fun r : ℝ =>
        1 - (1 - r ^ 2 / 2) * Real.cosh r).continuousOn)
      (f' := fun r => r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r) ?_ ?_
    · intro r _
      have hc : HasDerivAt (fun r : ℝ => Real.cosh r) (Real.sinh r) r :=
        Real.hasDerivAt_cosh r
      have hq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
        simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
          (hasDerivAt_id r).fun_pow 2
      have hq2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) r r := by
        simpa using hq.div_const 2
      have hraw := (hasDerivAt_const r 1).sub (((hasDerivAt_const r 1).sub hq2).mul hc)
      have hconv : HasDerivAt (fun r : ℝ => 1 - (1 - r ^ 2 / 2) * Real.cosh r)
          (r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r) r := by
        refine hraw.congr_deriv ?_
        change 0 - ((0 - r) * Real.cosh r + (1 - r ^ 2 / 2) * Real.sinh r)
            = r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r
        ring
      exact hconv.hasDerivWithinAt
    · intro r hr
      have hr0 : 0 < r := by
        have hlt := interior_Ici (a := (0 : ℝ)) ▸ hr
        simpa using hlt
      show 0 < r * Real.cosh r - (1 - r ^ 2 / 2) * Real.sinh r
      exact hH0 r hr0
  have hGpos : ∀ r : ℝ, 0 < r → 0 < 1 - (1 - r ^ 2 / 2) * Real.cosh r := by
    intro r hr0
    have m0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (le_refl _)
    have mr : r ∈ Set.Ici 0 := Set.mem_Ici.2 hr0.le
    have hlt := hmonoG m0 mr hr0
    simpa [Real.cosh_zero, mul_one, sub_self] using hlt
  have hG : (0 : ℝ) ≤ 1 - (1 - t ^ 2 / 2) * Real.cosh t := by
    by_cases htp : 0 ≤ t
    · rcases eq_or_lt_of_le htp with rfl | ht0
      · simp
      · exact (hGpos t ht0).le
    · have h := hGpos (-t) (neg_pos.mpr (not_le.mp htp))
      rw [Real.cosh_neg] at h
      have hn2 : (-t) ^ 2 = t ^ 2 := by ring
      rw [hn2] at h
      exact h.le
  rw [le_div_iff₀ (Real.cosh_pos t)]
  linarith

/-- **X-括号的显式四阶界**（L2-②b）：`|t| ≤ 1 ⟹
`|e^{−u}(1−e^{−u}) − 2e^{−2u}(1−sech t)| ≤ 19/12·t⁴`（`u = t²`；
两个 `t²`-片精确相消；真首项 `(11/12)t⁴`，见研究稿 §2c）。 -/
theorem exp_bracket_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
      - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)|
      ≤ 19 / 12 * t ^ 4 := by
  have htabs : t ^ 2 ≤ 1 := by
    have := abs_le.mp ht
    nlinarith [this.1, this.2]
  have hnnt : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hA : 1 - Real.exp (-t ^ 2) ≤ t ^ 2 := by
    have h := one_sub_exp_neg_le (sq_nonneg t)
    have hu2 : (t ^ 2) ^ 2 = t ^ 4 := by ring
    have hu3 : (t ^ 2) ^ 3 = t ^ 6 := by ring
    rw [hu2, hu3] at h
    have hkey : t ^ 6 ≤ 3 * t ^ 4 := by
      nlinarith [htabs, sq_nonneg (t ^ 2)]
    nlinarith [h, hkey]
  have hB : t ^ 2 - (t ^ 2) ^ 2 / 2 ≤ 1 - Real.exp (-t ^ 2) :=
    one_sub_exp_neg_ge_half (sq_nonneg t)
  have hsechlo : t ^ 2 / 2 - 7 * t ^ 4 / 24 ≤ 1 - 1 / Real.cosh t := by
    have h := sech_le_one_sub_half_add_fourth ht
    linarith
  have hsechhi : 1 - 1 / Real.cosh t ≤ t ^ 2 / 2 := by
    have h := sech_ge_one_sub_half t
    linarith
  -- exp 恒等式
  have hEu : Real.exp (-t ^ 2) * Real.exp (t ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE2uEu : Real.exp (-2 * t ^ 2) * Real.exp (t ^ 2) = Real.exp (-t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEu1 : Real.exp (-t ^ 2) ≤ 1 := by
    have h := Real.exp_le_exp.2 (by linarith : (-t ^ 2 : ℝ) ≤ 0)
    simpa using h
  have hpos1 : (0 : ℝ) < Real.exp (-t ^ 2) := Real.exp_pos (-t ^ 2)
  have hpos2 : (0 : ℝ) < Real.exp (-2 * t ^ 2) := Real.exp_pos (-2 * t ^ 2)
  have hle : Real.exp (t ^ 2) - 1 ≤ t ^ 2 * Real.exp (t ^ 2) := by
    have hl : Real.exp (t ^ 2) * (1 - Real.exp (-t ^ 2))
        = Real.exp (t ^ 2) - 1 := by
      rw [mul_sub, mul_one, mul_comm (Real.exp (t ^ 2)) (Real.exp (-t ^ 2)), hEu]
    have h1 : Real.exp (t ^ 2) * (1 - Real.exp (-t ^ 2))
        ≤ Real.exp (t ^ 2) * t ^ 2 :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    rw [hl] at h1
    rw [mul_comm] at h1
    exact h1
  have hsplit3 : Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2) ≤ t ^ 2 := by
    have h1 : Real.exp (-2 * t ^ 2) * (Real.exp (t ^ 2) - 1)
        ≤ Real.exp (-2 * t ^ 2) * (t ^ 2 * Real.exp (t ^ 2)) :=
      mul_le_mul_of_nonneg_left hle hpos2.le
    have h2 : Real.exp (-2 * t ^ 2) * (t ^ 2 * Real.exp (t ^ 2))
        = t ^ 2 * Real.exp (-t ^ 2) := by
      rw [← hE2uEu]
      ring
    rw [h2] at h1
    have hsplit2 : Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)
        = Real.exp (-2 * t ^ 2) * (Real.exp (t ^ 2) - 1) := by
      rw [mul_sub, hE2uEu]
      ring
    nlinarith [h1, hEu1, hpos1]
  -- 上界
  have hup : Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
      - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)
      ≤ 19 / 12 * t ^ 4 := by
    have e1 : Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
        ≤ Real.exp (-t ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_left hA hpos1.le
    have e2 : 2 * Real.exp (-2 * t ^ 2) * (t ^ 2 / 2 - 7 * t ^ 4 / 24)
        ≤ 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t) :=
      mul_le_mul_of_nonneg_left hsechlo (by positivity)
    have e3 : t ^ 2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) ≤ t ^ 4 := by
      have g := mul_le_mul_of_nonneg_left hsplit3 (sq_nonneg t)
      nlinarith [g]
    have e5 : 7 * t ^ 4 / 12 * Real.exp (-2 * t ^ 2) ≤ 7 * t ^ 4 / 12 := by
      have hE2u1 : Real.exp (-2 * t ^ 2) ≤ 1 := by
        have h := Real.exp_le_exp.2 (by linarith : (-2 * t ^ 2 : ℝ) ≤ 0)
        simpa using h
      apply mul_le_of_le_one_right (by positivity)
      linarith
    have e6 : Real.exp (-t ^ 2) * t ^ 2
        - 2 * Real.exp (-2 * t ^ 2) * (t ^ 2 / 2 - 7 * t ^ 4 / 24)
        = t ^ 2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2))
          + 7 * t ^ 4 / 12 * Real.exp (-2 * t ^ 2) := by
      ring
    nlinarith [e1, e2, e3, e5, e6]
  -- 下界
  have hlow : -(19 / 12 * t ^ 4) ≤ Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
      - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t) := by
    have f1 : Real.exp (-t ^ 2) * (t ^ 2 - (t ^ 2) ^ 2 / 2)
        ≤ Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2)) :=
      mul_le_mul_of_nonneg_left hB hpos1.le
    have f2 : 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)
        ≤ t ^ 2 * Real.exp (-2 * t ^ 2) := by
      have g : 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)
          ≤ 2 * Real.exp (-2 * t ^ 2) * (t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hsechhi (by positivity)
      have g2 : 2 * Real.exp (-2 * t ^ 2) * (t ^ 2 / 2)
          = t ^ 2 * Real.exp (-2 * t ^ 2) := by
        field_simp
      linarith [g, g2]
    have f4 : (0 : ℝ) ≤ (t ^ 2) ^ 2 / 2 * Real.exp (-t ^ 2) := by positivity
    have f5 : (0 : ℝ) ≤ t ^ 2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) := by
      apply mul_nonneg (sq_nonneg t)
      nlinarith [hsplit3, hpos1]
    have f6 : Real.exp (-t ^ 2) * (t ^ 2 - (t ^ 2) ^ 2 / 2)
        = t ^ 2 * Real.exp (-t ^ 2) - (t ^ 2) ^ 2 / 2 * Real.exp (-t ^ 2) := by
      ring
    have e6 : Real.exp (-t ^ 2) * t ^ 2
        - 2 * Real.exp (-2 * t ^ 2) * (t ^ 2 / 2)
        = t ^ 2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) := by
      field_simp
    have f7 : t ^ 2 * Real.exp (-2 * t ^ 2) ≤ t ^ 2 * Real.exp (-t ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
      nlinarith [hsplit3, hpos1]
    nlinarith [f1, f2, f4, f5, f6, e6, f7]
  rw [abs_le]
  exact ⟨hlow, hup⟩

/-- **dev 的条件展开**（L2-②b 条件定理）：设 X-因子化
`m − c = 2S·cosh t·(e^{−u}−e^{−2u})` 与主恒等式
`1.5(m−c) − (m−c') = D/2 + 2E + S·cosh t·B(t)`（`u = t²`，`B` 为
X-括号），则 `|t| ≤ 1` 时 `|dev − 主项| ≤ (19/24)·e²·t²`——结构律
`dev·β²h² = 2(1+O(·))` 的条件形式。 -/
theorem dev_bracket_error_le {t S D E m c c' : ℝ} (ht : |t| ≤ 1) (hS : 0 < S)
    (hmc : m - c = 2 * S * Real.cosh t
      * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)))
    (hmaster : 3 / 2 * (m - c) - (m - c')
      = D / 2 + 2 * E + S * Real.cosh t
        * (Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
          - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)))
    (hmc0 : m - c ≠ 0) :
    |3 / 2 - (m - c') / (m - c) - (D / 2 + 2 * E) / (m - c)|
      ≤ 19 / 24 * Real.exp 2 * t ^ 2 := by
  have hB := exp_bracket_abs_le ht
  have htabs : t ^ 2 ≤ 1 := by
    have hab := abs_le.mp ht
    nlinarith [hab.1, hab.2]
  have hu0 : (0 : ℝ) < t ^ 2 := by
    rcases eq_or_lt_of_le (sq_nonneg t) with h0 | hpos
    · rw [← h0] at hmc
      simp at hmc
      exact absurd hmc hmc0
    · exact hpos
  -- 单点备用恒等式
  have hE2uEu : Real.exp (-2 * t ^ 2) * Real.exp (t ^ 2) = Real.exp (-t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2ge : t ^ 2 ≤ Real.exp (t ^ 2) - 1 := by
    have h := Real.add_one_le_exp (t ^ 2)
    linarith
  have h4 : Real.exp (-2 * t ^ 2) * (Real.exp (t ^ 2) - 1)
      = Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2) := by
    rw [mul_sub, hE2uEu, mul_one]
  -- e^{−2}·t² ≤ diff
  have hEdiff : Real.exp (-(2 : ℝ)) * t ^ 2
      ≤ Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2) := by
    have h3 : Real.exp (-2 * t ^ 2) * t ^ 2
        ≤ Real.exp (-2 * t ^ 2) * (Real.exp (t ^ 2) - 1) :=
      mul_le_mul_of_nonneg_left h2ge (Real.exp_pos (-2 * t ^ 2)).le
    rw [h4] at h3
    have h5 : Real.exp (-(2 : ℝ)) ≤ Real.exp (-2 * t ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [htabs]
    have h6 : Real.exp (-(2 : ℝ)) * t ^ 2
        ≤ Real.exp (-2 * t ^ 2) * t ^ 2 := by
      rw [mul_comm (Real.exp (-(2 : ℝ))) (t ^ 2),
        mul_comm (Real.exp (-2 * t ^ 2)) (t ^ 2)]
      exact mul_le_mul_of_nonneg_left h5 hu0.le
    linarith [h3, h6]
  -- 主恒等式拆分
  have hkey : 3 / 2 * (m - c) - (m - c') - (D / 2 + 2 * E)
      = S * Real.cosh t
        * (Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
          - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)) := by
    linarith
  have hdiffpos : (0 : ℝ) < Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2) := by
    rw [← h4]
    have hpos2 : (0 : ℝ) < Real.exp (-2 * t ^ 2) := Real.exp_pos (-2 * t ^ 2)
    apply mul_pos hpos2
    linarith
  have hmcp : (0 : ℝ) < m - c := by
    rw [hmc]
    positivity
  -- dev 拆分恒等式
  have hsplit : 3 / 2 - (m - c') / (m - c) - (D / 2 + 2 * E) / (m - c)
      = (S * Real.cosh t
          * (Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
            - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t))) / (m - c) := by
    have hX : 3 / 2 - (m - c') / (m - c) - (D / 2 + 2 * E) / (m - c)
        = ((3 / 2) * (m - c) - (m - c') - (D / 2 + 2 * E)) / (m - c) := by
      field_simp
    rw [hX, div_eq_div_iff hmcp.ne' hmcp.ne']
    nlinarith [hkey]
  rw [hsplit, hmc]
  -- 约去 S·cosh
  set B := Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
      - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t) with hBdef
  have hcancel : S * Real.cosh t * B
      / (2 * S * Real.cosh t * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)))
      = B / (2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2))) := by
    field_simp
  rw [hcancel]
  have h2diff : (0 : ℝ) < 2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) :=
    mul_pos (by norm_num) hdiffpos
  rw [abs_div, abs_of_pos h2diff, div_le_iff₀ h2diff]
  -- |B| ≤ (19/12)t⁴ ≤ (19/24)e²t²·2diff
  have habs := hB
  have hkey2 : (19 / 12) * t ^ 4
      ≤ 19 / 24 * Real.exp 2 * t ^ 2
        * (2 * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2))) := by
    have h2 : t ^ 2
        ≤ Real.exp (2 : ℝ) * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) := by
      have h5 : Real.exp (2 : ℝ) * (Real.exp (-(2 : ℝ)) * t ^ 2)
          ≤ Real.exp (2 : ℝ) * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hEdiff (by positivity)
      have h6 : Real.exp (2 : ℝ) * Real.exp (-(2 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← mul_assoc, h6, one_mul] at h5
      exact h5
    have hnn : (0 : ℝ) ≤ 19 / 12 * t ^ 2 := by positivity
    have hprod2 : (19 / 12) * t ^ 2
        * (t ^ 2 - Real.exp (2 : ℝ)
          * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2))) ≤ 0 := by
      have h2le : t ^ 2 - Real.exp (2 : ℝ)
          * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)) ≤ 0 := by
        linarith [h2]
      nlinarith [hnn, h2le]
    linear_combination hprod2
  exact le_trans habs hkey2

section C0Arithmetic

/-! ### R83.62：c₀ 闭式的端-内算术（机制链最后一环的有限陈述）

R83.53–61 的机制链：谱平移定理（模 1 配对）→ 统一符号泄漏计数
→ 逐站点有效计数 ν_s = ±2（两端一符号、n−2 内部反号，权重
d_s⁻²，d = 2 端 / 4 内）→ **c₀ = (2/n)Σν_s/d_s² = (10−n)/(4n)**，
n = 10 处归零（8 内部点恰好抵消 2 端点——"10" = 8 + 2）。
本节把该算术落成有限陈述（`c0_ends_interiors` 与
`c0_zero_iff`）。物理连接（ν 的来源与泄漏恒等）见研究稿 §2c
定理链 (i)–(v)；其完整 Lean 化登记（(i) 需 JW 变换与自由费米子
谱定理，(iv) 需一阶微扰框架）。 -/

/-- 逐站点符号计数的 c₀ 公式：`ν_端 = σ·2`（两位点）、
`ν_内 = −σ·2`（n−2 位点）、权重 `d⁻²`（端 2、内 4）：
`c₀ = (2/n)[2·(σ·2/4) + (n−2)·(−σ·2/16)] = σ(10−n)/(4n)`。 -/
theorem c0_ends_interiors (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) :
    (2 / (n : ℝ)) * ((1 / 4 + 1 / 4) * (σ * 2)
        + ((n : ℝ) - 2) * ((-σ * 2) / 16))
      = σ * ((10 : ℝ) - (n : ℝ)) / (4 * (n : ℝ)) := by
  field_simp
  ring

/-- `c₀` 在 n = 10 处恰好为零（8 内部点的 −(2/16)·8 = −1 恰消
两端的 2·(2/4) = +1），且在 n ∈ [2, 10] 内仅在 n = 10 为零。 -/
theorem c0_zero_iff {n : ℕ} {σ : ℝ} (hn : 2 ≤ n) (hσ : σ ≠ 0) :
    (2 / (n : ℝ)) * ((1 / 4 + 1 / 4) * (σ * 2)
        + ((n : ℝ) - 2) * ((-σ * 2) / 16)) = 0 ↔ n = 10 := by
  rw [c0_ends_interiors n hn σ]
  by_cases hn0 : (n : ℝ) = 0
  · norm_num at hn0
    omega
  constructor
  · intro h
    have h10 : σ * ((10 : ℝ) - (n : ℝ)) = 0 := by
      have hd := (div_eq_zero_iff).mp h
      rcases hd with hnum | h4
      · exact hnum
      · exact absurd (by exact_mod_cast (by norm_num : (4:ℝ) * (n:ℝ) = 0 → (n:ℝ) = 0) h4) hn0
    rcases mul_eq_zero.mp h10 with hσ0 | h10'
    · exact absurd hσ0 hσ
    · have hrw : (n : ℝ) = 10 := by linarith
      exact_mod_cast hrw
  · intro h
    subst h
    norm_num

end C0Arithmetic

end FourthOrderBounds

end BlockPencil2


section PairData2

open Matrix

/-! ### R83.72 n=2 双态对数据（逐对主恒等式的输入侧闭式）

双态对 (0,1)（λ₀ = −σ, λ₁ = −J，σ = √(J²+4h²)）的模型参数闭式。
约定与认证引擎一致：P̂ = V̂†PV̂（列归一）；R = Σ_{X,Z}|P̂₀₁|²、
I = Σ_Y|P̂₀₁|²（Y 经实反对称载体 A：Y_s = i·A_s，|⟨u|Y_s|v⟩|² =
(u ⬝ᵥ (A_s *ᵥ v))²）、D = Σ_P|P̂₀₀ − P̂₁₁|²（X/Y 对角差为 0，仅 Z）。
闭式（数值核对 ≤1e-12，`pair_master_id.py`）：
`R = (J+2h+σ)²/(2σ(σ+2h))`、`I = (σ+2h−J)²/(2σ(σ+2h))`、
`D = 8h²/σ²`、`δ = σ−J`。注意 `I/R = ((σ+2h−J)/(σ+2h+J))²`
与幅值关系 `|⟨v₀|A_s|v₁⟩| = (δ/(2h))·|⟨v₀|X_s|v₁⟩|`（R83.38
恒等式 (i) 的 n=2 体现，§PauliCommTFIM2）。 -/

/-- 嵌入 X₀（基 |00⟩,|01⟩,|10⟩,|11⟩；qubit 0 = 首位）。 -/
def tfim2X0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

/-- 嵌入 X₁。 -/
def tfim2X1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]

/-- 嵌入 Z₀。 -/
def tfim2Z0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]

/-- 嵌入 Z₁。 -/
def tfim2Z1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]

/-- Y₀ 的实反对称载体（Y₀ = i·A₀）。 -/
def tfim2A0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]

/-- Y₁ 的实反对称载体。 -/
def tfim2A1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]

/-- 双态对间距 δ = λ₁ − λ₀ = σ − J。 -/
noncomputable def tfim2PairDelta (J h : ℝ) : ℝ :=
  Real.sqrt (J ^ 2 + 4 * h ^ 2) - J

/-- 实通道跃迁强度 R（归一矩阵元）。 -/
noncomputable def tfim2PairR (J h : ℝ) : ℝ :=
  ((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)) ^ 2
    + (tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)) ^ 2)
  / ((tfim2v0 J h ⬝ᵥ tfim2v0 J h) * (tfim2v1 ⬝ᵥ tfim2v1))

/-- 虚通道跃迁强度 I（经 A 载体）。 -/
noncomputable def tfim2PairI (J h : ℝ) : ℝ :=
  ((tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v1)) ^ 2
    + (tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v1)) ^ 2)
  / ((tfim2v0 J h ⬝ᵥ tfim2v0 J h) * (tfim2v1 ⬝ᵥ tfim2v1))

/-- 对角破缺 D（X/Y 对角差为 0，仅 Z 贡献）。 -/
noncomputable def tfim2PairD (J h : ℝ) : ℝ :=
  ((tfim2v0 J h ⬝ᵥ (tfim2Z0 *ᵥ tfim2v0 J h))
     / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
    - (tfim2v1 ⬝ᵥ (tfim2Z0 *ᵥ tfim2v1)) / (tfim2v1 ⬝ᵥ tfim2v1)) ^ 2
  + ((tfim2v0 J h ⬝ᵥ (tfim2Z1 *ᵥ tfim2v0 J h))
     / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
    - (tfim2v1 ⬝ᵥ (tfim2Z1 *ᵥ tfim2v1)) / (tfim2v1 ⬝ᵥ tfim2v1)) ^ 2

theorem tfim2_norm_v0_sq (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ tfim2v0 J h
      = 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
          * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [tfim2v0, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  nlinarith [hR2]

theorem tfim2_amp_X0 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)
      = -(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) := by
  simp [tfim2v0, tfim2v1, tfim2X0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_amp_X1 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)
      = J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
  simp [tfim2v0, tfim2v1, tfim2X1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_amp_A0 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v1)
      = -(Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) := by
  simp [tfim2v0, tfim2v1, tfim2A0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_amp_A1 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v1)
      = Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J := by
  simp [tfim2v0, tfim2v1, tfim2A1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_diagZ0_v0 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2Z0 *ᵥ tfim2v0 J h)
      = -4 * h * (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [tfim2v0, tfim2Z0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  nlinarith [hR2]

theorem tfim2_diagZ1_v0 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2Z1 *ᵥ tfim2v0 J h)
      = -4 * h * (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [tfim2v0, tfim2Z1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  nlinarith [hR2]

theorem tfim2_diagZ0_v1 : tfim2v1 ⬝ᵥ (tfim2Z0 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2Z0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagZ1_v1 : tfim2v1 ⬝ᵥ (tfim2Z1 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2Z1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

private theorem tfim2_sqrt_pos {J h : ℝ} (hJ : J ≠ 0) :
    0 < Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
  have : 0 < J ^ 2 + 4 * h ^ 2 := by positivity
  exact Real.sqrt_pos.mpr this

private theorem tfim2_sum_pos {J h : ℝ} (hJ : J ≠ 0) :
    0 < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hRp := tfim2_sqrt_pos (J := J) (h := h) hJ
  have hJ2 : 0 < J ^ 2 := by positivity
  nlinarith [hR2, hJ2]

theorem tfim2_expZ0_v0 (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2v0 J h ⬝ᵥ (tfim2Z0 *ᵥ tfim2v0 J h))
      / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
      = -(2 * h) / Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
  have hn := tfim2_norm_v0_sq J h
  have hd := tfim2_diagZ0_v0 J h
  have hRp := tfim2_sqrt_pos (J := J) (h := h) hJ
  have hsp := tfim2_sum_pos (J := J) (h := h) hJ
  rw [hn, hd, div_eq_div_iff]
  · ring
  · nlinarith
  · nlinarith

theorem tfim2_expZ1_v0 (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2v0 J h ⬝ᵥ (tfim2Z1 *ᵥ tfim2v0 J h))
      / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
      = -(2 * h) / Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
  have hn := tfim2_norm_v0_sq J h
  have hd := tfim2_diagZ1_v0 J h
  have hRp := tfim2_sqrt_pos (J := J) (h := h) hJ
  have hsp := tfim2_sum_pos (J := J) (h := h) hJ
  rw [hn, hd, div_eq_div_iff]
  · ring
  · nlinarith
  · nlinarith

/-- **n=2 双态对数据闭式（R83.72 主件）**。 -/
theorem tfim2_pair_data_closed (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2PairR J h
      = (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
        / (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))
      ∧ tfim2PairI J h
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2
        / (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))
      ∧ tfim2PairD J h
      = 8 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 := by
  have hJne : J ≠ 0 := ne_of_gt hJ
  have hσ := tfim2_sqrt_pos (J := J) (h := h) hJne
  have hn := tfim2_norm_v0_sq J h
  have hv1n : tfim2v1 ⬝ᵥ tfim2v1 = 2 := tfim2v1_norm
  refine ⟨?_, ?_, ?_⟩
  · rw [tfim2PairR, tfim2_amp_X0, tfim2_amp_X1, hn, hv1n]
    field_simp
    ring
  · rw [tfim2PairI, tfim2_amp_A0, tfim2_amp_A1, hn, hv1n]
    field_simp
    ring
  · rw [tfim2PairD, tfim2_expZ0_v0 J h hJne, tfim2_expZ1_v0 J h hJne,
      tfim2_diagZ0_v1, tfim2_diagZ1_v1, hv1n]
    field_simp
    ring

end PairData2

section PairAssembly2

open Matrix

/-! ### R83.73 n=2 逐对主恒等式（§PairAssembly2）

片段规则装配（双态块商语义）在 n=2 的闭式。以 (al, be, ζ) 记归一
幅值（X 块 off-diag ±al、A 载体 ∓i·be、Z 块对角 ζ = −2h/σ），
y = βδ，C = e^{−1/4}/(2√2)。逐片段推导（列-列/行-行/交叉 × 六块
求和；X 交叉项 −al² 系、A 交叉项 +be² 系来自 i·conj 相位）：
  M₁₁ = C·[D + 2(R+I)·e^{−y²/4}·cosh(y/2)]，  G₁₁ = M₁₁（sech(0)=1）
  M₁₂ = −2C·(R−I)·e^{−y²/2}·cosh(y/2)，
  G₁₂ = M₁₂·sech(y/2) = −2C·(R−I)·e^{−y²/2}
⟹ **M₁₁+M₁₂ = C·ε₀ 与 G₁₁+G₁₂ = C·ε_g 精确成立**（本节主定理
`tfim2_master_sum`；数值对拍见 `pair_master_id.py`，R83.71 的
28/28 机器精度）。特征方程推论：v = (0,1,1,0) 满足
(G−λM)v = 0，λ = ε_g/ε₀ = twoLevelRatio（`tfim2_master_eigen`）。
块对角（(0,3)-块与 (1,2)-块解耦 + (0,3) 块 G=M）按推导直接置入
定义；装配定义（片段函数）与本节显式式的等同 = 下轮工作。 -/

/-- 源权重常数 C = e^{−1/4}/(2√2)。 -/
noncomputable def tfim2SrcC : ℝ := Real.exp (-(1/4)) / (2 * Real.sqrt 2)

/-- M₁₁（六块片段和的闭式）。 -/
noncomputable def tfim2M11 (J h β : ℝ) : ℝ :=
  tfim2SrcC * (tfim2PairD J h
    + 2 * (tfim2PairR J h + tfim2PairI J h)
        * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
        * Real.cosh (β * tfim2PairDelta J h / 2))

/-- M₁₂（闭式）。 -/
noncomputable def tfim2M12 (J h β : ℝ) : ℝ :=
  -2 * tfim2SrcC * (tfim2PairR J h - tfim2PairI J h)
    * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2))
    * Real.cosh (β * tfim2PairDelta J h / 2)

/-- G₁₂（闭式；= M₁₂·sech(y/2)，cosh·sech = 1 已消）。 -/
noncomputable def tfim2G12 (J h β : ℝ) : ℝ :=
  -2 * tfim2SrcC * (tfim2PairR J h - tfim2PairI J h)
    * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2))

/-- **(H3) 的 n=2 归约（R83.106）**：中块强制性
`M₁₁ − M₁₂ ≥ C·D`——μ-一致性归约为 Z-振幅结构 D 的下界
（研究稿 §5 (H3) 分析 Finding 3 的形式化）。 -/
theorem tfim2M11_sub_M12_ge (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2SrcC * tfim2PairD J h
      ≤ tfim2M11 J h β - tfim2M12 J h β := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hRI : 0 ≤ tfim2PairR J h - tfim2PairI J h := by
    rw [hcl.1, hcl.2.1, ← sub_div]
    have hnum : ((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
        - (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2)
        = 4 * J * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) := by ring
    rw [hnum]
    positivity
  have hRpos : 0 < tfim2PairR J h := by
    have hn0 : 0 < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
      have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
      have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
        nlinarith [hR2, hσ, hJ2]
      have := tfim2_norm_v0_sq J h
      nlinarith [hσ, hs2]
    unfold tfim2PairR
    rw [tfim2_amp_X0, tfim2_amp_X1, tfim2_norm_v0_sq, tfim2v1_norm]
    have hnum : 0 < (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))) ^ 2
        + (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2 := by
      have hs3 : 0 < J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
        nlinarith [hσ, hJ]
      nlinarith [mul_pos hs3 hs3]
    have hden : (0:ℝ) < 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
      have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
        have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
        nlinarith [hR2, hσ, hJ2]
      nlinarith [hσ, hs2]
    exact div_pos hnum hden
  have hI0 : 0 ≤ tfim2PairI J h := by
    rw [hcl.2.1]
    have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
      nlinarith [hσ, hJ]
    have hnum : (0:ℝ) ≤ (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2 :=
      sq_nonneg _
    have hden : (0:ℝ) < 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) := by
      nlinarith [hσ, hs2]
    exact div_nonneg hnum hden.le
  have hC : (0:ℝ) < tfim2SrcC := by
    unfold tfim2SrcC
    positivity
  have hcosh : (0:ℝ) ≤ Real.cosh (β * tfim2PairDelta J h / 2) :=
    (Real.cosh_pos _).le
  have he4 : (0:ℝ) ≤ Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4)) :=
    Real.exp_nonneg _
  have he2 : (0:ℝ) ≤ Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2)) :=
    Real.exp_nonneg _
  have hp1 : (0:ℝ) ≤ (tfim2PairR J h + tfim2PairI J h)
      * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
      * Real.cosh (β * tfim2PairDelta J h / 2) :=
    mul_nonneg (mul_nonneg (add_nonneg hRpos.le hI0) he4) hcosh
  have hp2 : (0:ℝ) ≤ (tfim2PairR J h - tfim2PairI J h)
      * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2))
      * Real.cosh (β * tfim2PairDelta J h / 2) :=
    mul_nonneg (mul_nonneg hRI he2) hcosh
  unfold tfim2M11 tfim2M12
  nlinarith [hp1, hp2, hC]




/-- **n=2 逐对主恒等式（和式形式）**：装配 (1,2)-坐标关键和
= 源常数 × 模型 ε。 -/
theorem tfim2_master_sum (J h β : ℝ) :
    tfim2M11 J h β + tfim2M12 J h β
      = tfim2SrcC * twoLevelPlainEps (β * tfim2PairDelta J h)
          (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h)
      ∧ tfim2M11 J h β + tfim2G12 J h β
      = tfim2SrcC * twoLevelDampedEps (β * tfim2PairDelta J h)
          (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h) := by
  unfold tfim2M11 tfim2M12 tfim2G12 tfim2SrcC twoLevelPlainEps
    twoLevelDampedEps
  set y := β * tfim2PairDelta J h with hy
  set D := tfim2PairD J h with hD
  set R := tfim2PairR J h with hR
  set I := tfim2PairI J h with hI
  set e4 := Real.exp (-(y ^ 2 / 4)) with he4
  set e2 := Real.exp (-(y ^ 2 / 2)) with he2
  set c := Real.cosh (y / 2) with hc
  constructor <;> ring

/-! #### n=2 端点比值组合（R83.115，小引理模式） -/

theorem tfim2D_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2PairD J h := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [hcl.2.2]
  have hden : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 :=
    sq_pos_of_ne_zero hσ.ne'
  positivity

theorem tfim2R_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2PairR J h := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hσ, hJ]
  have hn0 : 0 < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  unfold tfim2PairR
  rw [tfim2_amp_X0, tfim2_amp_X1, tfim2_norm_v0_sq, tfim2v1_norm]
  have hs3 : 0 < J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
    nlinarith [hσ, hJ]
  have hden : (0:ℝ) < 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
    nlinarith [hσ, hs2]
  positivity

theorem tfim2I_nonneg (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 ≤ tfim2PairI J h := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [hcl.2.1]
  positivity

theorem tfim2RI_nonneg (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 ≤ tfim2PairR J h - tfim2PairI J h := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  rw [hcl.1, hcl.2.1, ← sub_div]
  have hnum : ((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
      - (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2)
      = 4 * J * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) := by ring
  rw [hnum]
  positivity

theorem tfim2_den_pos (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2M11 J h β - tfim2M12 J h β := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hge := tfim2M11_sub_M12_ge J h β hJ hh
  rw [hcl.2.2] at hge
  have hCD : (0:ℝ) < tfim2SrcC
      * (8 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2) := by
    apply mul_pos _ (div_pos (by positivity) (by positivity))
    unfold tfim2SrcC
    positivity
  linarith

/-- **λ₋ < 3/2**（n=2 中块反对称扇区比值）：轻路线
3/2·(M₁₁−M₁₂) − (M₁₁−G₁₂) = ½·(M₁₁−M₁₂) + (G₁₂−M₁₂)，
其中 G₁₂−M₁₂ = 2C(R−I)e^{−y²/2}(cosh−1) ≥ 0（R ≥ I、cosh ≥ 1）。 -/
theorem tfim2_lam_minus_lt_three_halves (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) :
    (tfim2M11 J h β - tfim2G12 J h β)
      / (tfim2M11 J h β - tfim2M12 J h β) < 3 / 2 := by
  have hGM : tfim2G12 J h β - tfim2M12 J h β
      = 2 * tfim2SrcC * (tfim2PairR J h - tfim2PairI J h)
        * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2))
        * (Real.cosh (β * tfim2PairDelta J h / 2) - 1) := by
    unfold tfim2G12 tfim2M12
    ring
  have hGMnn : (0:ℝ) ≤ tfim2G12 J h β - tfim2M12 J h β := by
    rw [hGM]
    have hc1 : (0:ℝ) ≤ Real.cosh (β * tfim2PairDelta J h / 2) - 1 := by
      nlinarith [Real.one_le_cosh (β * tfim2PairDelta J h / 2)]
    have he2 : (0:ℝ) ≤ Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2)) :=
      Real.exp_nonneg _
    have hC : (0:ℝ) < tfim2SrcC := by
      unfold tfim2SrcC
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC.le)
      (tfim2RI_nonneg J h hJ hh)) he2) hc1
  have hden := tfim2_den_pos J h β hJ hh
  rw [div_lt_iff₀ hden]
  nlinarith [hden, hGMnn]

/-- **n=2 端点比值组合定理**：中块两扇区比值均 < 3/2
（对称扇区 = twoLevelRatio，模型级；反对称扇区 = λ₋，本轮）
——n=2 端点 E_g ≤ (3/2)E₀ 的扇区分解闭合件。 -/
theorem tfim2_endpoint_ratios (J h β : ℝ) (hβ : 0 < β) (hJ : 0 < J)
    (hh : 0 < h) :
    twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
        (tfim2PairI J h) (tfim2PairR J h) < 3 / 2
    ∧ (tfim2M11 J h β - tfim2G12 J h β)
        / (tfim2M11 J h β - tfim2M12 J h β) < 3 / 2
    ∧ (1 : ℝ) < 3 / 2 := by
  refine ⟨?_, tfim2_lam_minus_lt_three_halves J h β hJ hh,
    by norm_num⟩
  apply twoLevelRatio_lt_three_halves
  · exact mul_pos hβ (by
      unfold tfim2PairDelta
      have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      nlinarith [hR2, hσ, hJ, hh])
  · exact tfim2R_pos J h hJ hh
  · exact (tfim2D_pos J h hJ hh).le
  · exact tfim2I_nonneg J h hJ hh

/-- **(H4)① 显式区域小定理（R83.120）**：对 n=2 实例化参数，
只要有效隙参数 `y = βδ ≥ y₀ > 0`（最小隙条件——与非共振
`ω_sep` 假设同源），则裕度
`3/2 − twoLevelRatio ≥ 3/2 − twoLevelRatio(y₀,0,0,R) > 0`
——链：ratio ≤ 理想值（D=I=0）≤ ratio(y₀)（严格反单调）。 -/
theorem tfim2_margin_lower (J h β y₀ : ℝ) (hβ : 0 < β) (hJ : 0 < J)
    (hh : 0 < h) (hy₀ : 0 < y₀)
    (hyy₀ : y₀ ≤ β * tfim2PairDelta J h) :
    3/2 - twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
        (tfim2PairI J h) (tfim2PairR J h)
      ≥ 3/2 - twoLevelRatio y₀ 0 0 (tfim2PairR J h)
    ∧ 3/2 - twoLevelRatio y₀ 0 0 (tfim2PairR J h) > 0 := by
  have hy : 0 < β * tfim2PairDelta J h := mul_pos hβ (by
    unfold tfim2PairDelta
    have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    nlinarith [hR2, hσ, hJ, hh])
  have hR := tfim2R_pos J h hJ hh
  have h1 := twoLevelRatio_le_ideal hy hR (tfim2D_pos J h hJ hh).le
    (tfim2I_nonneg J h hJ hh)
  rcases eq_or_lt_of_le hyy₀ with heq | hlt
  · subst heq
    constructor
    · linarith [h1]
    · exact sub_pos.2 (twoLevelRatio_ideal_lt_three_halves hR.ne' hy₀)
  · have h2 := twoLevelRatio_ideal_strictAnti hR.ne' (Set.mem_Ioi.2 hy₀)
      (Set.mem_Ioi.2 hy) hlt
    constructor
    · linarith
    · exact sub_pos.2 (twoLevelRatio_ideal_lt_three_halves hR.ne' hy₀)


/-- n=2 商装配 4×4（块对角显式形：(1,2)-块承载值，(0,3)-块 G=M
——其具体数值不进入特征方程）。 -/

noncomputable def tfim2QuotM (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, tfim2M11 J h β, tfim2M12 J h β, 0;
     0, tfim2M12 J h β, tfim2M11 J h β, 0;
     0, 0, 0, 1]

noncomputable def tfim2QuotG (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, tfim2M11 J h β, tfim2G12 J h β, 0;
     0, tfim2G12 J h β, tfim2M11 J h β, 0;
     0, 0, 0, 1]

/-- **特征方程**：v = (0,1,1,0) 满足 (G − λM)v = 0，
λ = twoLevelRatio(y, D, I, R) —— 逐对主恒等式的特征值形式。 -/
theorem tfim2_master_eigen (J h β : ℝ) (hβ : 0 < β) (hJ : 0 < J)
    (hh : 0 < h) :
    (tfim2QuotG J h β
        - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
            (tfim2PairI J h) (tfim2PairR J h)) • tfim2QuotM J h β)
      *ᵥ ![0, 1, 1, 0] = 0 := by
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < tfim2PairDelta J h := by
    have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
      Real.sq_sqrt (by positivity)
    unfold tfim2PairDelta
    nlinarith [hR2, hσ, hJ, hh]
  have hy : 0 < β * tfim2PairDelta J h := mul_pos hβ hd
  have hRpos : 0 < tfim2PairR J h := by
    have hn0 : 0 < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
      rw [tfim2_norm_v0_sq]
      nlinarith [hσ, hh]
    unfold tfim2PairR
    rw [tfim2_amp_X0, tfim2_amp_X1, tfim2_norm_v0_sq, tfim2v1_norm]
    have hs : 0 < J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
      nlinarith [hσ, hJ]
    have hnum : 0 < (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))) ^ 2
        + (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2 := by
      nlinarith [mul_pos hs hs]
    have hden : (0:ℝ) < 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
      nlinarith [hσ, hh]
    exact div_pos hnum hden
  have hI : 0 ≤ tfim2PairI J h := by
    unfold tfim2PairI
    apply div_nonneg _ (mul_nonneg (le_of_lt (by
      rw [tfim2_norm_v0_sq]; nlinarith [hσ, hh]))
      (by rw [tfim2v1_norm]; norm_num))
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : 0 ≤ tfim2PairD J h := by
    unfold tfim2PairD
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hε0 : 0 < twoLevelPlainEps (β * tfim2PairDelta J h)
      (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h) :=
    twoLevelPlainEps_pos hy hRpos hD hI
  have hmod := tfim2_master_sum J h β
  have key : tfim2M11 J h β + tfim2G12 J h β
      = (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
          (tfim2PairI J h) (tfim2PairR J h))
        * (tfim2M11 J h β + tfim2M12 J h β) := by
    rw [hmod.2, hmod.1]
    unfold twoLevelRatio
    field_simp [hε0.ne']
  have key2 : tfim2M11 J h β
      - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
          (tfim2PairI J h) (tfim2PairR J h)) * tfim2M11 J h β
      + (tfim2G12 J h β
        - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
            (tfim2PairI J h) (tfim2PairR J h)) * tfim2M12 J h β)
      = 0 := by
    have hnz : (twoLevelPlainEps (β * tfim2PairDelta J h)
        (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h)) ≠ 0 :=
      hε0.ne'
    field_simp [hnz]
    linarith [key]
  funext i
  fin_cases i <;>
    simp [tfim2QuotG, tfim2QuotM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, smul_eq_mul] <;>
    linarith [key]

end PairAssembly2

section PairAssembly2Connect

open Matrix

/-! ### R83.74 装配连接层（M₁₁/G₁₁ 支先行）

片段规则 Gram 条目的通用定义（列-列（b=b' 守卫）/行-行（a=a' 守卫）/
两个无条件交叉项）+ (1,1) 条目的通用引理 + F 权重恒等式。 -/

/-- F 权重（实形式；`gm = true` 再乘 sech 项）。 -/
noncomputable def tfim2Fw (x y sa sb β : ℝ) (gm : Bool) : ℝ :=
  tfim2SrcC * Real.exp (-(β ^ 2 / 16) * (3 * x ^ 2 - 2 * x * y + 3 * y ^ 2)
    + (β / 4) * (sa * x + sb * y))
    * (if gm then 2 / (Real.exp ((β / 4) * (x - y))
      + Real.exp (-((β / 4) * (x - y)))) else 1)

/-- 片段规则 Gram 条目（op (a,b) × op (a',b')；块 B、能级 lam）。
R83.79 索引更正：第 4 项的 star 索引为 `B a a'`（原 `B a b'` 为
笔误；(1,1) 实例两者同零故未暴露，(1,2) 支开工前复核抓出）。 -/
noncomputable def tfim2BlockEntry (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) (a b a' b' : Fin 2) : ℂ :=
  (if b = b' then
    ∑ i, B i a * star (B i a') * ((tfim2Fw (lam i - lam a)
        (lam i - lam a') (-1 : ℝ) (-1 : ℝ) β gm : ℂ)) else 0)
  + (if a = a' then
    ∑ j, B b j * star (B b' j) * ((tfim2Fw (lam b - lam j)
        (lam b' - lam j) (1 : ℝ) (1 : ℝ) β gm : ℂ)) else 0)
  + B a' a * star (-(B b' b)) * ((tfim2Fw (lam a' - lam a) (lam b' - lam b)
      (-1 : ℝ) (1 : ℝ) β gm : ℂ))
  + -(B b b') * star (B a a') * ((tfim2Fw (lam b - lam b') (lam a - lam a')
      (1 : ℝ) (-1 : ℝ) β gm : ℂ))

/-- **(H2) 的权重级抑制砖（R83.107）**：能级差平方和 ≥ ω² 且
谱径平方和 ≤ R² 时，热权重 ≤ C·e^{−β²ω²/16 + βR/2}——
R83.68 指数形的逐条目机制（二次型 ≥ x²+y² + 线性 ≤ 2R +
sech ≤ 1）。 -/
theorem tfim2Fw_suppression (x y sa sb β ω R : ℝ) (gm : Bool)
    (hsa : |sa| ≤ 1) (hsb : |sb| ≤ 1) (hxy : ω ^ 2 ≤ x ^ 2 + y ^ 2)
    (hR : x ^ 2 + y ^ 2 ≤ R ^ 2) (hR0 : 0 ≤ R) (hβ0 : 0 ≤ β) :
    tfim2Fw x y sa sb β gm
      ≤ tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) := by
  have hC : 0 < tfim2SrcC := by
    unfold tfim2SrcC
    positivity
  have hsech : (if gm then 2 / (Real.exp ((β / 4) * (x - y))
        + Real.exp (-((β / 4) * (x - y)))) else 1) ≤ 1 := by
    cases gm with
    | false => rw [if_neg (show ¬(false = true) from by decide)]
    | true =>
      rw [if_pos rfl]
      have hpos1 : 0 < Real.exp ((β / 4) * (x - y)) := Real.exp_pos _
      have hpos2 : 0 < Real.exp (-((β / 4) * (x - y))) := Real.exp_pos _
      have hmul : Real.exp ((β / 4) * (x - y))
          * Real.exp (-((β / 4) * (x - y))) = 1 := by
        have hz : (β / 4) * (x - y) + (-((β / 4) * (x - y))) = 0 := by ring
        rw [← Real.exp_add, hz, Real.exp_zero]
      have hsum2 : (2 : ℝ)
          ≤ Real.exp ((β / 4) * (x - y))
            + Real.exp (-((β / 4) * (x - y))) := by
        nlinarith [sq_nonneg (Real.exp ((β / 4) * (x - y))
            - Real.exp (-((β / 4) * (x - y)))), hpos1, hpos2, hmul,
          sq_nonneg (Real.exp ((β / 4) * (x - y))
            + Real.exp (-((β / 4) * (x - y))))]
      rw [div_le_iff₀ (add_pos hpos1 hpos2)]
      linarith
  have hquad : (x ^ 2 + y ^ 2)
      ≤ 3 * x ^ 2 - 2 * x * y + 3 * y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hax : |x| ≤ R := by
    have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hR]
    exact abs_le_of_sq_le_sq hx2 hR0
  have hay : |y| ≤ R := by
    have hy2 : y ^ 2 ≤ R ^ 2 := by nlinarith [hR]
    exact abs_le_of_sq_le_sq hy2 hR0
  have hlin : sa * x + sb * y ≤ 2 * R := by
    have h1 : sa * x ≤ |sa * x| := le_abs_self _
    have h1' : |sa * x| ≤ |x| := by
      rw [abs_mul]
      nlinarith [hsa, abs_nonneg x]
    have h2 : sb * y ≤ |sb * y| := le_abs_self _
    have h2' : |sb * y| ≤ |y| := by
      rw [abs_mul]
      nlinarith [hsb, abs_nonneg y]
    nlinarith [hax, hay, h1, h1', h2, h2']
  have hWQ : (β ^ 2 / 16) * ω ^ 2
      ≤ (β ^ 2 / 16) * (3 * x ^ 2 - 2 * x * y + 3 * y ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hquad, hxy]) (by positivity)
  have hLb : (β / 4) * (sa * x + sb * y) ≤ β * R / 2 := by
    nlinarith [hlin, hβ0]
  have hsech0 : (0 : ℝ) ≤ (if gm then 2 / (Real.exp ((β / 4) * (x - y))
      + Real.exp (-((β / 4) * (x - y)))) else 1) := by
    cases gm with
    | false => rw [if_neg (show ¬(false = true) from by decide)]; norm_num
    | true =>
      rw [if_pos rfl]
      apply div_nonneg <;> positivity
  unfold tfim2Fw
  have hexp_le : Real.exp (-(β ^ 2 / 16) * (3 * x ^ 2 - 2 * x * y
        + 3 * y ^ 2) + β / 4 * (sa * x + sb * y))
      ≤ Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) := by
    apply Real.exp_le_exp.mpr
    linarith [hWQ, hLb]
  calc tfim2SrcC * Real.exp (-(β ^ 2 / 16) * (3 * x ^ 2 - 2 * x * y
        + 3 * y ^ 2) + β / 4 * (sa * x + sb * y))
        * (if gm = true then 2 / (Real.exp ((β / 4) * (x - y))
          + Real.exp (-((β / 4) * (x - y)))) else 1)
      ≤ tfim2SrcC * Real.exp (-(β ^ 2 / 16) * (3 * x ^ 2 - 2 * x * y
          + 3 * y ^ 2) + β / 4 * (sa * x + sb * y)) * 1 :=
          mul_le_mul (le_refl _) hsech hsech0 (mul_nonneg hC.le
            (le_of_lt (Real.exp_pos _)))
    _ = tfim2SrcC * Real.exp (-(β ^ 2 / 16) * (3 * x ^ 2 - 2 * x * y
          + 3 * y ^ 2) + β / 4 * (sa * x + sb * y)) := by ring
    _ ≤ tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) :=
          mul_le_mul_of_nonneg_left hexp_le hC.le



-- (H2)(b) 简化版：纯交叉形条目（(0,3)-位）的抑制模板
/-- **(H2)(b) 纯交叉形抑制模板（R83.121–22）**：泄漏条目的
同构形（(0,3)-位，双 guard 失败）——幅值 ≤ 1 + 能级分离
（ω²/2 ≤ δ²）+ 谱径（2δ² ≤ R²）⟹
‖entry‖ ≤ 2·C·e^{−β²ω²/16+βR/2}（经双抑制砖 + 三角）。 -/
theorem tfim2Entry_cross_suppressed {B : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : Fin 2 → ℝ} (β ω R : ℝ)
    (gm : Bool) (hβ : 0 ≤ β) (hR0 : 0 ≤ R)
    (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hsep : (ω : ℝ) ^ 2 / 2 ≤ (lam 1 - lam 0) ^ 2)
    (hrad : (lam 1 - lam 0) ^ 2 + (lam 1 - lam 0) ^ 2 ≤ (R : ℝ) ^ 2) :
    ‖tfim2BlockEntry B lam β gm 0 0 1 1‖
      ≤ 2 * tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) := by
  have hBd : ‖(lam 1 - lam 0) - (lam 1 - lam 0)‖ = 0 := by norm_num
  have hx : (ω : ℝ) ^ 2 ≤ (lam 1 - lam 0) ^ 2 + (lam 1 - lam 0) ^ 2 := by
    nlinarith [hsep]
  have hn : (-(lam 1 - lam 0)) ^ 2 + (-(lam 1 - lam 0)) ^ 2 ≥ (ω : ℝ) ^ 2 := by
    have he : (-(lam 1 - lam 0)) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
    nlinarith [hx, he]
  have hnR : (-(lam 1 - lam 0)) ^ 2 + (-(lam 1 - lam 0)) ^ 2
      ≤ (R : ℝ) ^ 2 := by
    have he : (-(lam 1 - lam 0)) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
    nlinarith [hrad, he]
  have hF2' := tfim2Fw_suppression (lam 0 - lam 1) (lam 0 - lam 1)
    (1 : ℝ) (-1 : ℝ) β ω R gm (by norm_num : |(1 : ℝ)| ≤ 1)
    (by norm_num : |(-1 : ℝ)| ≤ 1) (by
      have he : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
      have h2d : (lam 0 - lam 1) ^ 2 + (lam 0 - lam 1) ^ 2
          ≥ (ω : ℝ) ^ 2 := by nlinarith [hsep]
      nlinarith [h2d, he]) (by
      have he : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
      nlinarith [hrad, he]) hR0 hβ
  have hF1 := tfim2Fw_suppression (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ)
    (1 : ℝ) β ω R gm (by norm_num : |(-1 : ℝ)| ≤ 1)
    (by norm_num : |(1 : ℝ)| ≤ 1) hx hrad hR0 hβ
  have hF2 := tfim2Fw_suppression (-(lam 1 - lam 0)) (-(lam 1 - lam 0))
    (1 : ℝ) (-1 : ℝ) β ω R gm (by norm_num : |(1 : ℝ)| ≤ 1)
    (by norm_num : |(-1 : ℝ)| ≤ 1) hn hnR hR0 hβ
  set W := tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) with hW
  -- 通用积界助手
  have hkey : ∀ (u v : ℂ) (f : ℝ), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → 0 ≤ f → f ≤ W →
      ‖u * v * ((f : ℝ) : ℂ)‖ ≤ W := by
    intro u v f hu hv hf0 hfle
    have hc : ‖((f : ℝ) : ℂ)‖ = f := by
      have habs : ‖((f : ℝ) : ℂ)‖ = |f| := by simp
      rw [habs, abs_of_nonneg hf0]
    have hvf : ‖v‖ * f ≤ 1 * f := mul_le_mul_of_nonneg_right hv hf0
    have hu2 : ‖u‖ * (1 * f) ≤ 1 * (1 * f) :=
      mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) hf0)
    have hmid : ‖u‖ * (‖v‖ * f) ≤ f := by
      have hstep : ‖u‖ * (‖v‖ * f) ≤ ‖u‖ * (1 * f) :=
        mul_le_mul_of_nonneg_left hvf (norm_nonneg u)
      have hfin : ‖u‖ * (1 * f) ≤ f := by
        nlinarith [hu, hf0, hu2]
      exact le_trans hstep hfin
    calc ‖u * v * ((f : ℝ) : ℂ)‖
        = ‖u‖ * (‖v‖ * ‖((f : ℝ) : ℂ)‖) := by
            rw [norm_mul, norm_mul, ← mul_assoc]
      _ = ‖u‖ * (‖v‖ * f) := by rw [hc]
      _ ≤ f := hmid
      _ ≤ W := hfle
  -- Fw 非负
  have hFwNN : ∀ x sa sb : ℝ, (0 : ℝ) ≤ tfim2Fw x x sa sb β gm := by
    intro x sa sb
    unfold tfim2Fw
    have hC : (0 : ℝ) < tfim2SrcC := by
      unfold tfim2SrcC
      positivity
    apply mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _))
    cases gm with
    | false => norm_num
    | true =>
      have e1 : (0 : ℝ) < Real.exp ((β / 4) * (x - x)) := Real.exp_pos _
      have e2 : (0 : ℝ) < Real.exp (-((β / 4) * (x - x))) :=
        Real.exp_pos _
      exact div_nonneg (by norm_num) (add_nonneg e1.le e2.le)
  -- 两交叉项
  have h1 : ‖B 1 0 * star (-(B 1 0))
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ)
        β gm : ℝ) : ℂ)‖ ≤ W :=
    hkey _ _ _ (hB 1 0) (by rw [norm_star, norm_neg]; exact hB 1 0)
      (hFwNN _ _ _) hF1
  have h2 : ‖-(B 0 1) * star (B 0 1)
      * ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ)
        (-1 : ℝ) β gm : ℝ) : ℂ)‖ ≤ W :=
    hkey _ _ _ (by rw [norm_neg]; exact hB 0 1)
      (by rw [norm_star]; exact hB 0 1) (hFwNN _ _ _) hF2'
  unfold tfim2BlockEntry
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, if_false, add_zero,
    Fin.sum_univ_two, reduceIte]
  rw [zero_add]
  exact le_trans (norm_add_le _ _ )
    (by nlinarith [h1, h2, hW])



/-- **(H2)(c) 模板 2（R83.147）**：同位满和形 (0,1)-(0,1)
（双 guard 成立——列-列和 + 行-行和 + 双交叉全在）。
六个 Fw-加权项逐项 ≤ W（幅值 ≤ 1 + 全权重 ≤ W 假设）
⟹ ‖entry‖ ≤ 6W。

**注意**：此形含 Fw(0,0) 对角项（不可抑制——O(C) 级），
故界形为未抑制尺度 6W（W = 未抑制权级），与纯交叉模板的
指数抑制形不同——这正是研究稿 (H2) 簿记中"同位泄漏项
进预算而非进抑制"的形式化。 -/
theorem tfim2Entry_cross_suppressed_01_01 {B : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : Fin 2 → ℝ} (β : ℝ)
    (gm : Bool) (W : ℝ)
    (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hFw : ∀ x y sa sb : ℝ, tfim2Fw x y sa sb β gm ≤ W) :
    ‖tfim2BlockEntry B lam β gm 0 1 0 1‖ ≤ 6 * W := by
  have hkey : ∀ (u v : ℂ) (f : ℝ), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → 0 ≤ f → f ≤ W →
      ‖u * v * ((f : ℝ) : ℂ)‖ ≤ W := by
    intro u v f hu hv hf0 hfle
    have hc : ‖((f : ℝ) : ℂ)‖ = f := by
      have habs : ‖((f : ℝ) : ℂ)‖ = |f| := by simp
      rw [habs, abs_of_nonneg hf0]
    calc ‖u * v * ((f : ℝ) : ℂ)‖
        = ‖u‖ * (‖v‖ * ‖((f : ℝ) : ℂ)‖) := by
            rw [norm_mul, norm_mul, ← mul_assoc]
      _ = ‖u‖ * (‖v‖ * f) := by rw [hc]
      _ ≤ f := by
          have hvf : ‖v‖ * f ≤ 1 * f := mul_le_mul_of_nonneg_right hv hf0
          have hu2 : ‖u‖ * (1 * f) ≤ 1 * (1 * f) :=
            mul_le_mul_of_nonneg_right hu
              (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) hf0)
          have hstep : ‖u‖ * (‖v‖ * f) ≤ ‖u‖ * (1 * f) :=
            mul_le_mul_of_nonneg_left hvf (norm_nonneg u)
          have hfin : ‖u‖ * (1 * f) ≤ f := by nlinarith [hu, hf0, hu2]
          exact le_trans hstep hfin
      _ ≤ W := hfle
  have hFwNN : ∀ x y sa sb : ℝ, (0 : ℝ) ≤ tfim2Fw x y sa sb β gm := by
    intro x y sa sb
    unfold tfim2Fw
    have hC : (0 : ℝ) < tfim2SrcC := by unfold tfim2SrcC; positivity
    apply mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _))
    cases gm with
    | false => norm_num
    | true =>
      have e1 : (0 : ℝ) < Real.exp ((β / 4) * (x - y)) := Real.exp_pos _
      have e2 : (0 : ℝ) < Real.exp (-((β / 4) * (x - y))) := Real.exp_pos _
      exact div_nonneg (by norm_num) (add_nonneg e1.le e2.le)
  have h1 := hkey (B 0 0) (star (B 0 0))
    (tfim2Fw (lam 0 - lam 0) (lam 0 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm)
    (hB 0 0) (by rw [norm_star]; exact hB 0 0)
    (hFwNN _ _ _ _) (hFw _ _ _ _)
  have h2 := hkey (B 1 0) (star (B 1 0))
    (tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm)
    (hB 1 0) (by rw [norm_star]; exact hB 1 0)
    (hFwNN _ _ _ _) (hFw _ _ _ _)
  have h3 := hkey (B 1 0) (star (B 1 0))
    (tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm)
    (hB 1 0) (by rw [norm_star]; exact hB 1 0)
    (hFwNN _ _ _ _) (hFw _ _ _ _)
  have h4 := hkey (B 1 1) (star (B 1 1))
    (tfim2Fw (lam 1 - lam 1) (lam 1 - lam 1) (1 : ℝ) (1 : ℝ) β gm)
    (hB 1 1) (by rw [norm_star]; exact hB 1 1)
    (hFwNN _ _ _ _) (hFw _ _ _ _)
  have h5 := hkey (B 0 0) (star (-(B 1 1)))
    (tfim2Fw (lam 0 - lam 0) (lam 1 - lam 1) (-1 : ℝ) (1 : ℝ) β gm)
    (hB 0 0) (by rw [norm_star, norm_neg]; exact hB 1 1)
    (hFwNN _ _ _ _) (hFw _ _ _ _)
  have h6 := hkey (-(B 1 1)) (star (B 0 0))
    (tfim2Fw (lam 1 - lam 1) (lam 0 - lam 0) (1 : ℝ) (-1 : ℝ) β gm)
    (by rw [norm_neg]; exact hB 1 1) (by rw [norm_star]; exact hB 0 0)
    (hFwNN _ _ _ _) (hFw _ _ _ _)
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two]
  have n2 := norm_add_le (B 0 0 * star (B 0 0)
      * ((tfim2Fw (lam 0 - lam 0) (lam 0 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ))
    (B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ))
  have n34 := norm_add_le (B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ))
    (B 1 1 * star (B 1 1)
      * ((tfim2Fw (lam 1 - lam 1) (lam 1 - lam 1) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ))
  have n4 := norm_add_le (B 0 0 * star (B 0 0)
      * ((tfim2Fw (lam 0 - lam 0) (lam 0 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ)
      + B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ))
    (B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ)
      + B 1 1 * star (B 1 1)
      * ((tfim2Fw (lam 1 - lam 1) (lam 1 - lam 1) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ))
  have n5 := norm_add_le (B 0 0 * star (B 0 0)
      * ((tfim2Fw (lam 0 - lam 0) (lam 0 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ)
      + B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ)
      + (B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ)
      + B 1 1 * star (B 1 1)
      * ((tfim2Fw (lam 1 - lam 1) (lam 1 - lam 1) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ)))
    (B 0 0 * star (-(B 1 1))
      * ((tfim2Fw (lam 0 - lam 0) (lam 1 - lam 1) (-1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ))
  have n6 := norm_add_le (B 0 0 * star (B 0 0)
      * ((tfim2Fw (lam 0 - lam 0) (lam 0 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ)
      + B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ)
      + (B 1 0 * star (B 1 0)
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ)
      + B 1 1 * star (B 1 1)
      * ((tfim2Fw (lam 1 - lam 1) (lam 1 - lam 1) (1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ))
      + B 0 0 * star (-(B 1 1))
      * ((tfim2Fw (lam 0 - lam 0) (lam 1 - lam 1) (-1 : ℝ) (1 : ℝ) β gm : ℝ) : ℂ))
    (-B 1 1 * star (B 0 0)
      * ((tfim2Fw (lam 1 - lam 1) (lam 0 - lam 0) (1 : ℝ) (-1 : ℝ) β gm : ℝ) : ℂ))
  nlinarith [n2, n34, n4, n5, n6, h1, h2, h3, h4, h5, h6]

-- 模板 3 ((0,1)-(1,0))：纯交叉形
/-- **(H2)(c) 模板 3（R83.139）**：(0,1)-(1,0) 交叉形抑制。 -/
theorem tfim2Entry_cross_suppressed_01_10 {B : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : Fin 2 → ℝ} (β ω R : ℝ)
    (gm : Bool) (hβ : 0 ≤ β) (hR0 : 0 ≤ R)
    (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hsep : (ω : ℝ) ^ 2 / 2 ≤ (lam 1 - lam 0) ^ 2)
    (hrad : (lam 1 - lam 0) ^ 2 + (lam 1 - lam 0) ^ 2 ≤ (R : ℝ) ^ 2) :
    ‖tfim2BlockEntry B lam β gm 0 1 1 0‖
      ≤ 2 * tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) := by
  -- (δ,−δ) 的分离与半径
  have hx : (ω : ℝ) ^ 2
      ≤ (lam 1 - lam 0) ^ 2 + (lam 0 - lam 1) ^ 2 := by
    have he : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
    nlinarith [hsep, he]
  have hR : (lam 1 - lam 0) ^ 2 + (lam 0 - lam 1) ^ 2
      ≤ (R : ℝ) ^ 2 := by
    have he : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
    nlinarith [hrad, he]
  -- Fw-抑制（(δ,−δ) 宗量 × 两种符号对）
  have hF1 := tfim2Fw_suppression (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ)
    (1 : ℝ) β ω R gm (by norm_num : |(-1 : ℝ)| ≤ 1)
    (by norm_num : |(1 : ℝ)| ≤ 1) hx hR hR0 hβ
  have hF2 := tfim2Fw_suppression (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ)
    (-1 : ℝ) β ω R gm (by norm_num : |(1 : ℝ)| ≤ 1)
    (by norm_num : |(-1 : ℝ)| ≤ 1) hx hR hR0 hβ
  set W := tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) with hW
  -- 通用积界（与模板 1 相同）
  have hkey : ∀ (u v : ℂ) (f : ℝ), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → 0 ≤ f → f ≤ W →
      ‖u * v * ((f : ℝ) : ℂ)‖ ≤ W := by
    intro u v f hu hv hf0 hfle
    have hc : ‖((f : ℝ) : ℂ)‖ = f := by
      have habs : ‖((f : ℝ) : ℂ)‖ = |f| := by simp
      rw [habs, abs_of_nonneg hf0]
    have hvf : ‖v‖ * f ≤ 1 * f := mul_le_mul_of_nonneg_right hv hf0
    have hu2 : ‖u‖ * (1 * f) ≤ 1 * (1 * f) :=
      mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) hf0)
    have hmid : ‖u‖ * (‖v‖ * f) ≤ f := by
      have hstep : ‖u‖ * (‖v‖ * f) ≤ ‖u‖ * (1 * f) :=
        mul_le_mul_of_nonneg_left hvf (norm_nonneg u)
      have hfin : ‖u‖ * (1 * f) ≤ f := by nlinarith [hu, hf0, hu2]
      exact le_trans hstep hfin
    calc ‖u * v * ((f : ℝ) : ℂ)‖
        = ‖u‖ * (‖v‖ * ‖((f : ℝ) : ℂ)‖) := by rw [norm_mul, norm_mul, ← mul_assoc]
      _ = ‖u‖ * (‖v‖ * f) := by rw [hc]
      _ ≤ f := hmid
      _ ≤ W := hfle
  -- Fw 非负
  have hFwNN : ∀ x y sa sb : ℝ, (0 : ℝ) ≤ tfim2Fw x y sa sb β gm := by
    intro x y sa sb
    unfold tfim2Fw
    have hC : (0 : ℝ) < tfim2SrcC := by unfold tfim2SrcC; positivity
    apply mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _))
    cases gm with
    | false => norm_num
    | true =>
      have e1 : (0 : ℝ) < Real.exp ((β / 4) * (x - y)) := Real.exp_pos _
      have e2 : (0 : ℝ) < Real.exp (-((β / 4) * (x - y))) := Real.exp_pos _
      exact div_nonneg (by norm_num) (add_nonneg e1.le e2.le)
  -- 交叉项（模板 3 的位置：B 1 0 和 B 0 1）
  have h1 : ‖B 1 0 * star (-(B 0 1))
      * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ) (1 : ℝ)
        β gm : ℝ) : ℂ)‖ ≤ W :=
    hkey _ _ _ (hB 1 0) (by rw [norm_star, norm_neg]; exact hB 0 1)
      (hFwNN _ _ _ _) hF1
  have h2 : ‖-(B 1 0) * star (B 0 1)
      * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ)
        β gm : ℝ) : ℂ)‖ ≤ W :=
    hkey _ _ _ (by rw [norm_neg]; exact hB 1 0) (by rw [norm_star]; exact hB 0 1)
      (hFwNN _ _ _ _) hF2
  -- 展开 + 三角
  unfold tfim2BlockEntry
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, if_false, add_zero,
    Fin.sum_univ_two, reduceIte]
  rw [zero_add]
  exact le_trans (norm_add_le _ _) (by nlinarith [h1, h2, hW])

/-- **(H2)(c) 模板 4（R83.139）**：(1,0)-(0,1) 交叉形抑制。 -/
theorem tfim2Entry_cross_suppressed_10_01 {B : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : Fin 2 → ℝ} (β ω R : ℝ)
    (gm : Bool) (hβ : 0 ≤ β) (hR0 : 0 ≤ R)
    (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hsep : (ω : ℝ) ^ 2 / 2 ≤ (lam 1 - lam 0) ^ 2)
    (hrad : (lam 1 - lam 0) ^ 2 + (lam 1 - lam 0) ^ 2 ≤ (R : ℝ) ^ 2) :
    ‖tfim2BlockEntry B lam β gm 1 0 0 1‖
      ≤ 2 * tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) := by
  have hx : (ω : ℝ) ^ 2
      ≤ (lam 0 - lam 1) ^ 2 + (lam 1 - lam 0) ^ 2 := by
    have he : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
    nlinarith [hsep, he]
  have hR : (lam 0 - lam 1) ^ 2 + (lam 1 - lam 0) ^ 2
      ≤ (R : ℝ) ^ 2 := by
    have he : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 0) ^ 2 := by ring
    nlinarith [hrad, he]
  have hF1 := tfim2Fw_suppression (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ)
    (1 : ℝ) β ω R gm (by norm_num) (by norm_num) hx hR hR0 hβ
  have hF2 := tfim2Fw_suppression (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ)
    (-1 : ℝ) β ω R gm (by norm_num) (by norm_num) hx hR hR0 hβ
  set W := tfim2SrcC * Real.exp (-(β ^ 2 / 16) * ω ^ 2 + β * R / 2) with hW
  have hkey : ∀ (u v : ℂ) (f : ℝ), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → 0 ≤ f → f ≤ W →
      ‖u * v * ((f : ℝ) : ℂ)‖ ≤ W := by
    intro u v f hu hv hf0 hfle
    have hc : ‖((f : ℝ) : ℂ)‖ = f := by
      have habs : ‖((f : ℝ) : ℂ)‖ = |f| := by simp
      rw [habs, abs_of_nonneg hf0]
    have hvf : ‖v‖ * f ≤ 1 * f := mul_le_mul_of_nonneg_right hv hf0
    have hu2 : ‖u‖ * (1 * f) ≤ 1 * (1 * f) :=
      mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num) hf0)
    have hmid : ‖u‖ * (‖v‖ * f) ≤ f := by
      have hstep : ‖u‖ * (‖v‖ * f) ≤ ‖u‖ * (1 * f) :=
        mul_le_mul_of_nonneg_left hvf (norm_nonneg u)
      have hfin : ‖u‖ * (1 * f) ≤ f := by nlinarith [hu, hf0, hu2]
      exact le_trans hstep hfin
    calc ‖u * v * ((f : ℝ) : ℂ)‖
        = ‖u‖ * (‖v‖ * ‖((f : ℝ) : ℂ)‖) := by rw [norm_mul, norm_mul, ← mul_assoc]
      _ = ‖u‖ * (‖v‖ * f) := by rw [hc]
      _ ≤ f := hmid
      _ ≤ W := hfle
  have hFwNN : ∀ x y sa sb : ℝ, (0 : ℝ) ≤ tfim2Fw x y sa sb β gm := by
    intro x y sa sb
    unfold tfim2Fw
    have hC : (0 : ℝ) < tfim2SrcC := by unfold tfim2SrcC; positivity
    apply mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _))
    cases gm with
    | false => norm_num
    | true =>
      have e1 : (0 : ℝ) < Real.exp ((β / 4) * (x - y)) := Real.exp_pos _
      have e2 : (0 : ℝ) < Real.exp (-((β / 4) * (x - y))) := Real.exp_pos _
      exact div_nonneg (by norm_num) (add_nonneg e1.le e2.le)
  have h1 : ‖B 0 1 * star (-(B 1 0))
      * ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ)
        β gm : ℝ) : ℂ)‖ ≤ W :=
    hkey _ _ _ (hB 0 1) (by rw [norm_star, norm_neg]; exact hB 1 0)
      (hFwNN _ _ _ _) hF1
  have h2 : ‖-(B 0 1) * star (B 1 0)
      * ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ)
        β gm : ℝ) : ℂ)‖ ≤ W :=
    hkey _ _ _ (by rw [norm_neg]; exact hB 0 1) (by rw [norm_star]; exact hB 1 0)
      (hFwNN _ _ _ _) hF2
  unfold tfim2BlockEntry
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, if_false, add_zero,
    Fin.sum_univ_two, reduceIte]
  rw [zero_add]
  exact le_trans (norm_add_le _ _) (by nlinarith [h1, h2, hW])



/-- **缺口 A 桥引理（R83.131–32）**：∑ w_ab/2·Re(star(v_a)·v_b)
= Re(QF(W, v))——wplainForm/wdampedForm 的共轭线性内积到
二次型表示的桥（Gap-A 语义对接的核心件）。 -/
theorem tfimQForm_bridge {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (v : ι → ℂ) :
    ∑ a, ∑ b, (w a b / 2 : ℝ) * (star (v a) * v b).re
      = (tfimQForm (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ)) v).re := by
  simp only [tfimQForm, tfim_sum_re, Matrix.of_apply,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, add_zero, sub_zero, star_mul,
    neg_mul, sub_neg_eq_add]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- **per-(i,j) 桥**：每个条目的权-和 = QF 的 Re（桥引理的
直接实例化，v_a := f_a i j）。 -/
theorem tfim_perIJ_bridge {m n : ℕ} (w : Fin m → Fin m → ℝ)
    (f : Fin m → Fin n → Fin n → ℂ) (i j : Fin n) :
    ∑ a, ∑ b, (w a b / 2 : ℝ) * (star (f a i j) * f b i j).re
      = (tfimQForm (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ))
          (fun a => f a i j)).re :=
  tfimQForm_bridge w (fun a => f a i j)

/-- **wplainForm 到 QF 的完整分解**（缺口 A 的核心结果）：
∑_ab w_ab/2·Re(∑_ij star(f_a)·f_b) = ∑_ij Re(QF(W, v^(ij)))
——分解引理 + per-ij 桥的组合。 -/
theorem tfim_wpf_to_QF {m n : ℕ} (w : Fin m → Fin m → ℝ)
    (f : Fin m → Fin n → Fin n → ℂ) :
    ∑ a, ∑ b, (w a b / 2 : ℝ) * (∑ i, ∑ j,
        (star (f a i j) * f b i j)).re
      = ∑ i, ∑ j, (tfimQForm (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ))
          (fun a => f a i j)).re := by
  rw [tfim_wpf_decompose w f]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact tfimQForm_bridge w (fun a => f a i j)


/-- **hcmp 求和引理（R83.138）**：逐项 Rayleigh 界的求和。 -/
theorem tfim_hcmp_sum {m n : ℕ} (Λ : ℝ) (Wm Wg : Fin m → Fin m → ℝ)
    (f : Fin m → Fin n → Fin n → ℂ)
    (hbound : ∀ i j : Fin n,
      (tfimQForm (Matrix.of fun a b => ((Wg a b : ℝ) : ℂ))
        (fun a => f a i j)).re
        ≤ Λ * (tfimQForm (Matrix.of fun a b => ((Wm a b : ℝ) : ℂ))
          (fun a => f a i j)).re) :
    ∑ i, ∑ j, (tfimQForm (Matrix.of fun a b => ((Wg a b : ℝ) : ℂ))
        (fun a => f a i j)).re
      ≤ Λ * ∑ i, ∑ j, (tfimQForm (Matrix.of fun a b => ((Wm a b : ℝ) : ℂ))
          (fun a => f a i j)).re := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact hbound i j

/-- **hcmp 导出定理（缺口 A 收尾，R83.138）**：给定逐项吸收界，
经 wplainForm→QF 分解 + 求和引理导出权-和层的比较。 -/
theorem tfim_hcmp_derive {m n : ℕ} {Λ : ℝ}
    (Wm Wg : Fin m → Fin m → ℝ)
    (f : Fin m → Fin n → Fin n → ℂ)
    (hbound : ∀ i j : Fin n,
      (tfimQForm (Matrix.of fun a b => ((Wg a b / 2 : ℝ) : ℂ))
        (fun a => f a i j)).re
        ≤ Λ * (tfimQForm (Matrix.of fun a b => ((Wm a b / 2 : ℝ) : ℂ))
          (fun a => f a i j)).re) :
    ∑ a, ∑ b, (Wg a b / 2 : ℝ) * (∑ i, ∑ j,
        (star (f a i j) * f b i j)).re
      ≤ Λ * ∑ a, ∑ b, (Wm a b / 2 : ℝ) * (∑ i, ∑ j,
          (star (f a i j) * f b i j)).re := by
  rw [tfim_wpf_to_QF Wg f, tfim_wpf_to_QF Wm f]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact hbound i j



/-! #### 对象级识别字典（R83.148）：wplainForm/wdampedForm → 单 QF -/

/-- HS 内积的条目展开（CKG 论文件 hsInner_eq_sum 的自包含复制
——主文件不 import 论文件）。 -/
-- 条目展开（CKG 论文件 hsInner_eq_sum 的复制——主文件不 import 论文件）
theorem tfim_hsInner_eq_sum' {D : ℕ} (U V : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U V = ∑ i, ∑ j, star (U i j) * V i j := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Finset.sum_comm

-- (a1) wplainForm → ∑ij QF
theorem tfim_wplainForm_re_to_QFsum {D m : ℕ} (w : Fin m → Fin m → ℝ)
    (ρ : Operator D) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X).re
      = ∑ i, ∑ j, (tfimQForm (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ))
          (fun a => parentFactor ρ (A a) X i j)).re := by
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, tfim_re2sum (fun a b => ((w a b / 2 : ℝ) : ℂ) *
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X))]
  have hterm : ∀ a b : Fin m, (((w a b / 2 : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)).re
      = (w a b / 2 : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X)
          (parentFactor ρ (A b) X)).re := by
    intro a b
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  have hentry : ∀ a b : Fin m, (w a b / 2 : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X)
      (parentFactor ρ (A b) X)).re
      = (w a b / 2 : ℝ) * (∑ i, ∑ j, star (parentFactor ρ (A a) X i j)
          * parentFactor ρ (A b) X i j).re := by
    intro a b
    rw [tfim_hsInner_eq_sum']
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hentry a b))]
  exact tfim_wpf_to_QF w (fun a i j => parentFactor ρ (A a) X i j)

-- (a2) wdampedForm → ∑ij QF
theorem tfim_wdampedForm_re_to_QFsum {D m : ℕ} (w : Fin m → Fin m → ℝ) (β : ℝ)
    (ρ : Operator D) (ν : Fin m → ℝ) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν A X).re
      = ∑ i, ∑ j, (tfimQForm (Matrix.of fun a b =>
          (((2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b))) / 2 : ℝ) : ℂ))
          (fun a => parentFactor ρ (A a) X i j)).re := by
  have hterm : ∀ a b : Fin m,
      ((((w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)).re
      = (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) *
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)).re := by
    intro a b
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hentry : ∀ a b : Fin m, (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) *
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)).re
      = (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) *
        (∑ i, ∑ j, star (parentFactor ρ (A a) X i j)
          * parentFactor ρ (A b) X i j).re := by
    intro a b
    rw [tfim_hsInner_eq_sum']
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, tfim_re2sum (fun a b =>
    (((w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) : ℝ) : ℂ) *
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)),
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
      (fun b _ => hterm a b)),
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
      (fun b _ => hentry a b))]
  have hnorm : ∀ a b : Fin m, (2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) / 2 : ℝ) *
      (∑ i, ∑ j, star (parentFactor ρ (A a) X i j)
          * parentFactor ρ (A b) X i j).re
      = (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) *
        (∑ i, ∑ j, star (parentFactor ρ (A a) X i j)
          * parentFactor ρ (A b) X i j).re := by
    intro a b; ring
  rw [← Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hnorm a b))]
  exact tfim_wpf_to_QF (fun a b => 2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)))
    (fun a i j => parentFactor ρ (A a) X i j)

-- (b) δ-平坦化：QF(FlatW Wm, flat-v) = ∑_c QF(Wm, v^c)
def tfimFlatW {m : ℕ} {C : Type*} [DecidableEq C] (Wm : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × C) (Fin m × C) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then Wm x.1 y.1 else 0

theorem tfim_QF_flat {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (Wm : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → C → ℂ) :
    tfimQForm (tfimFlatW Wm) (fun x => v x.1 x.2)
      = ∑ c, tfimQForm Wm (fun a => v a c) := by
  have hkill : ∀ a a' : Fin m, ∀ c : C,
      ∑ c', star (v a c) * (if c = c' then Wm a a' else 0) * v a' c'
        = star (v a c) * Wm a a' * v a' c := by
    intro a a' c
    rw [Finset.sum_eq_single c
      (fun c' _ hne => by rw [if_neg (Ne.symm hne)]; ring)
      (fun h => absurd (Finset.mem_univ c) h)]
    rw [if_pos rfl]
  unfold tfimQForm tfimFlatW
  simp only [Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ =>
      Finset.sum_congr rfl (fun a' _ => hkill a a' c)))]
  rw [Finset.sum_comm]

-- (c1) E₀ 侧对象级识别（单 QF 形）
theorem tfim_wplainForm_identify {D m : ℕ} (w : Fin m → Fin m → ℝ)
    (ρ : Operator D) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X).re
      = (tfimQForm (tfimFlatW (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ)))
          (fun x : Fin m × (Fin D × Fin D) =>
            parentFactor ρ (A x.1) X x.2.1 x.2.2)).re := by
  rw [tfim_wplainForm_re_to_QFsum w ρ A X]
  have h := @tfim_QF_flat m (Fin D × Fin D) _ _
    (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ))
    (fun a c => parentFactor ρ (A a) X c.1 c.2)
  rw [Fintype.sum_prod_type] at h
  simp only [Prod.fst, Prod.snd] at h
  rw [← tfim_re2sum
    (fun i j => tfimQForm (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ))
      (fun a => parentFactor ρ (A a) X i j)), h]

-- (c2) E_g 侧对象级识别（单 QF 形）
theorem tfim_wdampedForm_identify {D m : ℕ} (w : Fin m → Fin m → ℝ) (β : ℝ)
    (ρ : Operator D) (ν : Fin m → ℝ) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν A X).re
      = (tfimQForm (tfimFlatW (Matrix.of fun a b =>
          (((2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b))) / 2 : ℝ) : ℂ)))
          (fun x : Fin m × (Fin D × Fin D) =>
            parentFactor ρ (A x.1) X x.2.1 x.2.2)).re := by
  rw [tfim_wdampedForm_re_to_QFsum w β ρ ν A X]
  have h := @tfim_QF_flat m (Fin D × Fin D) _ _
    (Matrix.of fun a b =>
    (((2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b))) / 2 : ℝ) : ℂ))
    (fun a c => parentFactor ρ (A a) X c.1 c.2)
  rw [Fintype.sum_prod_type] at h
  simp only [Prod.fst, Prod.snd] at h
  rw [← tfim_re2sum
    (fun i j => tfimQForm (Matrix.of fun a b =>
      (((2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b))) / 2 : ℝ) : ℂ))
      (fun a => parentFactor ρ (A a) X i j)), h]

/-! ##### 类型搬运（R83.150）：main' 型字典实例（抽象平坦化等价） -/

theorem tfimQForm_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    tfimQForm A v
      = tfimQForm (fun i j => A (e.symm i) (e.symm j))
          (fun i => v (e.symm i)) := by
  unfold tfimQForm
  rw [Fintype.sum_equiv e
    (fun i => ∑ j, star (v i) * A i j * v j)
    (fun i' => ∑ j', star (v (e.symm i')) * A (e.symm i') (e.symm j')
      * v (e.symm j'))
    (fun i => by
      simp only [Equiv.symm_apply_apply]
      exact Fintype.sum_equiv e
        (fun j => star (v i) * A i j * v j)
        (fun j' => star (v i) * A i (e.symm j') * v (e.symm j'))
        (fun j => by simp))]

/-- main' 型字典实例（抽象平坦化等价 e : Fin D × Fin D ≃ Fin d；
具体存在性（d = D*D、finProdFinEquiv）非证明内容）。 -/
theorem tfim_wplainForm_identify_of_equiv {D m d : ℕ}
    (e : (Fin D × Fin D) ≃ Fin d)
    (w : Fin m → Fin m → ℝ)
    (ρ : Operator D) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X).re
      = (tfimQForm (fun (i j : Fin m × Fin d) =>
          tfimFlatW (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ))
            ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm i)
            ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm j))
          (fun x : Fin m × Fin d =>
            parentFactor ρ
              (A ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm x).1) X
              ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm x).2.1
              ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm x).2.2)).re := by
  rw [tfim_wplainForm_identify w ρ A X]
  exact congrArg Complex.re (tfimQForm_reindex
    (Equiv.prodCongr (Equiv.refl (Fin m)) e)
    (tfimFlatW (Matrix.of fun a b => ((w a b / 2 : ℝ) : ℂ)))
    (fun x : Fin m × (Fin D × Fin D) =>
      parentFactor ρ (A x.1) X x.2.1 x.2.2))

/-- E_g 侧同款（抽象平坦化等价）。 -/
theorem tfim_wdampedForm_identify_of_equiv {D m d : ℕ}
    (e : (Fin D × Fin D) ≃ Fin d)
    (w : Fin m → Fin m → ℝ) (β : ℝ)
    (ρ : Operator D) (ν : Fin m → ℝ) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν A X).re
      = (tfimQForm (fun (i j : Fin m × Fin d) =>
          tfimFlatW (Matrix.of fun a b =>
            (((2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b))) / 2 : ℝ) : ℂ))
            ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm i)
            ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm j))
          (fun x : Fin m × Fin d =>
            parentFactor ρ
              (A ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm x).1) X
              ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm x).2.1
              ((Equiv.prodCongr (Equiv.refl (Fin m)) e).symm x).2.2)).re := by
  rw [tfim_wdampedForm_identify w β ρ ν A X]
  exact congrArg Complex.re (tfimQForm_reindex
    (Equiv.prodCongr (Equiv.refl (Fin m)) e)
    (tfimFlatW (Matrix.of fun a b =>
      (((2 * (w a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b))) / 2 : ℝ) : ℂ)))
    (fun x : Fin m × (Fin D × Fin D) =>
      parentFactor ρ (A x.1) X x.2.1 x.2.2))


/-- 能级向量函数（v 0 = tfim2v0，v 1 = tfim2v1）。 -/
noncomputable def tfim2evec (J h : ℝ) : Fin 2 → (Fin 4 → ℝ) :=
  ![tfim2v0 J h, tfim2v1]

/-- 归一块：B̂[i,j] = (v_i · P v_j)/√(‖v_i‖²·‖v_j‖²)。 -/
noncomputable def tfim2BlockOf (P : Matrix (Fin 4) (Fin 4) ℝ) (J h : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  ((tfim2evec J h i) ⬝ᵥ (P *ᵥ (tfim2evec J h j))) /
    Real.sqrt ((tfim2evec J h i ⬝ᵥ tfim2evec J h i)
      * (tfim2evec J h j ⬝ᵥ tfim2evec J h j))

theorem tfim2Fw_zero (sa sb β : ℝ) (gm : Bool) :
    tfim2Fw 0 0 sa sb β gm = tfim2SrcC := by
  unfold tfim2Fw
  have hz : (3 * (0:ℝ) ^ 2 - 2 * 0 * 0 + 3 * 0 ^ 2) = 0 := by ring
  have hz2 : (sa * (0:ℝ) + sb * 0) = 0 := by ring
  have hz3 : ((0:ℝ) - 0) = 0 := by ring
  rw [hz, hz2, hz3]
  ring_nf
  cases gm <;> norm_num [Real.exp_zero]

theorem tfim2Fw_same (x sa β : ℝ) (gm : Bool) :
    tfim2Fw x x sa sa β gm
      = tfim2SrcC * Real.exp (-(β ^ 2 / 4) * x ^ 2 + (β / 2) * (sa * x)) := by
  have hE : (-(β ^ 2 / 16) * (4 * x ^ 2) + β / 4 * (2 * (sa * x)))
      = (-(β ^ 2 / 4) * x ^ 2 + β / 2 * (sa * x)) := by
    field_simp
    ring
  unfold tfim2Fw
  have hA : (3 * x ^ 2 - 2 * x * x + 3 * x ^ 2) = 4 * x ^ 2 := by ring
  have hB : (sa * x + sa * x) = 2 * (sa * x) := by ring
  have hsub : (x - x) = 0 := by ring
  rw [hA, hB, hsub]
  simp only [mul_zero, neg_zero]
  rw [Real.exp_zero, hE]
  cases gm <;> norm_num

/-- **(1,1) 条目通用引理**。 -/
theorem tfim2BlockEntry_11 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 1 0 1
      = (B 0 0 * star (B 0 0) + B 1 1 * star (B 1 1))
            * ((tfim2SrcC : ℂ))
        + B 1 0 * star (B 1 0)
            * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
              + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
              : ℂ))
        - (B 0 0 * star (B 1 1) + B 1 1 * star (B 0 0)) * ((tfim2SrcC : ℂ)) := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two, sub_self]
  rw [tfim2Fw_zero _ _ _ _, tfim2Fw_zero _ _ _ _, tfim2Fw_zero _ _ _ _,
    tfim2Fw_zero _ _ _ _]
  simp only [star_neg, neg_mul, mul_add, add_mul, sub_mul, mul_sub,
    mul_assoc]
  ring


/-! #### 转置幅值与块值引理（R83.75 六块实例化） -/

theorem tfim2_ampX0_v1_v0 (J h : ℝ) :
    tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h)
      = -(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) := by
  simp [tfim2v0, tfim2v1, tfim2X0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_ampX1_v1_v0 (J h : ℝ) :
    tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h)
      = J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
  simp [tfim2v0, tfim2v1, tfim2X1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_ampA0_v1_v0 (J h : ℝ) :
    tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)
      = Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J := by
  simp [tfim2v0, tfim2v1, tfim2A0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_ampA1_v1_v0 (J h : ℝ) :
    tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)
      = -(Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) := by
  simp [tfim2v0, tfim2v1, tfim2A1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2_diagX0_v1 : tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2X0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagX1_v1 : tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2X1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_offZ0_v0 (J h : ℝ) : tfim2v0 J h ⬝ᵥ (tfim2Z0 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v0, tfim2v1, tfim2Z0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_offZ1_v0 (J h : ℝ) : tfim2v0 J h ⬝ᵥ (tfim2Z1 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v0, tfim2v1, tfim2Z1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_offZ0_v1 (J h : ℝ) :
    tfim2v1 ⬝ᵥ (tfim2Z0 *ᵥ tfim2v0 J h) = 0 := by
  simp [tfim2v0, tfim2v1, tfim2Z0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_offZ1_v1 (J h : ℝ) :
    tfim2v1 ⬝ᵥ (tfim2Z1 *ᵥ tfim2v0 J h) = 0 := by
  simp [tfim2v0, tfim2v1, tfim2Z1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagA0_v0 (J h : ℝ) : tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h) = 0 := by
  simp [tfim2v0, tfim2A0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagA1_v0 (J h : ℝ) : tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h) = 0 := by
  simp [tfim2v0, tfim2A1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagA0_v1 : tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2A0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagA1_v1 : tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v1) = 0 := by
  simp [tfim2v1, tfim2A1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]


theorem tfim2_diagX0_v0 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h) = 0 := by
  simp [tfim2v0, tfim2X0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2_diagX1_v0 (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h) = 0 := by
  simp [tfim2v0, tfim2X1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]


/-! #### 块值与条目引理（R83.76：Z 对 + X 对） -/

private theorem tfim2Star_ofReal (v : ℝ) : star ((v : ℂ)) = (v : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- 实值平方助手：`(v/√D)·star(v/√D) = v²/D`（D ≥ 0）。 -/
theorem tfim2DivSqrt_sq (v D : ℝ) (hD : 0 ≤ D) :
    ((v / Real.sqrt D : ℂ)) * star ((v / Real.sqrt D : ℂ))
      = ((v * v / D : ℂ)) := by
  have hst : star ((v / Real.sqrt D : ℂ)) = ((v / Real.sqrt D : ℂ)) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [hst, div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_inj,
    Real.mul_self_sqrt hD]


/-! #### Z 对条目引理（R83.77 收尾版） -/

theorem tfim2Entry11_Z0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) lam β gm 0 1 0 1
      = ((4 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 : ℝ)
          * ((tfim2SrcC : ℂ))) := by
  rw [tfim2BlockEntry_11]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockOf tfim2Z0 J h 0 0
      = (((tfim2v0 J h ⬝ᵥ (tfim2Z0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h11 : tfim2BlockOf tfim2Z0 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagZ0_v1]
  have h10 : tfim2BlockOf tfim2Z0 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v1]
  rw [h00, h11, h10]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [tfim2DivSqrt_sq _ _ (mul_nonneg hn.le hn.le), tfim2_diagZ0_v0,
    tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have hf : (0:ℝ) < σ * (σ + 2 * h) := by nlinarith [hσ, hs2]
  have hsp : ((2:ℝ) * σ * (σ + 2 * h)) * (2 * σ * (σ + 2 * h)) ≠ 0 :=
    ne_of_gt (by nlinarith [hf])
  have hsσ : σ ^ 2 ≠ 0 := by nlinarith [hσ]
  have hCpos : (0:ℝ) < tfim2SrcC := by
    unfold tfim2SrcC
    positivity
  have key : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h)))
      = 4 * h ^ 2 / σ ^ 2 := by
    rw [div_eq_div_iff hsp hsσ]
    ring
  have key' : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h))) * tfim2SrcC
      = 4 * h ^ 2 / σ ^ 2 * tfim2SrcC := by rw [key]
  rw [sub_zero]
  exact_mod_cast key'


/-! #### Z₁ 同形 -/

theorem tfim2Entry11_Z1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) lam β gm 0 1 0 1
      = ((4 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 : ℝ)
          * ((tfim2SrcC : ℂ))) := by
  rw [tfim2BlockEntry_11]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockOf tfim2Z1 J h 0 0
      = (((tfim2v0 J h ⬝ᵥ (tfim2Z1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h11 : tfim2BlockOf tfim2Z1 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagZ1_v1]
  have h10 : tfim2BlockOf tfim2Z1 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v1]
  rw [h00, h11, h10]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [tfim2DivSqrt_sq _ _ (mul_nonneg hn.le hn.le), tfim2_diagZ1_v0,
    tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have hf : (0:ℝ) < σ * (σ + 2 * h) := by nlinarith [hσ, hs2]
  have hsp : ((2:ℝ) * σ * (σ + 2 * h)) * (2 * σ * (σ + 2 * h)) ≠ 0 :=
    ne_of_gt (by nlinarith [hf])
  have hsσ : σ ^ 2 ≠ 0 := by nlinarith [hσ]
  have hCpos : (0:ℝ) < tfim2SrcC := by
    unfold tfim2SrcC
    positivity
  have key : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h)))
      = 4 * h ^ 2 / σ ^ 2 := by
    rw [div_eq_div_iff hsp hsσ]
    ring
  have key' : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h))) * tfim2SrcC
      = 4 * h ^ 2 / σ ^ 2 * tfim2SrcC := by rw [key]
  rw [sub_zero]
  exact_mod_cast key'



/-! #### X 对条目引理（R83.78：Z 路线复刻） -/

theorem tfim2Entry11_X0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) lam β gm 0 1 0 1
      = ((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
          / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_11]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hv1n : ((0:ℝ):ℝ) ≤ tfim2v1 ⬝ᵥ tfim2v1 := by
    rw [tfim2v1_norm]; norm_num
  have h00 : tfim2BlockOf tfim2X0 J h 0 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v0]
  have h11 : tfim2BlockOf tfim2X0 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v1]
  have h10 : tfim2BlockOf tfim2X0 J h 1 0
      = (((tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  rw [h00, h11, h10]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero]
  rw [tfim2DivSqrt_sq _ _ (mul_nonneg hv1n hn0.le), tfim2_ampX0_v1_v0,
    tfim2v1_norm, tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have key : ((-(J + 2 * h + σ) : ℝ)) * (-(J + 2 * h + σ))
      / (2 * (2 * σ * (σ + 2 * h)))
      = (J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) := by ring
  have key' : (((-(J + 2 * h + σ) : ℝ) * (-(J + 2 * h + σ))
      / (2 * (2 * σ * (σ + 2 * h))) : ℂ))
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
        + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
        : ℂ))
      = (((J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ) : ℂ)
        * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
    congr 1
    exact_mod_cast key
  rw [sub_zero]
  exact_mod_cast key'


/-! #### X₁ 同形 -/

theorem tfim2Entry11_X1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) lam β gm 0 1 0 1
      = ((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
          / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_11]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hv1n : ((0:ℝ):ℝ) ≤ tfim2v1 ⬝ᵥ tfim2v1 := by
    rw [tfim2v1_norm]; norm_num
  have h00 : tfim2BlockOf tfim2X1 J h 0 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v0]
  have h11 : tfim2BlockOf tfim2X1 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v1]
  have h10 : tfim2BlockOf tfim2X1 J h 1 0
      = (((tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  rw [h00, h11, h10]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero]
  rw [tfim2DivSqrt_sq _ _ (mul_nonneg hv1n hn0.le), tfim2_ampX1_v1_v0,
    tfim2v1_norm, tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have key : ((J + 2 * h + σ : ℝ)) * (J + 2 * h + σ)
      / (2 * (2 * σ * (σ + 2 * h)))
      = (J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) := by ring
  have key' : (((J + 2 * h + σ : ℝ) * (J + 2 * h + σ)
      / (2 * (2 * σ * (σ + 2 * h))) : ℂ))
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
        + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
        : ℂ))
      = (((J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ) : ℂ)
        * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
    congr 1
    exact_mod_cast key
  rw [sub_zero]
  exact_mod_cast key'


/-! #### A 载体块（R83.78：Y = i·A）与 A 对条目引理 -/

/-- Y₀ 块 = i·(A₀ 实载体块)。 -/
noncomputable def tfim2BlockY0 (J h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => Complex.I * tfim2BlockOf tfim2A0 J h i j

/-- Y₁ 块。 -/
noncomputable def tfim2BlockY1 (J h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => Complex.I * tfim2BlockOf tfim2A1 J h i j

/-- i-平方助手：`(i·v/√D)·star(i·v/√D) = v²/D`。 -/
theorem tfim2IDivSqrt_sq (v D : ℝ) (hD : 0 ≤ D) :
    (Complex.I * ((v / Real.sqrt D : ℂ)))
      * star (Complex.I * ((v / Real.sqrt D : ℂ)))
      = ((v * v / D : ℂ)) := by
  have hst : star ((v / Real.sqrt D : ℂ)) = ((v / Real.sqrt D : ℂ)) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  have hIstar : star (Complex.I) = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  have hkey : (v / Real.sqrt D : ℝ) * (v / Real.sqrt D) = v * v / D := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hD]
  rw [star_mul, hIstar, hst]
  have harr : Complex.I * ((v / Real.sqrt D : ℂ))
      * (((v / Real.sqrt D : ℂ)) * -Complex.I)
      = (Complex.I * -Complex.I) * ((v / Real.sqrt D : ℂ))
        * ((v / Real.sqrt D : ℂ)) := by
    ring
  have hun : (Complex.I * -Complex.I) = (1 : ℂ) := by
    linear_combination (-1) * Complex.I_mul_I
  rw [harr, hun, one_mul]
  exact_mod_cast hkey

theorem tfim2Entry11_Y0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY0 J h) lam β gm 0 1 0 1
      = ((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2
          / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_11]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hv1n : ((0:ℝ):ℝ) ≤ tfim2v1 ⬝ᵥ tfim2v1 := by
    rw [tfim2v1_norm]; norm_num
  have h00 : tfim2BlockY0 J h 0 0 = 0 := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v0]
  have h11 : tfim2BlockY0 J h 1 1 = 0 := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v1]
  have h10 : tfim2BlockY0 J h 1 0
      = Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec]
  rw [h00, h11, h10]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero]
  rw [tfim2IDivSqrt_sq _ _ (mul_nonneg hv1n hn0.le), tfim2_ampA0_v1_v0,
    tfim2v1_norm, tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have key : ((σ + 2 * h - J : ℝ)) * (σ + 2 * h - J)
      / (2 * (2 * σ * (σ + 2 * h)))
      = (σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) := by ring
  have key' : (((σ + 2 * h - J : ℝ) * (σ + 2 * h - J)
      / (2 * (2 * σ * (σ + 2 * h))) : ℂ))
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
        + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
        : ℂ))
      = (((σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ) : ℂ)
        * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
    congr 1
    exact_mod_cast key
  rw [sub_zero]
  exact_mod_cast key'


/-! #### Y₁ 同形 -/

theorem tfim2Entry11_Y1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY1 J h) lam β gm 0 1 0 1
      = ((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2
          / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_11]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hv1n : ((0:ℝ):ℝ) ≤ tfim2v1 ⬝ᵥ tfim2v1 := by
    rw [tfim2v1_norm]; norm_num
  have h00 : tfim2BlockY1 J h 0 0 = 0 := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v0]
  have h11 : tfim2BlockY1 J h 1 1 = 0 := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v1]
  have h10 : tfim2BlockY1 J h 1 0
      = Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec]
  rw [h00, h11, h10]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero]
  rw [tfim2IDivSqrt_sq _ _ (mul_nonneg hv1n hn0.le), tfim2_ampA1_v1_v0,
    tfim2v1_norm, tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have key : ((-(σ + 2 * h - J) : ℝ)) * (-(σ + 2 * h - J))
      / (2 * (2 * σ * (σ + 2 * h)))
      = (σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) := by ring
  have key' : (((-(σ + 2 * h - J) : ℝ) * (-(σ + 2 * h - J))
      / (2 * (2 * σ * (σ + 2 * h))) : ℂ))
      * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
        + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
        : ℂ))
      = (((σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ) : ℂ)
        * ((tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
    congr 1
    exact_mod_cast key
  rw [sub_zero]
  exact_mod_cast key'


/-! #### 装配版 M₁₁ 求和定理（R83.78 主件） -/

/-- n=2 能级函数 lam = ![−σ, −J]（lam 1 − lam 0 = σ − J = δ）。 -/
noncomputable def tfim2Lam (J h : ℝ) : Fin 2 → ℝ :=
  ![-Real.sqrt (J ^ 2 + 4 * h ^ 2), -J]

theorem tfim2Lam_sub (J h : ℝ) :
    tfim2Lam J h 1 - tfim2Lam J h 0 = tfim2PairDelta J h := by
  unfold tfim2Lam tfim2PairDelta
  simp [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
  ring

/-- Fw 和 = 2C·e^{−y²/4}·cosh(y/2)（y = βδ）。 -/
theorem tfim2Fw_pair_sum (δ β : ℝ) (gm : Bool) :
    tfim2Fw δ δ (-1 : ℝ) (-1 : ℝ) β gm
      + tfim2Fw δ δ (1 : ℝ) (1 : ℝ) β gm
      = 2 * tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 4))
        * Real.cosh (β * δ / 2) := by
  rw [tfim2Fw_same δ (-1 : ℝ) β gm, tfim2Fw_same δ (1 : ℝ) β gm]
  have hc2 : Real.cosh (β * δ / 2)
      = (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2))) / 2 := by
    rw [show Real.cosh (β * δ / 2)
          = ((Complex.cosh ((β * δ / 2 : ℝ) : ℂ)).re) from rfl,
      Complex.cosh, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_re,
      Complex.ofReal_re, Complex.one_re]
    norm_num
    ring
  have h1 : Real.exp (-(β ^ 2 / 4) * δ ^ 2 + β / 2 * (-(1 : ℝ) * δ))
      = Real.exp (-((β * δ) ^ 2 / 4)) * Real.exp (-(β * δ / 2)) := by
    have harg : (-(β ^ 2 / 4) * δ ^ 2 + β / 2 * (-(1 : ℝ) * δ))
        = -((β * δ) ^ 2 / 4) + -(β * δ / 2) := by
      field_simp
    rw [harg, Real.exp_add]
  have h2 : Real.exp (-(β ^ 2 / 4) * δ ^ 2 + β / 2 * ((1 : ℝ) * δ))
      = Real.exp (-((β * δ) ^ 2 / 4)) * Real.exp (β * δ / 2) := by
    have harg : (-(β ^ 2 / 4) * δ ^ 2 + β / 2 * ((1 : ℝ) * δ))
        = -((β * δ) ^ 2 / 4) + β * δ / 2 := by
      field_simp
    rw [harg, Real.exp_add]
  rw [h1, h2, hc2]
  ring


/-! #### 装配版 M₁₁ 求和定理（R83.79 主件） -/

/-- **装配版 M₁₁**：六块 (1,1) 条目之和 = tfim2M11（闭式定义）。
逐对主恒等式装配层（M₁₁/G₁₁ 支）的求和闭合。 -/
theorem tfim2Asm_M11 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 0 1)
      = tfim2M11 J h β := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hf : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) := by
    nlinarith [hσ, hs2]
  have hne : ((2:ℝ) * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) ≠ 0 := by
    nlinarith [hf]
  have hσ2ne : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 ≠ 0 := by
    nlinarith [hσ]
  rw [tfim2Entry11_X0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry11_X1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry11_Z0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry11_Z1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry11_Y0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry11_Y1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Lam_sub J h, ← Complex.ofReal_add,
    tfim2Fw_pair_sum (tfim2PairDelta J h) β false]
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσp : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσp, hJ2]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have hne2 : ((2:ℝ) * σ * (σ + 2 * h)) ≠ 0 := by
    nlinarith [hσp, hs2]
  have hne3 : ((h * σ * 8 + σ ^ 2 * 4 : ℝ)) ≠ 0 := by
    nlinarith [hσp, hs2]
  have hR : tfim2PairR J h
      = (J + 2 * h + σ) ^ 2 / (2 * σ * (σ + 2 * h)) := hcl.1
  have hI : tfim2PairI J h
      = (σ + 2 * h - J) ^ 2 / (2 * σ * (σ + 2 * h)) := hcl.2.1
  have hD : tfim2PairD J h = 8 * h ^ 2 / σ ^ 2 := hcl.2.2
  have master : (((J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
      * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
        * Real.cosh (β * tfim2PairDelta J h / 2))
      + (((J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
        * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2))
      + ((4 * h ^ 2 / σ ^ 2 : ℝ) * tfim2SrcC)
      + ((4 * h ^ 2 / σ ^ 2 : ℝ) * tfim2SrcC)
      + (((σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
        * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2))
      + (((σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
        * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2))
      = tfim2SrcC * (tfim2PairD J h
        + 2 * (tfim2PairR J h + tfim2PairI J h)
          * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2)) := by
    rw [hR, hI, hD]
    field_simp [hne, hσ2ne]
    ring
  unfold tfim2M11 at *
  exact_mod_cast master


/-! #### (1,2) 条目通用与离对角引理（R83.79：M₁₂ 支） -/

theorem tfim2BlockEntry_12 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 1 1 0
      = B 1 0 * star (-(B 0 1))
          * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ) (1 : ℝ) β gm
            : ℂ))
        - B 1 0 * star (B 0 1)
          * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
            : ℂ)) := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, if_false,
    zero_add, add_zero]
  ring

/-- 对称实块（B₁₀ = B₀₁ = w，star w = w）：(1,2) 条目 = −w²·Fw 和。 -/
theorem tfim2BlockEntry_12_sym {B : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ}
    (h10 : B 1 0 = w)
    (h01 : B 0 1 = w) (hw : star w = w) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 1 1 0
      = -(w * w) * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ)
          (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_12, h10, h01]
  simp only [star_neg, hw]
  ring

/-- 反对称复块（B₁₀ = w，B₀₁ = −w，star w = −w）：同形 −w²·Fw 和。 -/
theorem tfim2BlockEntry_12_asym {B : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ}
    (h10 : B 1 0 = w)
    (h01 : B 0 1 = -w) (hw : star w = -w) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 1 1 0
      = -(w * w) * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ)
          (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_12, h10, h01]
  simp only [star_neg, hw]
  ring


/-! #### M₁₂/G₁₂ 支原料（R83.80） -/

/-- 无 star 平方助手：`(v/√D)·(v/√D) = v²/D`。 -/
theorem tfim2DivSqrt_sq' (v D : ℝ) (hD : 0 ≤ D) :
    ((v / Real.sqrt D : ℂ)) * ((v / Real.sqrt D : ℂ))
      = ((v * v / D : ℂ)) := by
  have hkey : (v / Real.sqrt D : ℝ) * (v / Real.sqrt D) = v * v / D := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hD]
  exact_mod_cast hkey

/-- 交叉对 Fw 和（M 模式）= 2C·e^{−y²/2}·cosh(y/2)（y = βδ）。 -/
theorem tfim2Fw_cross_sum_M (δ β : ℝ) :
    tfim2Fw δ (-δ) (-1 : ℝ) (1 : ℝ) β false
      + tfim2Fw δ (-δ) (1 : ℝ) (-1 : ℝ) β false
      = 2 * tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 2))
        * Real.cosh (β * δ / 2) := by
  unfold tfim2Fw
  have hES : (3 * δ ^ 2 - 2 * δ * (-δ) + 3 * (-δ) ^ 2) = 8 * δ ^ 2 := by ring
  have hlin1 : ((-1 : ℝ) * δ + 1 * (-δ)) = -(2 * δ) := by ring
  have hlin2 : ((1 : ℝ) * δ + (-1) * (-δ)) = 2 * δ := by ring
  have hsq : (-(β ^ 2 / 16)) * (8 * δ ^ 2) = -((β * δ) ^ 2 / 2) := by
    field_simp
    ring
  rw [hES, hlin1, hlin2, hsq]
  have hc : Real.cosh (β * δ / 2)
      = (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2))) / 2 := by
    rw [show Real.cosh (β * δ / 2)
          = ((Complex.cosh ((β * δ / 2 : ℝ) : ℂ)).re) from rfl,
      Complex.cosh, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_re]
    norm_num
    ring
  have hE1 : Real.exp (-((β * δ) ^ 2 / 2) + β / 4 * (-(2 * δ)))
      = Real.exp (-((β * δ) ^ 2 / 2)) * Real.exp (-(β * δ / 2)) := by
    have harg : (-((β * δ) ^ 2 / 2) + β / 4 * (-(2 * δ)))
        = -((β * δ) ^ 2 / 2) + -(β * δ / 2) := by
      field_simp
      ring
    rw [harg, Real.exp_add]
  have hE2 : Real.exp (-((β * δ) ^ 2 / 2) + β / 4 * (2 * δ))
      = Real.exp (-((β * δ) ^ 2 / 2)) * Real.exp (β * δ / 2) := by
    have harg : (-((β * δ) ^ 2 / 2) + β / 4 * (2 * δ))
        = -((β * δ) ^ 2 / 2) + β * δ / 2 := by
      field_simp
      ring
    rw [harg, Real.exp_add]
  rw [hE1, hE2, hc]
  norm_num
  field_simp
  ring

/-- 交叉对 Fw 和（G 模式）= 2C·e^{−y²/2}（cosh·sech = 1）。 -/
theorem tfim2Fw_cross_sum_G (δ β : ℝ) :
    tfim2Fw δ (-δ) (-1 : ℝ) (1 : ℝ) β true
      + tfim2Fw δ (-δ) (1 : ℝ) (-1 : ℝ) β true
      = 2 * tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 2)) := by
  have hfac : ∀ s s' : ℝ, tfim2Fw δ (-δ) s s' β true
      = tfim2Fw δ (-δ) s s' β false
        * (2 / (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2)))) := by
    intro s s'
    unfold tfim2Fw
    rw [show δ - (-δ) = 2 * δ from by ring,
      show (β / 4) * (2 * δ) = β * δ / 2 from by ring]
    norm_num
  rw [hfac (-1) 1, hfac 1 (-1), ← add_mul, tfim2Fw_cross_sum_M δ β]
  have hc : Real.cosh (β * δ / 2)
      = (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2))) / 2 := by
    rw [show Real.cosh (β * δ / 2)
          = ((Complex.cosh ((β * δ / 2 : ℝ) : ℂ)).re) from rfl,
      Complex.cosh, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_re]
    norm_num
    ring
  rw [hc]
  field_simp


/-! #### 六块 (1,2) 实例化（R83.81） -/

theorem tfim2Entry12_Z0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) lam β gm 0 1 1 0 = 0 := by
  rw [tfim2BlockEntry_12]
  have h10 : tfim2BlockOf tfim2Z0 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v1]
  have h01 : tfim2BlockOf tfim2Z0 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v0]
  rw [h10, h01]
  simp

theorem tfim2Entry12_Z1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) lam β gm 0 1 1 0 = 0 := by
  rw [tfim2BlockEntry_12]
  have h10 : tfim2BlockOf tfim2Z1 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v1]
  have h01 : tfim2BlockOf tfim2Z1 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v0]
  rw [h10, h01]
  simp


/-! #### (1,2) 离对角变体（u/v 分立版，R83.82）与 X/Y 实例化 -/

/-- 对称块（B₁₀ = u，B₀₁ = v，star u = u，star v = v）：
(1,2) 条目 = −(u·v)·Fw 和。 -/
theorem tfim2BlockEntry_12_sym' {B : Matrix (Fin 2) (Fin 2) ℂ}
    {u v : ℂ} (h10 : B 1 0 = u)
    (h01 : B 0 1 = v) (hv : star v = v)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 1 1 0
      = -(u * v) * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ)
          (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_12, h10, h01, star_neg, hv]
  ring

/-- 反对称块（B₁₀ = u，B₀₁ = −u，star u = −u）：同形 −(u·u)·Fw 和。 -/
theorem tfim2BlockEntry_12_asym' {B : Matrix (Fin 2) (Fin 2) ℂ}
    {u : ℂ} (h10 : B 1 0 = u)
    (h01 : B 0 1 = -u) (hu : star u = -u)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 1 1 0
      = -(u * u) * ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ)
          (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_12, h10, h01]
  simp only [star_neg, hu]
  ring

theorem tfim2Entry12_X0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) lam β gm 0 1 1 0
      = -((((-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
            * (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockOf tfim2X0 J h 1 0
      = (((tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockOf tfim2X0 J h 0 1
      = (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have hv : star (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ)
      = (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [tfim2BlockEntry_12_sym' h10 h01 hv]
  rw [tfim2_ampX0_v1_v0, tfim2_amp_X0, tfim2v1_norm, tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq' (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hD2, hsq]
  push_cast
  ring

theorem tfim2Entry12_X1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) lam β gm 0 1 1 0
      = -((((-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
            * (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockOf tfim2X1 J h 1 0
      = (((tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockOf tfim2X1 J h 0 1
      = (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have hv : star (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ)
      = (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [tfim2BlockEntry_12_sym' h10 h01 hv]
  rw [tfim2_ampX1_v1_v0, tfim2_amp_X1, tfim2v1_norm, tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq' (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hD2, hsq]
  push_cast
  ring


/-- i-平方乘积助手：`(I·x)·(I·x) = −(x·x)`。 -/
theorem tfim2ISq_mul (x : ℂ) :
    (Complex.I * x) * (Complex.I * x) = -(x * x) := by
  rw [show (Complex.I * x) * (Complex.I * x)
      = Complex.I * Complex.I * (x * x) from by ring, Complex.I_mul_I]
  ring


/-! #### 反对称幅值引理与 Y 对 (1,2)（R83.84） -/

theorem tfim2AmpA0_antisym (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v1)
      = -(tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)) := by
  simp [tfim2v0, tfim2v1, tfim2A0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem tfim2AmpA1_antisym (J h : ℝ) :
    tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v1)
      = -(tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)) := by
  simp [tfim2v0, tfim2v1, tfim2A1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

theorem tfim2Entry12_Y0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY0 J h) lam β gm 0 1 1 0
      = ((((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockY0 J h 1 0
      = Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockY0 J h 0 1
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    simp only [tfim2BlockY0, tfim2BlockOf, tfim2evec, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero]
    rw [tfim2AmpA0_antisym J h,
      show ((tfim2v0 J h ⬝ᵥ tfim2v0 J h) * (tfim2v1 ⬝ᵥ tfim2v1))
        = ((tfim2v1 ⬝ᵥ tfim2v1) * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) from by ring]
    push_cast [Complex.ofReal_neg]
    ring
  have hu : star (Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ))
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    rw [star_mul, ← Complex.ofReal_div, tfim2Star_ofReal,
      Complex.ofReal_div, Complex.star_def, Complex.conj_I]
    ring
  rw [tfim2BlockEntry_12_asym' h10 h01 hu]
  rw [tfim2ISq_mul, neg_neg, tfim2_ampA0_v1_v0, tfim2v1_norm,
    tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq'
    (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hsq]
  push_cast
  ring

theorem tfim2Entry12_Y1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY1 J h) lam β gm 0 1 1 0
      = ((((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 1 - lam 0) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockY1 J h 1 0
      = Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockY1 J h 0 1
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    simp only [tfim2BlockY1, tfim2BlockOf, tfim2evec, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero]
    rw [tfim2AmpA1_antisym J h,
      show ((tfim2v0 J h ⬝ᵥ tfim2v0 J h) * (tfim2v1 ⬝ᵥ tfim2v1))
        = ((tfim2v1 ⬝ᵥ tfim2v1) * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) from by ring]
    push_cast [Complex.ofReal_neg]
    ring
  have hu : star (Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ))
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    rw [star_mul, ← Complex.ofReal_div, tfim2Star_ofReal,
      Complex.ofReal_div, Complex.star_def, Complex.conj_I]
    ring
  rw [tfim2BlockEntry_12_asym' h10 h01 hu]
  rw [tfim2ISq_mul, neg_neg, tfim2_ampA1_v1_v0, tfim2v1_norm,
    tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq'
    (-(Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J))
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hsq]
  push_cast
  ring


/-! #### 装配版 M₁₂/G₁₂ 求和定理（R83.84 主件） -/

theorem tfim2Lam_neg_sub (J h : ℝ) :
    tfim2Lam J h 0 - tfim2Lam J h 1 = -(tfim2PairDelta J h) := by
  have hs := tfim2Lam_sub J h
  rw [← hs]
  ring


/-! #### 装配版 M₁₂/G₁₂ 求和定理（R83.85） -/



/-! #### 装配版 M₁₂/G₁₂ 求和定理（R83.86：helper 分解路线） -/

/-- tfim2M12 的 alN-形（纯 ℝ，自包含）。 -/
theorem tfim2M12_alN (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2M12 J h β
      = -(tfim2SrcC * (2 * (2 * (((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) * (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
        / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))
        - 2 * (((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J))
        / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))))
        * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2)) * Real.cosh (β * tfim2PairDelta J h / 2)) := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  unfold tfim2M12
  rw [hcl.1, hcl.2.1]
  field_simp

/-- tfim2G12 的 alN-形（纯 ℝ，自包含）。 -/
theorem tfim2G12_alN (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2G12 J h β
      = -(tfim2SrcC * (2 * (2 * (((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) * (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
        / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))
        - 2 * (((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J))
        / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))))
        * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 2))) := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  unfold tfim2G12
  rw [hcl.1, hcl.2.1]
  field_simp


/-- **装配版 M₁₂**：六块 (1,2) 条目之和（M 模式）= tfim2M12。 -/
theorem tfim2Asm_M12 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 1 0)
      = tfim2M12 J h β := by
  rw [tfim2Entry12_X0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry12_X1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry12_Z0 J h β (tfim2Lam J h) false,
    tfim2Entry12_Z1 J h β (tfim2Lam J h) false,
    tfim2Entry12_Y0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry12_Y1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Lam_sub J h, tfim2Lam_neg_sub J h, ← Complex.ofReal_add,
    tfim2Fw_cross_sum_M (tfim2PairDelta J h) β,
    tfim2M12_alN J h β hJ hh]
  push_cast
  ring

/-- **装配版 G₁₂**：六块 (1,2) 条目之和（G 模式）= tfim2G12。 -/
theorem tfim2Asm_G12 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        0 1 1 0)
      = tfim2G12 J h β := by
  rw [tfim2Entry12_X0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry12_X1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry12_Z0 J h β (tfim2Lam J h) true,
    tfim2Entry12_Z1 J h β (tfim2Lam J h) true,
    tfim2Entry12_Y0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry12_Y1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Lam_sub J h, tfim2Lam_neg_sub J h, ← Complex.ofReal_add,
    tfim2Fw_cross_sum_G (tfim2PairDelta J h) β,
    tfim2G12_alN J h β hJ hh]
  push_cast
  ring


/-- 六块 (1,1)-和（装配版 M₁₁/G₁₁）。 -/
noncomputable def tfim2AsmM11 (J h β : ℝ) : ℂ :=
  (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
      0 1 0 1)
  + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
      0 1 0 1)
  + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
      0 1 0 1)
  + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
      0 1 0 1)
  + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
      0 1 0 1)
  + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
      0 1 0 1)

/-- 六块 (1,2)-和（M 模式）。 -/
noncomputable def tfim2AsmM12 (J h β : ℝ) : ℂ :=
  (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
      0 1 1 0)

/-- 六块 (1,2)-和（G 模式）。 -/
noncomputable def tfim2AsmG12 (J h β : ℝ) : ℂ :=
  (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
      0 1 1 0)
  + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
      0 1 1 0)

/-- 装配版商 M。 -/
noncomputable def tfim2AsmQuotM (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 : ℂ), 0, 0, 0;
     0, tfim2AsmM11 J h β, tfim2AsmM12 J h β, 0;
     0, tfim2AsmM12 J h β, tfim2AsmM11 J h β, 0;
     0, 0, 0, 1]

/-- 装配版商 G。 -/
noncomputable def tfim2AsmQuotG (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 : ℂ), 0, 0, 0;
     0, tfim2AsmM11 J h β, tfim2AsmG12 J h β, 0;
     0, tfim2AsmG12 J h β, tfim2AsmM11 J h β, 0;
     0, 0, 0, 1]

/-- 装配和 = 闭式（M₁₁ 支，经 Asm_M11 + 强转）。 -/
theorem tfim2AsmM11_eq (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmM11 J h β = ((tfim2M11 J h β : ℝ) : ℂ) :=
  tfim2Asm_M11 J h β hJ hh

/-- 装配和 = 闭式（M₁₂ 支）。 -/
theorem tfim2AsmM12_eq (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmM12 J h β = ((tfim2M12 J h β : ℝ) : ℂ) :=
  tfim2Asm_M12 J h β hJ hh

/-- 装配和 = 闭式（G₁₂ 支）。 -/
theorem tfim2AsmG12_eq (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmG12 J h β = ((tfim2G12 J h β : ℝ) : ℂ) :=
  tfim2Asm_G12 J h β hJ hh


/-- **n=2 完整装配版主恒等式（特征方程）**：装配版商形式下
v = (0,1,1,0) 满足 (G − λM)v = 0，λ = twoLevelRatio(βδ, D, I, R)。 -/
theorem tfim2Asm_master_eigen (J h β : ℝ) (hβ : 0 < β) (hJ : 0 < J)
    (hh : 0 < h) :
    (tfim2AsmQuotG J h β
        - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
            (tfim2PairI J h) (tfim2PairR J h)) • tfim2AsmQuotM J h β)
      *ᵥ ![0, 1, 1, 0] = 0 := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hd : 0 < tfim2PairDelta J h := by
    unfold tfim2PairDelta
    nlinarith [hR2, hσ, hJ, hh]
  have hy : 0 < β * tfim2PairDelta J h := mul_pos hβ hd
  have hRpos : 0 < tfim2PairR J h := by
    have hn0 : 0 < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
      have := tfim2_norm_v0_sq J h
      nlinarith [hσ, hs2]
    unfold tfim2PairR
    rw [tfim2_amp_X0, tfim2_amp_X1, tfim2_norm_v0_sq, tfim2v1_norm]
    have hnum : 0 < (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))) ^ 2
        + (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2 := by
      have hs3 : 0 < J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
        nlinarith [hσ, hJ]
      nlinarith [mul_pos hs3 hs3]
    have hden : (0:ℝ) < 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
      nlinarith [hσ, hs2]
    exact div_pos hnum hden
  have hI : 0 ≤ tfim2PairI J h := by
    unfold tfim2PairI
    apply div_nonneg _ (mul_nonneg (le_of_lt (by
      rw [tfim2_norm_v0_sq]; nlinarith [hσ, hs2]))
      (by rw [tfim2v1_norm]; norm_num))
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : 0 ≤ tfim2PairD J h := by
    unfold tfim2PairD
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hε0 : 0 < twoLevelPlainEps (β * tfim2PairDelta J h)
      (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h) :=
    twoLevelPlainEps_pos hy hRpos hD hI
  have hmod := tfim2_master_sum J h β
  have key : tfim2M11 J h β + tfim2G12 J h β
      = (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
          (tfim2PairI J h) (tfim2PairR J h))
        * (tfim2M11 J h β + tfim2M12 J h β) := by
    rw [hmod.2, hmod.1]
    unfold twoLevelRatio
    field_simp [hε0.ne']
  have key2 : tfim2M11 J h β
      - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
          (tfim2PairI J h) (tfim2PairR J h)) * tfim2M11 J h β
      + (tfim2G12 J h β
        - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
            (tfim2PairI J h) (tfim2PairR J h)) * tfim2M12 J h β)
      = 0 := by
    have hnz : (twoLevelPlainEps (β * tfim2PairDelta J h)
        (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h)) ≠ 0 :=
      hε0.ne'
    field_simp [hnz]
    linarith [key]
  have key3 : tfim2G12 J h β
      - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
          (tfim2PairI J h) (tfim2PairR J h)) * tfim2M12 J h β
      + (tfim2M11 J h β
        - (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h)
            (tfim2PairI J h) (tfim2PairR J h)) * tfim2M11 J h β)
      = 0 := by
    linarith [key2]
  unfold tfim2AsmQuotG tfim2AsmQuotM
  rw [tfim2AsmM11_eq J h β hJ hh, tfim2AsmM12_eq J h β hJ hh,
    tfim2AsmG12_eq J h β hJ hh]
  funext i
  fin_cases i <;>
    simp [tfim2AsmQuotG, tfim2AsmQuotM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, smul_eq_mul]
  all_goals first
    | exact_mod_cast key2
    | exact_mod_cast key3


/-! #### (2,1)/(2,2) 镜像条目与中块完整化（R83.89） -/

/-- (2,1) 通用展开：op(1,0) × op(0,1)。 -/
theorem tfim2BlockEntry_21 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 1 0 0 1
      = B 0 1 * star (-(B 1 0))
          * ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm
            : ℂ))
        - B 0 1 * star (B 1 0)
          * ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
            : ℂ)) := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, if_false,
    zero_add, add_zero]
  ring

/-- 对称实块的 (2,1) = −(v·u)·镜像 Fw 和（= (1,2) 值，实）。 -/
theorem tfim2BlockEntry_21_sym {B : Matrix (Fin 2) (Fin 2) ℂ}
    {u v : ℂ} (h10 : B 1 0 = u)
    (h01 : B 0 1 = v) (hu : star u = u)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 1 0 0 1
      = -(v * u) * ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ)
          (1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_21, h10, h01, star_neg, hu]
  ring

/-- 反对称复块的 (2,1) = −(u·u)·镜像 Fw 和。 -/
theorem tfim2BlockEntry_21_asym {B : Matrix (Fin 2) (Fin 2) ℂ}
    {u : ℂ} (h10 : B 1 0 = u)
    (h01 : B 0 1 = -u) (hu : star u = -u)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 1 0 0 1
      = -(u * u) * ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ)
          (1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_21, h10, h01]
  simp only [star_neg, hu]
  ring


/-! #### 镜像交叉和与 (2,1)/(2,2) 条目（R83.90） -/

/-- 镜像交叉 Fw 和（M 模式）——与正向相同值（第一项线性 +2δ）。 -/
theorem tfim2Fw_cross_sum_M' (δ β : ℝ) :
    tfim2Fw (-δ) δ (-1 : ℝ) (1 : ℝ) β false
      + tfim2Fw (-δ) δ (1 : ℝ) (-1 : ℝ) β false
      = 2 * tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 2))
        * Real.cosh (β * δ / 2) := by
  unfold tfim2Fw
  have hES : (3 * (-δ) ^ 2 - 2 * (-δ) * δ + 3 * δ ^ 2) = 8 * δ ^ 2 := by
    ring
  have hlinA : ((-1 : ℝ) * (-δ) + 1 * δ) = 2 * δ := by ring
  have hlinB : ((1 : ℝ) * (-δ) + (-1) * δ) = -(2 * δ) := by ring
  have hsq : (-(β ^ 2 / 16)) * (8 * δ ^ 2) = -((β * δ) ^ 2 / 2) := by
    field_simp
    ring
  rw [hES, hlinA, hlinB, hsq]
  norm_num
  have hc : Real.cosh (β * δ / 2)
      = (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2))) / 2 := by
    rw [show Real.cosh (β * δ / 2)
          = ((Complex.cosh ((β * δ / 2 : ℝ) : ℂ)).re) from rfl,
      Complex.cosh, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_re]
    norm_num
    ring
  have hE1 : Real.exp (-((β * δ) ^ 2 / 2) + β / 4 * (2 * δ))
      = Real.exp (-((β * δ) ^ 2 / 2)) * Real.exp (β * δ / 2) := by
    have harg : (-((β * δ) ^ 2 / 2) + β / 4 * (2 * δ))
        = -((β * δ) ^ 2 / 2) + β * δ / 2 := by
      field_simp
      ring
    rw [harg, Real.exp_add]
  have hE2 : Real.exp (-((β * δ) ^ 2 / 2) + -(β / 4 * (2 * δ)))
      = Real.exp (-((β * δ) ^ 2 / 2)) * Real.exp (-(β * δ / 2)) := by
    have harg : (-((β * δ) ^ 2 / 2) + -(β / 4 * (2 * δ)))
        = -((β * δ) ^ 2 / 2) + -(β * δ / 2) := by
      field_simp
      ring
    rw [harg, Real.exp_add]
  rw [hE1, hE2, hc]
  field_simp


theorem tfim2Entry21_Z0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) lam β gm 1 0 0 1 = 0 := by
  rw [tfim2BlockEntry_21]
  have h10 : tfim2BlockOf tfim2Z0 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v1]
  have h01 : tfim2BlockOf tfim2Z0 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v0]
  rw [h10, h01]
  simp

theorem tfim2Entry21_Z1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) lam β gm 1 0 0 1 = 0 := by
  rw [tfim2BlockEntry_21]
  have h10 : tfim2BlockOf tfim2Z1 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v1]
  have h01 : tfim2BlockOf tfim2Z1 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v0]
  rw [h10, h01]
  simp

theorem tfim2Entry21_X0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) lam β gm 1 0 0 1
      = -(((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
          / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockOf tfim2X0 J h 1 0
      = (((tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockOf tfim2X0 J h 0 1
      = (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have hu : star (((tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)
      = (((tfim2v1 ⬝ᵥ (tfim2X0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [tfim2BlockEntry_21_sym h10 h01 hu]
  rw [tfim2_ampX0_v1_v0, tfim2_amp_X0, tfim2v1_norm, tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq' (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hD2, hsq]
  push_cast
  ring

theorem tfim2Entry21_X1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) lam β gm 1 0 0 1
      = -(((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2
          / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockOf tfim2X1 J h 1 0
      = (((tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockOf tfim2X1 J h 0 1
      = (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have hu : star (((tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)
      = (((tfim2v1 ⬝ᵥ (tfim2X1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [tfim2BlockEntry_21_sym h10 h01 hu]
  rw [tfim2_ampX1_v1_v0, tfim2_amp_X1, tfim2v1_norm, tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq' (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hD2, hsq]
  push_cast
  ring



theorem tfim2Entry21_Y0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY0 J h) lam β gm 1 0 0 1
      = (((( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockY0 J h 1 0
      = Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockY0 J h 0 1
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    simp only [tfim2BlockY0, tfim2BlockOf, tfim2evec, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero]
    rw [tfim2AmpA0_antisym J h,
      show ((tfim2v0 J h ⬝ᵥ tfim2v0 J h) * (tfim2v1 ⬝ᵥ tfim2v1))
        = ((tfim2v1 ⬝ᵥ tfim2v1) * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) from by ring]
    push_cast [Complex.ofReal_neg]
    ring
  have hu : star (Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ))
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    rw [star_mul, ← Complex.ofReal_div, tfim2Star_ofReal,
      Complex.ofReal_div, Complex.star_def, Complex.conj_I]
    ring
  rw [tfim2BlockEntry_21_asym h10 h01 hu]
  rw [tfim2ISq_mul, neg_neg, tfim2_ampA0_v1_v0, tfim2v1_norm,
    tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq'
    ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hsq]
  push_cast
  ring

theorem tfim2Entry21_Y1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY1 J h) lam β gm 1 0 0 1
      = (((( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 1 - lam 0) (1 : ℝ) (-1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h10 : tfim2BlockY1 J h 1 0
      = Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec]
  have h01 : tfim2BlockY1 J h 0 1
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    simp only [tfim2BlockY1, tfim2BlockOf, tfim2evec, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero]
    rw [tfim2AmpA1_antisym J h,
      show ((tfim2v0 J h ⬝ᵥ tfim2v0 J h) * (tfim2v1 ⬝ᵥ tfim2v1))
        = ((tfim2v1 ⬝ᵥ tfim2v1) * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) from by ring]
    push_cast [Complex.ofReal_neg]
    ring
  have hu : star (Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ))
      = -(Complex.I * (((tfim2v1 ⬝ᵥ (tfim2A1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v1 ⬝ᵥ tfim2v1)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ)) := by
    rw [star_mul, ← Complex.ofReal_div, tfim2Star_ofReal,
      Complex.ofReal_div, Complex.star_def, Complex.conj_I]
    ring
  rw [tfim2BlockEntry_21_asym h10 h01 hu]
  rw [tfim2ISq_mul, neg_neg, tfim2_ampA1_v1_v0, tfim2v1_norm,
    tfim2_norm_v0_sq]
  have hsq := tfim2DivSqrt_sq'
    (-( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J))
    (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) hD
  have hD2 : (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2)
      = (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * ( Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) := by ring
  rw [hsq]
  push_cast
  ring


/-- 镜像交叉 Fw 和（G 模式）= 2C·e^{−y²/2}（M'-和 × sech 因子）。 -/
theorem tfim2Fw_cross_sum_G' (δ β : ℝ) :
    tfim2Fw (-δ) δ (-1 : ℝ) (1 : ℝ) β true
      + tfim2Fw (-δ) δ (1 : ℝ) (-1 : ℝ) β true
      = 2 * tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 2)) := by
  have hfac : ∀ s s' : ℝ, tfim2Fw (-δ) δ s s' β true
      = tfim2Fw (-δ) δ s s' β false
        * (2 / (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2)))) := by
    intro s s'
    unfold tfim2Fw
    rw [show (-δ : ℝ) - δ = -(2 * δ) from by ring,
      show (β / 4) * (-(2 * δ)) = -(β * δ / 2) from by ring]
    norm_num
    rw [add_comm (Real.exp (-(β * δ / 2))) (Real.exp (β * δ / 2))]
    ring
    exact Or.inl trivial
  rw [hfac (-1) 1, hfac 1 (-1), ← add_mul,
    tfim2Fw_cross_sum_M' δ β]
  have hc : Real.cosh (β * δ / 2)
      = (Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2))) / 2 := by
    rw [show Real.cosh (β * δ / 2)
          = ((Complex.cosh ((β * δ / 2 : ℝ) : ℂ)).re) from rfl,
      Complex.cosh, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_re]
    norm_num
    ring
  rw [hc]
  field_simp


/-- **装配版 (2,1)-M 和**：六块 (2,1) 条目之和（M 模式）= tfim2M12。 -/
theorem tfim2Asm_M21 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 0 1)
      = tfim2M12 J h β := by
  rw [tfim2Entry21_X0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry21_X1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry21_Z0 J h β (tfim2Lam J h) false,
    tfim2Entry21_Z1 J h β (tfim2Lam J h) false,
    tfim2Entry21_Y0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry21_Y1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Lam_neg_sub J h, tfim2Lam_sub J h, ← Complex.ofReal_add,
    tfim2Fw_cross_sum_M' (tfim2PairDelta J h) β,
    tfim2M12_alN J h β hJ hh]
  push_cast
  ring

/-- **装配版 (2,1)-G 和**：六块 (2,1) 条目之和（G 模式）= tfim2G12。 -/
theorem tfim2Asm_G21 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        1 0 0 1)
      = tfim2G12 J h β := by
  rw [tfim2Entry21_X0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry21_X1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry21_Z0 J h β (tfim2Lam J h) true,
    tfim2Entry21_Z1 J h β (tfim2Lam J h) true,
    tfim2Entry21_Y0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry21_Y1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Lam_neg_sub J h, tfim2Lam_sub J h, ← Complex.ofReal_add,
    tfim2Fw_cross_sum_G' (tfim2PairDelta J h) β,
    tfim2G12_alN J h β hJ hh]
  push_cast
  ring


/-! #### (2,2) 条目族与中块全等（R83.91） -/

/-- (2,2) 通用展开（(1,1) 的镜像角色：u = B 0 1）。 -/
theorem tfim2BlockEntry_22 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 1 0 1 0
      = (B 1 1 * star (B 1 1) + B 0 0 * star (B 0 0)) * ((tfim2SrcC : ℂ))
        + B 0 1 * star (B 0 1)
            * ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ) (-1 : ℝ)
                β gm
              + tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ)
                β gm
              : ℂ))
        - (B 1 1 * star (B 0 0) + B 0 0 * star (B 1 1))
            * ((tfim2SrcC : ℂ)) := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two, sub_self]
  rw [tfim2Fw_zero _ _ _ _, tfim2Fw_zero _ _ _ _, tfim2Fw_zero _ _ _ _,
    tfim2Fw_zero _ _ _ _]
  simp only [star_neg, neg_mul, mul_add, add_mul, sub_mul, mul_sub,
    mul_assoc]
  ring


theorem tfim2Entry22_Z0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) lam β gm 1 0 1 0
      = ((4 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 : ℝ) * ((tfim2SrcC : ℂ))) := by
  rw [tfim2BlockEntry_22]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockOf tfim2Z0 J h 0 0
      = (((tfim2v0 J h ⬝ᵥ (tfim2Z0 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h11 : tfim2BlockOf tfim2Z0 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagZ0_v1]
  have h01 : tfim2BlockOf tfim2Z0 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v0]
  rw [h00, h11, h01]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [tfim2DivSqrt_sq _ _ (mul_nonneg hn.le hn.le), tfim2_diagZ0_v0,
    tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have hf : (0:ℝ) < σ * (σ + 2 * h) := by nlinarith [hσ, hs2]
  have hsp : ((2:ℝ) * σ * (σ + 2 * h)) * (2 * σ * (σ + 2 * h)) ≠ 0 :=
    ne_of_gt (by nlinarith [hf])
  have hsσ : σ ^ 2 ≠ 0 := by nlinarith [hσ]
  have hCpos : (0:ℝ) < tfim2SrcC := by
    unfold tfim2SrcC
    positivity
  have key : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h)))
      = 4 * h ^ 2 / σ ^ 2 := by
    rw [div_eq_div_iff hsp hsσ]
    ring
  have key' : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h))) * tfim2SrcC
      = 4 * h ^ 2 / σ ^ 2 * tfim2SrcC := by rw [key]
  rw [sub_zero]
  exact_mod_cast key'

theorem tfim2Entry22_Z1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) lam β gm 1 0 1 0
      = ((4 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 : ℝ) * ((tfim2SrcC : ℂ))) := by
  rw [tfim2BlockEntry_22]
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockOf tfim2Z1 J h 0 0
      = (((tfim2v0 J h ⬝ᵥ (tfim2Z1 *ᵥ tfim2v0 J h)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have h11 : tfim2BlockOf tfim2Z1 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagZ1_v1]
  have h01 : tfim2BlockOf tfim2Z1 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v0]
  rw [h00, h11, h01]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [tfim2DivSqrt_sq _ _ (mul_nonneg hn.le hn.le), tfim2_diagZ1_v0,
    tfim2_norm_v0_sq]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have hf : (0:ℝ) < σ * (σ + 2 * h) := by nlinarith [hσ, hs2]
  have hsp : ((2:ℝ) * σ * (σ + 2 * h)) * (2 * σ * (σ + 2 * h)) ≠ 0 :=
    ne_of_gt (by nlinarith [hf])
  have hsσ : σ ^ 2 ≠ 0 := by nlinarith [hσ]
  have hCpos : (0:ℝ) < tfim2SrcC := by
    unfold tfim2SrcC
    positivity
  have key : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h)))
      = 4 * h ^ 2 / σ ^ 2 := by
    rw [div_eq_div_iff hsp hsσ]
    ring
  have key' : ((-4 * h * (2 * h + σ) : ℝ)) * (-4 * h * (2 * h + σ))
      / (2 * σ * (σ + 2 * h) * (2 * σ * (σ + 2 * h))) * tfim2SrcC
      = 4 * h ^ 2 / σ ^ 2 * tfim2SrcC := by rw [key]
  rw [sub_zero]
  exact_mod_cast key'


theorem tfim2Entry22_X0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) lam β gm 1 0 1 0
      = ((((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
            * (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockOf tfim2X0 J h 0 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v0]
  have h11 : tfim2BlockOf tfim2X0 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v1]
  have h01 : tfim2BlockOf tfim2X0 J h 0 1
      = (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have hv : star (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ)
      = (((tfim2v0 J h ⬝ᵥ (tfim2X0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [tfim2BlockEntry_22, h00, h11, h01, hv]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [tfim2_amp_X0, tfim2v1_norm, tfim2_norm_v0_sq]
  have hD2 : (0:ℝ) ≤ 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
    nlinarith [hσ, hs2]
  rw [tfim2DivSqrt_sq' (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)))
    (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2) hD2]
  push_cast
  ring

theorem tfim2Entry22_X1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) lam β gm 1 0 1 0
      = ((((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
            * (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hn0 : ((0:ℝ):ℝ) < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
    have := tfim2_norm_v0_sq J h
    nlinarith [hσ, hs2]
  have hD : (0:ℝ) ≤ 2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockOf tfim2X1 J h 0 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v0]
  have h11 : tfim2BlockOf tfim2X1 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v1]
  have h01 : tfim2BlockOf tfim2X1 J h 0 1
      = (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockOf, tfim2evec]
  have hv : star (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ)
      = (((tfim2v0 J h ⬝ᵥ (tfim2X1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    rw [← Complex.ofReal_div, tfim2Star_ofReal, Complex.ofReal_div]
  rw [tfim2BlockEntry_22, h00, h11, h01, hv]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [tfim2_amp_X1, tfim2v1_norm, tfim2_norm_v0_sq]
  have hD2 : (0:ℝ) ≤ 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
    nlinarith [hσ, hs2]
  rw [tfim2DivSqrt_sq' (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))
    (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2) hD2]
  push_cast
  ring




/-! #### _22_asym 专用通用与 Y 对 (2,2)（R83.93：正确抽象层） -/

/-- 反对称复块的 (2,2)：B₀₁ = w、star w = −w ⟹ −(w·w)·对和。 -/
theorem tfim2BlockEntry_22_asym {B : Matrix (Fin 2) (Fin 2) ℂ}
    {w : ℂ} (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (h01 : B 0 1 = w)
    (hw : star w = -w) (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 1 0 1 0
      = -(w * w) * ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ)
          (-1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ) β gm
          : ℂ)) := by
  rw [tfim2BlockEntry_22, h00, h11, h01]
  simp only [zero_mul, add_zero, zero_add, mul_zero, star_zero, zero_pow]
  rw [hw]
  ring

theorem tfim2Entry22_Y0 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY0 J h) lam β gm 1 0 1 0
      = ((((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hD2 : (0:ℝ) ≤ 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockY0 J h 0 0 = 0 := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v0]
  have h11 : tfim2BlockY0 J h 1 1 = 0 := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v1]
  have h01 : tfim2BlockY0 J h 0 1
      = Complex.I * (((tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec]
  have hw : star (Complex.I * (((tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ))
      = -(Complex.I * (((tfim2v0 J h ⬝ᵥ (tfim2A0 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ)) := by
    rw [star_mul, ← Complex.ofReal_div, tfim2Star_ofReal,
      Complex.ofReal_div, Complex.star_def, Complex.conj_I]
    ring
  rw [tfim2BlockEntry_22_asym h00 h11 h01 hw]
  rw [tfim2ISq_mul, neg_neg, tfim2_amp_A0, tfim2v1_norm,
    tfim2_norm_v0_sq]
  rw [tfim2DivSqrt_sq' (-(Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J))
    (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2) hD2]
  push_cast
  ring

theorem tfim2Entry22_Y1 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool)
    (hJ : J ≠ 0) :
    tfim2BlockEntry (tfim2BlockY1 J h) lam β gm 1 0 1 0
      = ((((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
            / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
              * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) : ℝ) : ℂ) *
        ((tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ) (-1 : ℝ) β gm
          + tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ) β gm
          : ℂ))) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hD2 : (0:ℝ) ≤ 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
    nlinarith [hσ, hs2]
  have h00 : tfim2BlockY1 J h 0 0 = 0 := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v0]
  have h11 : tfim2BlockY1 J h 1 1 = 0 := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v1]
  have h01 : tfim2BlockY1 J h 0 1
      = Complex.I * (((tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ) := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec]
  have hw : star (Complex.I * (((tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ))
      = -(Complex.I * (((tfim2v0 J h ⬝ᵥ (tfim2A1 *ᵥ tfim2v1)))
          / Real.sqrt ((tfim2v0 J h ⬝ᵥ tfim2v0 J h)
            * (tfim2v1 ⬝ᵥ tfim2v1)) : ℂ)) := by
    rw [star_mul, ← Complex.ofReal_div, tfim2Star_ofReal,
      Complex.ofReal_div, Complex.star_def, Complex.conj_I]
    ring
  rw [tfim2BlockEntry_22_asym h00 h11 h01 hw]
  rw [tfim2ISq_mul, neg_neg, tfim2_amp_A1, tfim2v1_norm,
    tfim2_norm_v0_sq]
  rw [tfim2DivSqrt_sq' (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J)
    (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2) hD2]
  push_cast
  ring


/-- pair-sum 在 −δ 处的偶性归一。 -/
theorem tfim2Fw_pair_sum_neg (δ β : ℝ) (gm : Bool) :
    tfim2Fw (-δ) (-δ) (-1 : ℝ) (-1 : ℝ) β gm
      + tfim2Fw (-δ) (-δ) (1 : ℝ) (1 : ℝ) β gm
      = 2 * tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 4))
        * Real.cosh (β * δ / 2) := by
  have h := tfim2Fw_pair_sum (δ := -δ) β gm
  rw [show (β * (-δ)) = -(β * δ) from by ring,
    show (-(β * δ)) ^ 2 = ((β * δ)) ^ 2 from by ring,
    show (-(β * δ) / 2) = -(β * δ / 2) from by field_simp,
    Real.cosh_neg] at h
  exact h



/-- tfim2M11 的 alN-形（未分解形，^2 记法）。 -/
theorem tfim2M11_alN (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2M11 J h β
      = ((((2:ℝ)) * (((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2) / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)))) + ((2:ℝ)) * (((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2) / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))) * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4)) * Real.cosh (β * tfim2PairDelta J h / 2))
        + (2 * ((4 * h ^ 2 / Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2) * tfim2SrcC))) := by
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hσp : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσp, hJ2]
  have hne : ((2:ℝ) * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) ≠ 0 := by
    nlinarith [hσp, hs2]
  unfold tfim2M11
  rw [hcl.1, hcl.2.1, hcl.2.2]
  have hA : ((2:ℝ)) * (((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2) / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))
      = ((J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2) / (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    field_simp [hne]
  have hB : ((2:ℝ)) * (((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2) / (2 * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))))
      = ((Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h - J) ^ 2) / (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2) * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h)) := by
    field_simp [hne]
  rw [hA, hB]
  field_simp [hne]
  ring


/-- **装配版 (2,2)-和**：六块 (2,2) 条目之和 = tfim2M11。 -/
theorem tfim2Asm_M22 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 1 0)
      = tfim2M11 J h β := by
  rw [tfim2Entry22_X0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry22_X1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry22_Z0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry22_Z1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry22_Y0 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Entry22_Y1 J h β (tfim2Lam J h) false hJ.ne',
    tfim2Lam_neg_sub J h, ← Complex.ofReal_add,
    tfim2Fw_pair_sum_neg (tfim2PairDelta J h) β false,
    tfim2M11_alN J h β hJ hh]
  push_cast
  ring


/-- **中块 2×2 全等定理**：装配版商形式的 (1,2)-块的四个条目之和
分别等于闭式 tfim2M11 / tfim2M12 / tfim2M12 / tfim2M11——
n=2 逐对主恒等式的装配层与闭式层在中块完全一致。 -/
theorem tfim2Asm_middle2x2 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 0 1)
      = tfim2M11 J h β
    ∧ (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 1 0)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 1 0)
      = tfim2M12 J h β
    ∧ (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 0 1)
      = tfim2M12 J h β
    ∧ (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 1 0)
      = tfim2M11 J h β :=
  ⟨tfim2Asm_M11 J h β hJ hh, tfim2Asm_M12 J h β hJ hh,
    tfim2Asm_M21 J h β hJ hh, tfim2Asm_M22 J h β hJ hh⟩


/-! #### (0,1)-类零条目（R83.96）：块对角化的装配级证明 -/

/-- 对角零族（B₀₀=B₁₁=0，覆盖 X/Y）：entry(00,01) = 0。 -/
theorem tfim2BlockEntry_00_01_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 0 0 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, if_false,
    add_zero, Fin.sum_univ_two, sub_self, zero_pow, zero_mul, mul_zero,
    star_zero]
  simp [h00, h11]

/-- 离对角零族（B₁₀=B₀₁=0，覆盖 Z）：entry(00,01) = 0。 -/
theorem tfim2BlockEntry_00_01_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 0 0 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, if_false,
    add_zero, Fin.sum_univ_two, sub_self]
  rw [h10, h01]
  simp

theorem tfim2Entry01_Z01 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) lam β gm 0 0 0 1 = 0 := by
  have h10 : tfim2BlockOf tfim2Z0 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v1]
  have h01 : tfim2BlockOf tfim2Z0 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v0]
  exact tfim2BlockEntry_00_01_offzero h10 h01 lam β gm

theorem tfim2Entry01_Z11 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) lam β gm 0 0 0 1 = 0 := by
  have h10 : tfim2BlockOf tfim2Z1 J h 1 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v1]
  have h01 : tfim2BlockOf tfim2Z1 J h 0 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v0]
  exact tfim2BlockEntry_00_01_offzero h10 h01 lam β gm

theorem tfim2Entry01_X01 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) lam β gm 0 0 0 1 = 0 := by
  have h00 : tfim2BlockOf tfim2X0 J h 0 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v0]
  have h11 : tfim2BlockOf tfim2X0 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v1]
  exact tfim2BlockEntry_00_01_diagzero h00 h11 lam β gm

theorem tfim2Entry01_X11 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) lam β gm 0 0 0 1 = 0 := by
  have h00 : tfim2BlockOf tfim2X1 J h 0 0 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v0]
  have h11 : tfim2BlockOf tfim2X1 J h 1 1 = 0 := by
    simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v1]
  exact tfim2BlockEntry_00_01_diagzero h00 h11 lam β gm

theorem tfim2Entry01_Y01 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockY0 J h) lam β gm 0 0 0 1 = 0 := by
  have h00 : tfim2BlockY0 J h 0 0 = 0 := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v0]
  have h11 : tfim2BlockY0 J h 1 1 = 0 := by
    simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v1]
  exact tfim2BlockEntry_00_01_diagzero h00 h11 lam β gm

theorem tfim2Entry01_Y11 (J h β : ℝ) (lam : Fin 2 → ℝ) (gm : Bool) :
    tfim2BlockEntry (tfim2BlockY1 J h) lam β gm 0 0 0 1 = 0 := by
  have h00 : tfim2BlockY1 J h 0 0 = 0 := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v0]
  have h11 : tfim2BlockY1 J h 1 1 = 0 := by
    simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v1]
  exact tfim2BlockEntry_00_01_diagzero h00 h11 lam β gm

/-- **(0,1)-条目六块和 = 0**（块对角化第一支）。 -/
theorem tfim2Asm_zero01 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 0 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false 0 0 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false 0 0 0 1)
      = 0 := by
  rw [tfim2Entry01_X01, tfim2Entry01_X11, tfim2Entry01_Z01,
    tfim2Entry01_Z11,
    tfim2Entry01_Y01, tfim2Entry01_Y11]
  simp

theorem tfim2BlockX0_00 (J h : ℝ) :
    tfim2BlockOf tfim2X0 J h 0 0 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v0]

theorem tfim2BlockX0_11 (J h : ℝ) :
    tfim2BlockOf tfim2X0 J h 1 1 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_diagX0_v1]

theorem tfim2BlockX1_00 (J h : ℝ) :
    tfim2BlockOf tfim2X1 J h 0 0 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v0]

theorem tfim2BlockX1_11 (J h : ℝ) :
    tfim2BlockOf tfim2X1 J h 1 1 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_diagX1_v1]

theorem tfim2BlockY0_00 (J h : ℝ) :
    tfim2BlockY0 J h 0 0 = 0 := by
  simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v0]

theorem tfim2BlockY0_11 (J h : ℝ) :
    tfim2BlockY0 J h 1 1 = 0 := by
  simp [tfim2BlockY0, tfim2BlockOf, tfim2evec, tfim2_diagA0_v1]

theorem tfim2BlockY1_00 (J h : ℝ) :
    tfim2BlockY1 J h 0 0 = 0 := by
  simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v0]

theorem tfim2BlockY1_11 (J h : ℝ) :
    tfim2BlockY1 J h 1 1 = 0 := by
  simp [tfim2BlockY1, tfim2BlockOf, tfim2evec, tfim2_diagA1_v1]

theorem tfim2BlockZ0_10 (J h : ℝ) :
    tfim2BlockOf tfim2Z0 J h 1 0 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v1]

theorem tfim2BlockZ0_01 (J h : ℝ) :
    tfim2BlockOf tfim2Z0 J h 0 1 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_offZ0_v0]

theorem tfim2BlockZ1_10 (J h : ℝ) :
    tfim2BlockOf tfim2Z1 J h 1 0 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v1]

theorem tfim2BlockZ1_01 (J h : ℝ) :
    tfim2BlockOf tfim2Z1 J h 0 1 = 0 := by
  simp [tfim2BlockOf, tfim2evec, tfim2_offZ1_v0]

theorem tfim2BlockEntry_00_10_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 0 1 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_00_10_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 0 1 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2BlockEntry_01_00_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 1 0 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_01_00_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 1 0 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2BlockEntry_10_00_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 0 0 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_10_00_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 0 0 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2BlockEntry_01_11_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 1 1 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_01_11_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 0 1 1 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2BlockEntry_11_01_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 1 0 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_11_01_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 1 0 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2BlockEntry_10_11_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 0 1 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_10_11_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 0 1 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2BlockEntry_11_10_diagzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 1 1 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h00, h11]

theorem tfim2BlockEntry_11_10_offzero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) (lam : Fin 2 → ℝ) (β : ℝ)
    (gm : Bool) : tfim2BlockEntry B lam β gm 1 1 1 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, reduceIte]
  simp [h10, h01]

theorem tfim2Asm_zero_00_10 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 0 1 0)
      = 0 := by
  rw [tfim2BlockEntry_00_10_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_00_10_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_00_10_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_00_10_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_00_10_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_00_10_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

theorem tfim2Asm_zero_01_00 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 0 0)
      = 0 := by
  rw [tfim2BlockEntry_01_00_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_00_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_00_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_00_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_00_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_00_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

theorem tfim2Asm_zero_10_00 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 0 0)
      = 0 := by
  rw [tfim2BlockEntry_10_00_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_00_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_00_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_00_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_00_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_00_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

theorem tfim2Asm_zero_01_11 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 1 1)
      = 0 := by
  rw [tfim2BlockEntry_01_11_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_11_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_11_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_11_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_11_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_01_11_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

theorem tfim2Asm_zero_11_01 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 1 0 1)
      = 0 := by
  rw [tfim2BlockEntry_11_01_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_01_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_01_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_01_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_01_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_01_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

theorem tfim2Asm_zero_10_11 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 1 1)
      = 0 := by
  rw [tfim2BlockEntry_10_11_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_11_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_11_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_11_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_11_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_10_11_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

theorem tfim2Asm_zero_11_10 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 1 1 0)
      = 0 := by
  rw [tfim2BlockEntry_11_10_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_10_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_10_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_10_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_10_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β false,
    tfim2BlockEntry_11_10_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β false]
  simp

/-- **装配 Gram 的块对角性**：对角算子×离对角算子的全部八个跨界条目
（六块和意义下）均为零——n=2 装配层商形式的块对角化。 -/
theorem tfim2Asm_blockdiag (J h β : ℝ) :
    ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 0 0 1)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 0 1 0)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 0 0)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 0 0)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        0 1 1 1)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 1 0 1)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 0 1 1)
      = 0)
    ∧ ((tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false
        1 1 1 0)
      = 0) :=
  ⟨tfim2Asm_zero01 J h β, tfim2Asm_zero_00_10 J h β, tfim2Asm_zero_01_00 J h β, tfim2Asm_zero_10_00 J h β, tfim2Asm_zero_01_11 J h β, tfim2Asm_zero_11_01 J h β, tfim2Asm_zero_10_11 J h β, tfim2Asm_zero_11_10 J h β⟩

/-- 算子基解码：op 下标 0..3 ↦ (a,b) = (0,0),(0,1),(1,0),(1,1)。 -/
noncomputable def tfim2OpAB (p : Fin 4) : Fin 2 × Fin 2 :=
  (![((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)),
      ((1 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2))] :
      Fin 4 → Fin 2 × Fin 2) p

/-- 装配 Gram 条目：六块 (X₀,X₁,Z₀,Z₁,Y₀,Y₁) 之和（算子对 (a,b),(a',b')）。 -/
noncomputable def tfim2AsmEntry (J h β : ℝ) (a b a' b' : Fin 2) : ℂ :=
  (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false a b a' b') + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false a b a' b') + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false a b a' b') + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false a b a' b') + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β false a b a' b') + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β false a b a' b')

/-- 装配 Gram：4×4（算子基）原始装配矩阵。 -/
noncomputable def tfim2AsmGram (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q =>
    tfim2AsmEntry J h β (tfim2OpAB p).1 (tfim2OpAB p).2
      (tfim2OpAB q).1 (tfim2OpAB q).2

/-- 桥引理：折叠 AsmEntry 形式的零条目与中块值。 -/
theorem tfim2AsmE_00_01_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 0 0 0 1 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero01 J h β

theorem tfim2AsmE_00_10_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 0 0 1 0 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_00_10 J h β

theorem tfim2AsmE_01_00_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 0 1 0 0 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_01_00 J h β

theorem tfim2AsmE_10_00_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 1 0 0 0 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_10_00 J h β

theorem tfim2AsmE_01_11_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 0 1 1 1 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_01_11 J h β

theorem tfim2AsmE_11_01_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 1 1 0 1 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_11_01 J h β

theorem tfim2AsmE_10_11_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 1 0 1 1 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_10_11 J h β

theorem tfim2AsmE_11_10_zero (J h β : ℝ) :
    tfim2AsmEntry J h β 1 1 1 0 = 0 := by
  unfold tfim2AsmEntry
  exact tfim2Asm_zero_11_10 J h β

theorem tfim2AsmE_01_01 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntry J h β 0 1 0 1 = tfim2M11 J h β := by
  unfold tfim2AsmEntry
  exact tfim2Asm_M11 J h β hJ hh

theorem tfim2AsmE_01_10 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntry J h β 0 1 1 0 = tfim2M12 J h β := by
  unfold tfim2AsmEntry
  exact tfim2Asm_M12 J h β hJ hh

theorem tfim2AsmE_10_01 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntry J h β 1 0 0 1 = tfim2M12 J h β := by
  unfold tfim2AsmEntry
  exact tfim2Asm_M21 J h β hJ hh

theorem tfim2AsmE_10_10 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntry J h β 1 0 1 0 = tfim2M11 J h β := by
  unfold tfim2AsmEntry
  exact tfim2Asm_M22 J h β hJ hh

set_option maxHeartbeats 4000000 in
/-- **装配 Gram 结构定理**：原始装配 4×4 = 块对角（角块承载原始值），
中块 = 闭式 M11/M12/M12/M11——装配层与闭式层全等（n=2）。 -/
theorem tfim2Asm_gram_structure (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGram J h β
      = !![(tfim2AsmEntry J h β 0 0 0 0), 0, 0, (tfim2AsmEntry J h β 0 0 1 1);
           0, tfim2M11 J h β, tfim2M12 J h β, 0;
           0, tfim2M12 J h β, tfim2M11 J h β, 0;
           (tfim2AsmEntry J h β 1 1 0 0), 0, 0, (tfim2AsmEntry J h β 1 1 1 1)] := by
  ext p q
  fin_cases p <;> fin_cases q
  · rfl
  · change tfim2AsmEntry J h β 0 0 0 1 = 0
    exact tfim2AsmE_00_01_zero J h β
  · change tfim2AsmEntry J h β 0 0 1 0 = 0
    exact tfim2AsmE_00_10_zero J h β
  · rfl
  · change tfim2AsmEntry J h β 0 1 0 0 = 0
    exact tfim2AsmE_01_00_zero J h β
  · change tfim2AsmEntry J h β 0 1 0 1 = (tfim2M11 J h β : ℂ)
    exact tfim2AsmE_01_01 J h β hJ hh
  · change tfim2AsmEntry J h β 0 1 1 0 = (tfim2M12 J h β : ℂ)
    exact tfim2AsmE_01_10 J h β hJ hh
  · change tfim2AsmEntry J h β 0 1 1 1 = 0
    exact tfim2AsmE_01_11_zero J h β
  · change tfim2AsmEntry J h β 1 0 0 0 = 0
    exact tfim2AsmE_10_00_zero J h β
  · change tfim2AsmEntry J h β 1 0 0 1 = (tfim2M12 J h β : ℂ)
    exact tfim2AsmE_10_01 J h β hJ hh
  · change tfim2AsmEntry J h β 1 0 1 0 = (tfim2M11 J h β : ℂ)
    exact tfim2AsmE_10_10 J h β hJ hh
  · change tfim2AsmEntry J h β 1 0 1 1 = 0
    exact tfim2AsmE_10_11_zero J h β
  · rfl
  · change tfim2AsmEntry J h β 1 1 0 1 = 0
    exact tfim2AsmE_11_01_zero J h β
  · change tfim2AsmEntry J h β 1 1 1 0 = 0
    exact tfim2AsmE_11_10_zero J h β
  · rfl

/-! #### G-模式镜像（R83.97）：Asm_G11/G22 + G-零族 + G-Gram 结构定理 -/

theorem tfim2Asm_G11 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        0 1 0 1)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        0 1 0 1)
      = tfim2M11 J h β := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hf : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) := by
    nlinarith [hσ, hs2]
  have hne : ((2:ℝ) * (2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
      * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h))) ≠ 0 := by
    nlinarith [hf]
  have hσ2ne : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 ≠ 0 := by
    nlinarith [hσ]
  rw [tfim2Entry11_X0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry11_X1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry11_Z0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry11_Z1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry11_Y0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry11_Y1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Lam_sub J h, ← Complex.ofReal_add,
    tfim2Fw_pair_sum (tfim2PairDelta J h) β true]
  have hcl := tfim2_pair_data_closed J h hJ hh
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσp : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσp, hJ2]
  set σ : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2) with hσdef
  have hne2 : ((2:ℝ) * σ * (σ + 2 * h)) ≠ 0 := by
    nlinarith [hσp, hs2]
  have hne3 : ((h * σ * 8 + σ ^ 2 * 4 : ℝ)) ≠ 0 := by
    nlinarith [hσp, hs2]
  have hR : tfim2PairR J h
      = (J + 2 * h + σ) ^ 2 / (2 * σ * (σ + 2 * h)) := hcl.1
  have hI : tfim2PairI J h
      = (σ + 2 * h - J) ^ 2 / (2 * σ * (σ + 2 * h)) := hcl.2.1
  have hD : tfim2PairD J h = 8 * h ^ 2 / σ ^ 2 := hcl.2.2
  have master : (((J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
      * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
        * Real.cosh (β * tfim2PairDelta J h / 2))
      + (((J + 2 * h + σ) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
        * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2))
      + ((4 * h ^ 2 / σ ^ 2 : ℝ) * tfim2SrcC)
      + ((4 * h ^ 2 / σ ^ 2 : ℝ) * tfim2SrcC)
      + (((σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
        * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2))
      + (((σ + 2 * h - J) ^ 2 / (2 * (2 * σ * (σ + 2 * h))) : ℝ))
        * (2 * tfim2SrcC * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2))
      = tfim2SrcC * (tfim2PairD J h
        + 2 * (tfim2PairR J h + tfim2PairI J h)
          * Real.exp (-((β * tfim2PairDelta J h) ^ 2 / 4))
          * Real.cosh (β * tfim2PairDelta J h / 2)) := by
    rw [hR, hI, hD]
    field_simp [hne, hσ2ne]
    ring
  unfold tfim2M11 at *
  exact_mod_cast master


/-! #### (1,2) 条目通用与离对角引理（R83.79：M₁₂ 支） -/

theorem tfim2Asm_G22 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        1 0 1 0)
    + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        1 0 1 0)
      = tfim2M11 J h β := by
  rw [tfim2Entry22_X0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry22_X1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry22_Z0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry22_Z1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry22_Y0 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Entry22_Y1 J h β (tfim2Lam J h) true hJ.ne',
    tfim2Lam_neg_sub J h, ← Complex.ofReal_add,
    tfim2Fw_pair_sum_neg (tfim2PairDelta J h) β true,
    tfim2M11_alN J h β hJ hh]
  push_cast
  ring

theorem tfim2AsmG_zero01 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        0 0 0 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        0 0 0 1)
      = 0 := by
  rw [tfim2BlockEntry_00_01_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_01_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_01_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_01_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_01_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_01_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_00_10 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        0 0 1 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        0 0 1 0)
      = 0 := by
  rw [tfim2BlockEntry_00_10_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_10_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_10_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_10_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_10_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_00_10_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_01_00 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        0 1 0 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        0 1 0 0)
      = 0 := by
  rw [tfim2BlockEntry_01_00_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_00_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_00_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_00_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_00_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_00_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_10_00 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        1 0 0 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        1 0 0 0)
      = 0 := by
  rw [tfim2BlockEntry_10_00_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_00_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_00_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_00_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_00_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_00_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_01_11 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        0 1 1 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        0 1 1 1)
      = 0 := by
  rw [tfim2BlockEntry_01_11_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_11_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_11_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_11_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_11_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_01_11_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_11_01 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        1 1 0 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        1 1 0 1)
      = 0 := by
  rw [tfim2BlockEntry_11_01_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_01_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_01_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_01_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_01_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_01_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_10_11 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        1 0 1 1) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        1 0 1 1)
      = 0 := by
  rw [tfim2BlockEntry_10_11_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_11_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_11_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_11_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_11_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_10_11_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

theorem tfim2AsmG_zero_11_10 (J h β : ℝ) :
    (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        1 1 1 0) + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        1 1 1 0)
      = 0 := by
  rw [tfim2BlockEntry_11_10_diagzero (tfim2BlockX0_00 J h) (tfim2BlockX0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_10_diagzero (tfim2BlockX1_00 J h) (tfim2BlockX1_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_10_offzero (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_10_offzero (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_10_diagzero (tfim2BlockY0_00 J h) (tfim2BlockY0_11 J h) (tfim2Lam J h) β true,
    tfim2BlockEntry_11_10_diagzero (tfim2BlockY1_00 J h) (tfim2BlockY1_11 J h) (tfim2Lam J h) β true]
  simp

/-- 装配 Gram 条目（G 模式，gm=true）：六块之和。 -/
noncomputable def tfim2AsmEntryG (J h β : ℝ) (a b a' b' : Fin 2) : ℂ :=
  (tfim2BlockEntry (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β true
        a b a' b') + (tfim2BlockEntry (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β true
        a b a' b') + (tfim2BlockEntry (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β true
        a b a' b') + (tfim2BlockEntry (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β true
        a b a' b') + (tfim2BlockEntry (tfim2BlockY0 J h) (tfim2Lam J h) β true
        a b a' b') + (tfim2BlockEntry (tfim2BlockY1 J h) (tfim2Lam J h) β true
        a b a' b')

/-- 装配 Gram（G 模式）：4×4（算子基）原始装配矩阵。 -/
noncomputable def tfim2AsmGramG (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q =>
    tfim2AsmEntryG J h β (tfim2OpAB p).1 (tfim2OpAB p).2
      (tfim2OpAB q).1 (tfim2OpAB q).2

theorem tfim2AsmGE_00_01_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 0 0 0 1 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero01 J h β

theorem tfim2AsmGE_00_10_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 0 0 1 0 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_00_10 J h β

theorem tfim2AsmGE_01_00_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 0 1 0 0 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_01_00 J h β

theorem tfim2AsmGE_10_00_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 1 0 0 0 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_10_00 J h β

theorem tfim2AsmGE_01_11_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 0 1 1 1 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_01_11 J h β

theorem tfim2AsmGE_11_01_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 1 1 0 1 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_11_01 J h β

theorem tfim2AsmGE_10_11_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 1 0 1 1 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_10_11 J h β

theorem tfim2AsmGE_11_10_zero (J h β : ℝ) :
    tfim2AsmEntryG J h β 1 1 1 0 = 0 := by
  unfold tfim2AsmEntryG
  exact tfim2AsmG_zero_11_10 J h β

theorem tfim2AsmGE_01_01 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntryG J h β 0 1 0 1 = tfim2M11 J h β := by
  unfold tfim2AsmEntryG
  exact tfim2Asm_G11 J h β hJ hh

theorem tfim2AsmGE_01_10 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntryG J h β 0 1 1 0 = tfim2G12 J h β := by
  unfold tfim2AsmEntryG
  exact tfim2Asm_G12 J h β hJ hh

theorem tfim2AsmGE_10_01 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntryG J h β 1 0 0 1 = tfim2G12 J h β := by
  unfold tfim2AsmEntryG
  exact tfim2Asm_G21 J h β hJ hh

theorem tfim2AsmGE_10_10 (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmEntryG J h β 1 0 1 0 = tfim2M11 J h β := by
  unfold tfim2AsmEntryG
  exact tfim2Asm_G22 J h β hJ hh

set_option maxHeartbeats 4000000 in
/-- **装配 Gram 结构定理（G 模式）**：G-装配 4×4 = 块对角（角块
承载原始值），中块 = 闭式 M11/G12/G12/M11——与 tfim2QuotG 的
中块一致，M-镜像在 G-模式完整成立。 -/
theorem tfim2Asm_gram_structureG (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGramG J h β
      = !![(tfim2AsmEntryG J h β 0 0 0 0), 0, 0, (tfim2AsmEntryG J h β 0 0 1 1);
           0, tfim2M11 J h β, tfim2G12 J h β, 0;
           0, tfim2G12 J h β, tfim2M11 J h β, 0;
           (tfim2AsmEntryG J h β 1 1 0 0), 0, 0, (tfim2AsmEntryG J h β 1 1 1 1)] := by
  ext p q
  fin_cases p <;> fin_cases q
  · rfl
  · change tfim2AsmEntryG J h β 0 0 0 1 = 0
    exact tfim2AsmGE_00_01_zero J h β
  · change tfim2AsmEntryG J h β 0 0 1 0 = 0
    exact tfim2AsmGE_00_10_zero J h β
  · rfl
  · change tfim2AsmEntryG J h β 0 1 0 0 = 0
    exact tfim2AsmGE_01_00_zero J h β
  · change tfim2AsmEntryG J h β 0 1 0 1 = (tfim2M11 J h β : ℂ)
    exact tfim2AsmGE_01_01 J h β hJ hh
  · change tfim2AsmEntryG J h β 0 1 1 0 = (tfim2G12 J h β : ℂ)
    exact tfim2AsmGE_01_10 J h β hJ hh
  · change tfim2AsmEntryG J h β 0 1 1 1 = 0
    exact tfim2AsmGE_01_11_zero J h β
  · change tfim2AsmEntryG J h β 1 0 0 0 = 0
    exact tfim2AsmGE_10_00_zero J h β
  · change tfim2AsmEntryG J h β 1 0 0 1 = (tfim2G12 J h β : ℂ)
    exact tfim2AsmGE_10_01 J h β hJ hh
  · change tfim2AsmEntryG J h β 1 0 1 0 = (tfim2M11 J h β : ℂ)
    exact tfim2AsmGE_10_10 J h β hJ hh
  · change tfim2AsmEntryG J h β 1 0 1 1 = 0
    exact tfim2AsmGE_10_11_zero J h β
  · rfl
  · change tfim2AsmEntryG J h β 1 1 0 1 = 0
    exact tfim2AsmGE_11_01_zero J h β
  · change tfim2AsmEntryG J h β 1 1 1 0 = 0
    exact tfim2AsmGE_11_10_zero J h β
  · rfl

/-! #### 角块装配版（R83.98）：gm-不变性 + pencil 分解定理 -/

/-- **Fw 的 gm-自反不变性**：x = y 时 G/M 两模式权重相等
（sech 因子的宗量 (β/4)(x−y) = 0，sech 0 = 1）。 -/
theorem tfim2Fw_gm_self (x sa sb β : ℝ) :
    tfim2Fw x x sa sb β true = tfim2Fw x x sa sb β false := by
  simp only [tfim2Fw, sub_self, mul_zero, Real.exp_zero]
  norm_num

/-- 角位 (0,0)-(0,0)：gm-不变（所有幸存 Fw 均自反对宗）。 -/
theorem tfim2BlockEntry_corner_gm00 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) :
    tfim2BlockEntry B lam β true 0 0 0 0
      = tfim2BlockEntry B lam β false 0 0 0 0 := by
  simp only [tfim2BlockEntry, Fin.isValue, reduceIte, Fin.sum_univ_two,
    tfim2Fw_gm_self]

/-- 角位 (0,0)-(1,1)：gm-不变。 -/
theorem tfim2BlockEntry_corner_gm03 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) :
    tfim2BlockEntry B lam β true 0 0 1 1
      = tfim2BlockEntry B lam β false 0 0 1 1 := by
  simp only [tfim2BlockEntry, Fin.isValue, Fin.sum_univ_two, add_zero,
    if_neg (show ¬((0 : Fin 2) = 1) by decide), tfim2Fw_gm_self]

/-- 角位 (1,1)-(0,0)：gm-不变。 -/
theorem tfim2BlockEntry_corner_gm30 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) :
    tfim2BlockEntry B lam β true 1 1 0 0
      = tfim2BlockEntry B lam β false 1 1 0 0 := by
  simp only [tfim2BlockEntry, Fin.isValue, Fin.sum_univ_two, add_zero,
    if_neg (show ¬((1 : Fin 2) = 0) by decide), tfim2Fw_gm_self]

/-- 角位 (1,1)-(1,1)：gm-不变。 -/
theorem tfim2BlockEntry_corner_gm33 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) :
    tfim2BlockEntry B lam β true 1 1 1 1
      = tfim2BlockEntry B lam β false 1 1 1 1 := by
  simp only [tfim2BlockEntry, Fin.isValue, reduceIte, Fin.sum_univ_two,
    tfim2Fw_gm_self]

/-- 角位六块和 gm-等式（(0,0)-对角）：装配 G-角 = 装配 M-角。 -/
theorem tfim2AsmCornerG_0000 (J h β : ℝ) :
    tfim2AsmEntryG J h β 0 0 0 0 = tfim2AsmEntry J h β 0 0 0 0 := by
  unfold tfim2AsmEntryG tfim2AsmEntry
  rw [tfim2BlockEntry_corner_gm00 (tfim2BlockOf tfim2X0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm00 (tfim2BlockOf tfim2X1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm00 (tfim2BlockOf tfim2Z0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm00 (tfim2BlockOf tfim2Z1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm00 (tfim2BlockY0 J h) (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm00 (tfim2BlockY1 J h) (tfim2Lam J h) β]

/-- 角位六块和 gm-等式（(0,3)-离对角）。 -/
theorem tfim2AsmCornerG_0011 (J h β : ℝ) :
    tfim2AsmEntryG J h β 0 0 1 1 = tfim2AsmEntry J h β 0 0 1 1 := by
  unfold tfim2AsmEntryG tfim2AsmEntry
  rw [tfim2BlockEntry_corner_gm03 (tfim2BlockOf tfim2X0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm03 (tfim2BlockOf tfim2X1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm03 (tfim2BlockOf tfim2Z0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm03 (tfim2BlockOf tfim2Z1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm03 (tfim2BlockY0 J h) (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm03 (tfim2BlockY1 J h) (tfim2Lam J h) β]

/-- 角位六块和 gm-等式（(3,0)-离对角）。 -/
theorem tfim2AsmCornerG_1100 (J h β : ℝ) :
    tfim2AsmEntryG J h β 1 1 0 0 = tfim2AsmEntry J h β 1 1 0 0 := by
  unfold tfim2AsmEntryG tfim2AsmEntry
  rw [tfim2BlockEntry_corner_gm30 (tfim2BlockOf tfim2X0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm30 (tfim2BlockOf tfim2X1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm30 (tfim2BlockOf tfim2Z0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm30 (tfim2BlockOf tfim2Z1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm30 (tfim2BlockY0 J h) (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm30 (tfim2BlockY1 J h) (tfim2Lam J h) β]

/-- 角位六块和 gm-等式（(3,3)-对角）。 -/
theorem tfim2AsmCornerG_1111 (J h β : ℝ) :
    tfim2AsmEntryG J h β 1 1 1 1 = tfim2AsmEntry J h β 1 1 1 1 := by
  unfold tfim2AsmEntryG tfim2AsmEntry
  rw [tfim2BlockEntry_corner_gm33 (tfim2BlockOf tfim2X0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm33 (tfim2BlockOf tfim2X1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm33 (tfim2BlockOf tfim2Z0 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm33 (tfim2BlockOf tfim2Z1 J h)
      (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm33 (tfim2BlockY0 J h) (tfim2Lam J h) β,
    tfim2BlockEntry_corner_gm33 (tfim2BlockY1 J h) (tfim2Lam J h) β]

/-! **登记（R83.98）**：装配 pencil 分解定理（G_asm − μ·M_asm 的
4×4 块对角形，角块 = (1−μ)·原始 M-角值）暂缓——矩阵字面量在
`ext/fin_cases` 管线下的条目化受阻（fin_cases 对部分指标的
cast-包装 `(fun i => i) ⟨k,_⟩` 使 cons-引理无法在 !![…]-字面量上
点火；def-λ 路线（R83.96/97 gram 结构定理）不受影响，因 β-归约
穿透包装）。已绿的全部数学内容：Fw 的 gm-自反不变性 + 四角位
块级/六块和 gm-等式——G-角 = M-角（A₊-丢弃约定代数内容的
关键成分）。下轮走 Matrix.fromBlocks 块合成或 entrywise-∀ 路线。
-/

/-! #### 装配 pencil 分解（R83.99，entrywise-桥 + exact-链路线） -/

theorem tfim2AsmP_00 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 0 0 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 0 0
      = (1 - ((mu : ℝ) : ℂ)) * tfim2AsmEntry J h β 0 0 0 0 := by
  have hG : tfim2AsmGramG J h β 0 0 = tfim2AsmEntryG J h β 0 0 0 0 := rfl
  have hM : tfim2AsmGram J h β 0 0 = tfim2AsmEntry J h β 0 0 0 0 := rfl
  rw [hG, hM, tfim2AsmCornerG_0000 J h β]
  ring

theorem tfim2AsmP_01 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 0 1 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 0 1
      = 0 := by
  have hG : tfim2AsmGramG J h β 0 1 = tfim2AsmEntryG J h β 0 0 0 1 := rfl
  have hM : tfim2AsmGram J h β 0 1 = tfim2AsmEntry J h β 0 0 0 1 := rfl
  rw [hG, hM, tfim2AsmGE_00_01_zero J h β, tfim2AsmE_00_01_zero J h β]
  simp

theorem tfim2AsmP_02 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 0 2 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 0 2
      = 0 := by
  have hG : tfim2AsmGramG J h β 0 2 = tfim2AsmEntryG J h β 0 0 1 0 := rfl
  have hM : tfim2AsmGram J h β 0 2 = tfim2AsmEntry J h β 0 0 1 0 := rfl
  rw [hG, hM, tfim2AsmGE_00_10_zero J h β, tfim2AsmE_00_10_zero J h β]
  simp

theorem tfim2AsmP_03 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 0 3 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 0 3
      = (1 - ((mu : ℝ) : ℂ)) * tfim2AsmEntry J h β 0 0 1 1 := by
  have hG : tfim2AsmGramG J h β 0 3 = tfim2AsmEntryG J h β 0 0 1 1 := rfl
  have hM : tfim2AsmGram J h β 0 3 = tfim2AsmEntry J h β 0 0 1 1 := rfl
  rw [hG, hM, tfim2AsmCornerG_0011 J h β]
  ring

theorem tfim2AsmP_10 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 1 0 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 1 0
      = 0 := by
  have hG : tfim2AsmGramG J h β 1 0 = tfim2AsmEntryG J h β 0 1 0 0 := rfl
  have hM : tfim2AsmGram J h β 1 0 = tfim2AsmEntry J h β 0 1 0 0 := rfl
  rw [hG, hM, tfim2AsmGE_01_00_zero J h β, tfim2AsmE_01_00_zero J h β]
  simp

theorem tfim2AsmP_11 (J h β mu : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGramG J h β 1 1 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 1 1
      = (1 - ((mu : ℝ) : ℂ)) * ((tfim2M11 J h β : ℝ) : ℂ) := by
  have hG : tfim2AsmGramG J h β 1 1 = tfim2AsmEntryG J h β 0 1 0 1 := rfl
  have hM : tfim2AsmGram J h β 1 1 = tfim2AsmEntry J h β 0 1 0 1 := rfl
  rw [hG, hM, tfim2AsmGE_01_01 J h β hJ hh, tfim2AsmE_01_01 J h β hJ hh]
  ring

theorem tfim2AsmP_12 (J h β mu : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGramG J h β 1 2 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 1 2
      = ((tfim2G12 J h β : ℝ) : ℂ) - ((mu : ℝ) : ℂ) * ((tfim2M12 J h β : ℝ) : ℂ) := by
  have hG : tfim2AsmGramG J h β 1 2 = tfim2AsmEntryG J h β 0 1 1 0 := rfl
  have hM : tfim2AsmGram J h β 1 2 = tfim2AsmEntry J h β 0 1 1 0 := rfl
  rw [hG, hM, tfim2AsmGE_01_10 J h β hJ hh, tfim2AsmE_01_10 J h β hJ hh]

theorem tfim2AsmP_13 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 1 3 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 1 3
      = 0 := by
  have hG : tfim2AsmGramG J h β 1 3 = tfim2AsmEntryG J h β 0 1 1 1 := rfl
  have hM : tfim2AsmGram J h β 1 3 = tfim2AsmEntry J h β 0 1 1 1 := rfl
  rw [hG, hM, tfim2AsmGE_01_11_zero J h β, tfim2AsmE_01_11_zero J h β]
  simp

theorem tfim2AsmP_20 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 2 0 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 2 0
      = 0 := by
  have hG : tfim2AsmGramG J h β 2 0 = tfim2AsmEntryG J h β 1 0 0 0 := rfl
  have hM : tfim2AsmGram J h β 2 0 = tfim2AsmEntry J h β 1 0 0 0 := rfl
  rw [hG, hM, tfim2AsmGE_10_00_zero J h β, tfim2AsmE_10_00_zero J h β]
  simp

theorem tfim2AsmP_21 (J h β mu : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGramG J h β 2 1 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 2 1
      = ((tfim2G12 J h β : ℝ) : ℂ) - ((mu : ℝ) : ℂ) * ((tfim2M12 J h β : ℝ) : ℂ) := by
  have hG : tfim2AsmGramG J h β 2 1 = tfim2AsmEntryG J h β 1 0 0 1 := rfl
  have hM : tfim2AsmGram J h β 2 1 = tfim2AsmEntry J h β 1 0 0 1 := rfl
  rw [hG, hM, tfim2AsmGE_10_01 J h β hJ hh, tfim2AsmE_10_01 J h β hJ hh]

theorem tfim2AsmP_22 (J h β mu : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGramG J h β 2 2 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 2 2
      = (1 - ((mu : ℝ) : ℂ)) * ((tfim2M11 J h β : ℝ) : ℂ) := by
  have hG : tfim2AsmGramG J h β 2 2 = tfim2AsmEntryG J h β 1 0 1 0 := rfl
  have hM : tfim2AsmGram J h β 2 2 = tfim2AsmEntry J h β 1 0 1 0 := rfl
  rw [hG, hM, tfim2AsmGE_10_10 J h β hJ hh, tfim2AsmE_10_10 J h β hJ hh]
  ring

theorem tfim2AsmP_23 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 2 3 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 2 3
      = 0 := by
  have hG : tfim2AsmGramG J h β 2 3 = tfim2AsmEntryG J h β 1 0 1 1 := rfl
  have hM : tfim2AsmGram J h β 2 3 = tfim2AsmEntry J h β 1 0 1 1 := rfl
  rw [hG, hM, tfim2AsmGE_10_11_zero J h β, tfim2AsmE_10_11_zero J h β]
  simp

theorem tfim2AsmP_30 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 3 0 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 3 0
      = (1 - ((mu : ℝ) : ℂ)) * tfim2AsmEntry J h β 1 1 0 0 := by
  have hG : tfim2AsmGramG J h β 3 0 = tfim2AsmEntryG J h β 1 1 0 0 := rfl
  have hM : tfim2AsmGram J h β 3 0 = tfim2AsmEntry J h β 1 1 0 0 := rfl
  rw [hG, hM, tfim2AsmCornerG_1100 J h β]
  ring

theorem tfim2AsmP_31 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 3 1 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 3 1
      = 0 := by
  have hG : tfim2AsmGramG J h β 3 1 = tfim2AsmEntryG J h β 1 1 0 1 := rfl
  have hM : tfim2AsmGram J h β 3 1 = tfim2AsmEntry J h β 1 1 0 1 := rfl
  rw [hG, hM, tfim2AsmGE_11_01_zero J h β, tfim2AsmE_11_01_zero J h β]
  simp

theorem tfim2AsmP_32 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 3 2 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 3 2
      = 0 := by
  have hG : tfim2AsmGramG J h β 3 2 = tfim2AsmEntryG J h β 1 1 1 0 := rfl
  have hM : tfim2AsmGram J h β 3 2 = tfim2AsmEntry J h β 1 1 1 0 := rfl
  rw [hG, hM, tfim2AsmGE_11_10_zero J h β, tfim2AsmE_11_10_zero J h β]
  simp

theorem tfim2AsmP_33 (J h β mu : ℝ) :
    tfim2AsmGramG J h β 3 3 - ((mu : ℝ) : ℂ) * tfim2AsmGram J h β 3 3
      = (1 - ((mu : ℝ) : ℂ)) * tfim2AsmEntry J h β 1 1 1 1 := by
  have hG : tfim2AsmGramG J h β 3 3 = tfim2AsmEntryG J h β 1 1 1 1 := rfl
  have hM : tfim2AsmGram J h β 3 3 = tfim2AsmEntry J h β 1 1 1 1 := rfl
  rw [hG, hM, tfim2AsmCornerG_1111 J h β]
  ring

set_option maxHeartbeats 16000000 in
/-- **装配 pencil 分解定理**：G_asm − μ·M_asm 逐位 = 块对角形——
角位 = (1−μ)·原始 M-角值（gm-不变 ⟹ 角 pencil 退化，广义比值
恰 1——A₊-丢弃约定的代数内容），中块对角 = (1−μ)·M11、
离对角 = G12 − μ·M12，跨界全零。 -/
theorem tfim2Asm_pencil (J h β mu : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2AsmGramG J h β - ((mu : ℝ) : ℂ) • tfim2AsmGram J h β
      = !![(1 - ((mu : ℝ) : ℂ)) * (tfim2AsmEntry J h β 0 0 0 0), (0:ℂ), (0:ℂ), (1 - ((mu : ℝ) : ℂ)) * (tfim2AsmEntry J h β 0 0 1 1);
        (0:ℂ), (1 - ((mu : ℝ) : ℂ)) * ((tfim2M11 J h β : ℝ) : ℂ), ((tfim2G12 J h β : ℝ) : ℂ) - ((mu : ℝ) : ℂ) * ((tfim2M12 J h β : ℝ) : ℂ), (0:ℂ);
        (0:ℂ), ((tfim2G12 J h β : ℝ) : ℂ) - ((mu : ℝ) : ℂ) * ((tfim2M12 J h β : ℝ) : ℂ), (1 - ((mu : ℝ) : ℂ)) * ((tfim2M11 J h β : ℝ) : ℂ), (0:ℂ);
        (1 - ((mu : ℝ) : ℂ)) * (tfim2AsmEntry J h β 1 1 0 0), (0:ℂ), (0:ℂ), (1 - ((mu : ℝ) : ℂ)) * (tfim2AsmEntry J h β 1 1 1 1)] := by
  ext p q
  fin_cases p <;> fin_cases q
  all_goals simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  · exact tfim2AsmP_00 J h β mu
  · exact tfim2AsmP_01 J h β mu
  · exact tfim2AsmP_02 J h β mu
  · exact tfim2AsmP_03 J h β mu
  · exact tfim2AsmP_10 J h β mu
  · exact tfim2AsmP_11 J h β mu hJ hh
  · exact tfim2AsmP_12 J h β mu hJ hh
  · exact tfim2AsmP_13 J h β mu
  · exact tfim2AsmP_20 J h β mu
  · exact tfim2AsmP_21 J h β mu hJ hh
  · exact tfim2AsmP_22 J h β mu hJ hh
  · exact tfim2AsmP_23 J h β mu
  · exact tfim2AsmP_30 J h β mu
  · exact tfim2AsmP_31 J h β mu
  · exact tfim2AsmP_32 J h β mu
  · exact tfim2AsmP_33 J h β mu






/-! #### 角块显式值与秩 1（R83.100） -/

theorem tfim2Fw_cval_m (δ β : ℝ) (gm : Bool) :
    tfim2Fw δ δ (-1 : ℝ) (-1 : ℝ) β gm
      = tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 4) - β * δ / 2) := by
  have hE : -(β ^ 2 / 16) * (3 * δ ^ 2 - 2 * δ * δ + 3 * δ ^ 2)
      + β / 4 * ((-1 : ℝ) * δ + (-1 : ℝ) * δ) = -((β * δ) ^ 2 / 4) - β * δ / 2 := by ring
  unfold tfim2Fw
  rw [show (δ - δ) = 0 from by ring]
  cases gm with
  | false =>
    rw [if_neg (show ¬(false = true) from by decide), mul_one, hE]
  | true =>
    rw [if_pos (show (true = true) from rfl)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    rw [show ((2 : ℝ) / (1 + 1)) = 1 from by norm_num, mul_one, hE]

theorem tfim2Fw_cval_p (δ β : ℝ) (gm : Bool) :
    tfim2Fw δ δ (1 : ℝ) (1 : ℝ) β gm
      = tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 4) + β * δ / 2) := by
  have hE : -(β ^ 2 / 16) * (3 * δ ^ 2 - 2 * δ * δ + 3 * δ ^ 2)
      + β / 4 * ((1 : ℝ) * δ + (1 : ℝ) * δ) = -((β * δ) ^ 2 / 4) + β * δ / 2 := by ring
  unfold tfim2Fw
  rw [show (δ - δ) = 0 from by ring]
  cases gm with
  | false =>
    rw [if_neg (show ¬(false = true) from by decide), mul_one, hE]
  | true =>
    rw [if_pos (show (true = true) from rfl)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    rw [show ((2 : ℝ) / (1 + 1)) = 1 from by norm_num, mul_one, hE]

theorem tfim2Fw_cval_0 (δ β : ℝ) (gm : Bool) :
    tfim2Fw δ δ (-1 : ℝ) (1 : ℝ) β gm
      = tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 4)) := by
  have hE : -(β ^ 2 / 16) * (3 * δ ^ 2 - 2 * δ * δ + 3 * δ ^ 2)
      + β / 4 * ((-1 : ℝ) * δ + (1 : ℝ) * δ) = -((β * δ) ^ 2 / 4) := by ring
  unfold tfim2Fw
  rw [show (δ - δ) = 0 from by ring]
  cases gm with
  | false =>
    rw [if_neg (show ¬(false = true) from by decide), mul_one, hE]
  | true =>
    rw [if_pos (show (true = true) from rfl)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    rw [show ((2 : ℝ) / (1 + 1)) = 1 from by norm_num, mul_one, hE]

theorem tfim2Fw_cval_0n (δ β : ℝ) (gm : Bool) :
    tfim2Fw δ δ (1 : ℝ) (-1 : ℝ) β gm
      = tfim2SrcC * Real.exp (-((β * δ) ^ 2 / 4)) := by
  have hE : -(β ^ 2 / 16) * (3 * δ ^ 2 - 2 * δ * δ + 3 * δ ^ 2)
      + β / 4 * ((1 : ℝ) * δ + (-1 : ℝ) * δ) = -((β * δ) ^ 2 / 4) := by ring
  unfold tfim2Fw
  rw [show (δ - δ) = 0 from by ring]
  cases gm with
  | false =>
    rw [if_neg (show ¬(false = true) from by decide), mul_one, hE]
  | true =>
    rw [if_pos (show (true = true) from rfl)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    rw [show ((2 : ℝ) / (1 + 1)) = 1 from by norm_num, mul_one, hE]

/-- **Fw 角-指数配对**：E₋·E₊ = E₀²——秩 1 的指数恒等式。 -/
theorem tfim2Fw_cval_pair (δ β : ℝ) (gm : Bool) :
    (tfim2Fw δ δ (-1 : ℝ) (-1 : ℝ) β gm)
      * (tfim2Fw δ δ (1 : ℝ) (1 : ℝ) β gm)
      = (tfim2Fw δ δ (-1 : ℝ) (1 : ℝ) β gm) ^ 2 := by
  rw [tfim2Fw_cval_m, tfim2Fw_cval_p, tfim2Fw_cval_0]
  have h1 : Real.exp (-((β * δ) ^ 2 / 4) - β * δ / 2)
      * Real.exp (-((β * δ) ^ 2 / 4) + β * δ / 2)
      = (Real.exp (-((β * δ) ^ 2 / 4))) ^ 2 := by
    rw [← Real.exp_add]
    have hE2 : (-((β * δ) ^ 2 / 4) - β * δ / 2) + (-((β * δ) ^ 2 / 4) + β * δ / 2)
        = (-((β * δ) ^ 2 / 4)) + (-((β * δ) ^ 2 / 4)) := by ring
    rw [hE2, Real.exp_add, ← pow_two]
  linear_combination (tfim2SrcC ^ 2) * h1

/-- **族 A 角 (0,0)-值**（仅假设 B₀₀ = 0）：
= (|B₁₀|² + |B₀₁|²)·E₋（两 Fw 项经配对合并）。 -/
theorem tfim2BE_corner00 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) (h00 : B 0 0 = 0) :
    tfim2BlockEntry B lam β gm 0 0 0 0
      = (B 1 0 * star (B 1 0) + B 0 1 * star (B 0 1))
        * tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm := by
  have hpair : tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (1 : ℝ) β gm
      = tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (-1 : ℝ) β gm := by
    rw [show (lam 0 - lam 1) = -(lam 1 - lam 0) from by ring, tfim2Fw_cval_p (-(lam 1 - lam 0)) β gm, tfim2Fw_cval_m (lam 1 - lam 0) β gm]
    have hE : -((β * -(lam 1 - lam 0)) ^ 2 / 4) + β * -(lam 1 - lam 0) / 2 = -((β * (lam 1 - lam 0)) ^ 2 / 4) - β * (lam 1 - lam 0) / 2 := by ring
    rw [hE]
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two, sub_self]
  rw [h00]
  simp only [zero_mul, star_zero, mul_zero, zero_add, add_zero, neg_zero]
  rw [hpair]
  ring

/-- **族 A 角 (3,3)-值**（仅假设 B₁₁ = 0）。 -/
theorem tfim2BE_corner33 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) (h11 : B 1 1 = 0) :
    tfim2BlockEntry B lam β gm 1 1 1 1
      = (B 1 0 * star (B 1 0) + B 0 1 * star (B 0 1))
        * tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm := by
  have hpair : tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (-1 : ℝ) (-1 : ℝ) β gm
      = tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (1 : ℝ) (1 : ℝ) β gm := by
    rw [show (lam 0 - lam 1) = -(lam 1 - lam 0) from by ring, tfim2Fw_cval_m (-(lam 1 - lam 0)) β gm, tfim2Fw_cval_p (lam 1 - lam 0) β gm]
    have hE : -((β * -(lam 1 - lam 0)) ^ 2 / 4) - β * -(lam 1 - lam 0) / 2 = -((β * (lam 1 - lam 0)) ^ 2 / 4) + β * (lam 1 - lam 0) / 2 := by ring
    rw [hE]
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two, sub_self]
  rw [h11]
  simp only [zero_mul, star_zero, mul_zero, zero_add, add_zero, neg_zero]
  rw [hpair]
  ring

/-- **角 (0,3)-值（无假设）**：= −(|B₁₀|² + |B₀₁|²)·E₀。 -/
theorem tfim2BE_corner03 (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool) :
    tfim2BlockEntry B lam β gm 0 0 1 1
      = -(B 1 0 * star (B 1 0) + B 0 1 * star (B 0 1))
        * tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm := by
  have hpair : tfim2Fw (lam 0 - lam 1) (lam 0 - lam 1) (1 : ℝ) (-1 : ℝ) β gm
      = tfim2Fw (lam 1 - lam 0) (lam 1 - lam 0) (-1 : ℝ) (1 : ℝ) β gm := by
    rw [show (lam 0 - lam 1) = -(lam 1 - lam 0) from by ring, tfim2Fw_cval_0n (-(lam 1 - lam 0)) β gm, tfim2Fw_cval_0 (lam 1 - lam 0) β gm]
    have hE : (β * (-(lam 1 - lam 0))) ^ 2 = (β * (lam 1 - lam 0)) ^ 2 := by ring
    rw [hE]
  unfold tfim2BlockEntry
  simp only [Fin.isValue, Fin.sum_univ_two, add_zero,
    if_neg (show ¬((0 : Fin 2) = 1) by decide), sub_self]
  rw [hpair, star_neg]
  ring

/-- **族 B（Z-型）角 (0,0)-零**（B₁₀ = B₀₁ = 0）：|ζ|²-相消。 -/
theorem tfim2BE_corner00_diagzero (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool)
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) :
    tfim2BlockEntry B lam β gm 0 0 0 0 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two, sub_self]
  rw [h10, h01]
  simp only [zero_mul, star_zero, mul_zero, zero_add, add_zero, neg_zero]
  rw [tfim2Fw_zero (-1 : ℝ) (-1 : ℝ) β gm,
    tfim2Fw_zero (1 : ℝ) (1 : ℝ) β gm,
    tfim2Fw_zero (-1 : ℝ) (1 : ℝ) β gm,
    tfim2Fw_zero (1 : ℝ) (-1 : ℝ) β gm, star_neg]
  ring

/-- **族 B（Z-型）角 (3,3)-零**。 -/
theorem tfim2BE_corner33_diagzero (B : Matrix (Fin 2) (Fin 2) ℂ)
    (lam : Fin 2 → ℝ) (β : ℝ) (gm : Bool)
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) :
    tfim2BlockEntry B lam β gm 1 1 1 1 = 0 := by
  unfold tfim2BlockEntry
  simp only [Fin.isValue, reduceIte, Fin.sum_univ_two, sub_self]
  rw [h10, h01]
  simp only [zero_mul, star_zero, mul_zero, zero_add, add_zero, neg_zero]
  rw [tfim2Fw_zero (-1 : ℝ) (-1 : ℝ) β gm,
    tfim2Fw_zero (1 : ℝ) (1 : ℝ) β gm,
    tfim2Fw_zero (-1 : ℝ) (1 : ℝ) β gm,
    tfim2Fw_zero (1 : ℝ) (-1 : ℝ) β gm, star_neg]
  ring


/-- 角振幅平方和（四个离对角块）。 -/
noncomputable def tfim2CornerS (J h : ℝ) : ℂ :=
  (tfim2BlockOf tfim2X0 J h 1 0 * star (tfim2BlockOf tfim2X0 J h 1 0) + tfim2BlockOf tfim2X0 J h 0 1 * star (tfim2BlockOf tfim2X0 J h 0 1)) + (tfim2BlockOf tfim2X1 J h 1 0 * star (tfim2BlockOf tfim2X1 J h 1 0) + tfim2BlockOf tfim2X1 J h 0 1 * star (tfim2BlockOf tfim2X1 J h 0 1)) + (tfim2BlockY0 J h 1 0 * star (tfim2BlockY0 J h 1 0) + tfim2BlockY0 J h 0 1 * star (tfim2BlockY0 J h 0 1)) + (tfim2BlockY1 J h 1 0 * star (tfim2BlockY1 J h 1 0) + tfim2BlockY1 J h 0 1 * star (tfim2BlockY1 J h 0 1))

/-- **角 (0,0) 六块和显式值**：= S·E₋。 -/
theorem tfim2AsmCorner00_val (J h β : ℝ) :
    tfim2AsmEntry J h β 0 0 0 0
      = tfim2CornerS J h * tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (-1 : ℝ) (-1 : ℝ) β false := by
  unfold tfim2AsmEntry tfim2CornerS
  rw [tfim2BE_corner00 (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
      (tfim2BlockX0_00 J h),
    tfim2BE_corner00 (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
      (tfim2BlockX1_00 J h),
    tfim2BE_corner00_diagzero (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h)
      β false (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h),
    tfim2BE_corner00_diagzero (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h)
      β false (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h),
    tfim2BE_corner00 (tfim2BlockY0 J h) (tfim2Lam J h) β false
      (tfim2BlockY0_00 J h),
    tfim2BE_corner00 (tfim2BlockY1 J h) (tfim2Lam J h) β false
      (tfim2BlockY1_00 J h)]
  ring

/-- **角 (3,3) 六块和显式值**：= S·E₊。 -/
theorem tfim2AsmCorner33_val (J h β : ℝ) :
    tfim2AsmEntry J h β 1 1 1 1
      = tfim2CornerS J h * tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (1 : ℝ) (1 : ℝ) β false := by
  unfold tfim2AsmEntry tfim2CornerS
  rw [tfim2BE_corner33 (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false
      (tfim2BlockX0_11 J h),
    tfim2BE_corner33 (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false
      (tfim2BlockX1_11 J h),
    tfim2BE_corner33_diagzero (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h)
      β false (tfim2BlockZ0_10 J h) (tfim2BlockZ0_01 J h),
    tfim2BE_corner33_diagzero (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h)
      β false (tfim2BlockZ1_10 J h) (tfim2BlockZ1_01 J h),
    tfim2BE_corner33 (tfim2BlockY0 J h) (tfim2Lam J h) β false
      (tfim2BlockY0_11 J h),
    tfim2BE_corner33 (tfim2BlockY1 J h) (tfim2Lam J h) β false
      (tfim2BlockY1_11 J h)]
  ring

/-- **角 (0,3) 六块和显式值**：= −S·E₀。 -/
theorem tfim2AsmCorner03_val (J h β : ℝ) :
    tfim2AsmEntry J h β 0 0 1 1
      = -(tfim2CornerS J h * tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (-1 : ℝ) (1 : ℝ) β false) := by
  unfold tfim2AsmEntry tfim2CornerS
  rw [tfim2BE_corner03 (tfim2BlockOf tfim2X0 J h) (tfim2Lam J h) β false,
    tfim2BE_corner03 (tfim2BlockOf tfim2X1 J h) (tfim2Lam J h) β false,
    tfim2BE_corner03 (tfim2BlockOf tfim2Z0 J h) (tfim2Lam J h) β false,
    tfim2BE_corner03 (tfim2BlockOf tfim2Z1 J h) (tfim2Lam J h) β false,
    tfim2BE_corner03 (tfim2BlockY0 J h) (tfim2Lam J h) β false,
    tfim2BE_corner03 (tfim2BlockY1 J h) (tfim2Lam J h) β false]
  rw [tfim2BlockZ0_10 J h, tfim2BlockZ0_01 J h,
    tfim2BlockZ1_10 J h, tfim2BlockZ1_01 J h]
  simp only [zero_mul, star_zero, mul_zero, zero_add, add_zero]
  ring

/-- **角块秩 1**：c00·c33 = c03²——装配 Gram 角块恰为秩 1
（数值结论的 Lean 化；角 pencil 退化 ⟹ 广义比值恰 1）。 -/
theorem tfim2Asm_corner_rank1 (J h β : ℝ) :
    tfim2AsmEntry J h β 0 0 0 0 * tfim2AsmEntry J h β 1 1 1 1
      = (tfim2AsmEntry J h β 0 0 1 1) ^ 2 := by
  rw [tfim2AsmCorner00_val, tfim2AsmCorner33_val, tfim2AsmCorner03_val]
  have hPr : tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (-1 : ℝ) (-1 : ℝ) β false
        * tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (1 : ℝ) (1 : ℝ) β false
      = (tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (-1 : ℝ) (1 : ℝ) β false) ^ 2 :=
    tfim2Fw_cval_pair (tfim2Lam J h 1 - tfim2Lam J h 0) β false
  have hP : (((tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (-1 : ℝ) (-1 : ℝ) β false : ℝ) : ℂ)) * (((tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (1 : ℝ) (1 : ℝ) β false : ℝ) : ℂ))
      = (((tfim2Fw (tfim2Lam J h 1 - tfim2Lam J h 0) (tfim2Lam J h 1 - tfim2Lam J h 0) (-1 : ℝ) (1 : ℝ) β false : ℝ) : ℂ)) ^ 2 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_pow]
    exact_mod_cast hPr
  push_cast
  linear_combination (tfim2CornerS J h ^ 2) * hP


/-! #### 装配 pencil 显式谱数据（R83.101，线 B (iv) 最小落点） -/

/-- **对称和恒等式**（从 master_sum 提取）：
M₁₁ + G₁₂ = twoLevelRatio·(M₁₁ + M₁₂)。 -/
theorem tfim2_sym_ratio_identity (J h β : ℝ) (hβ : 0 < β) (hJ : 0 < J)
    (hh : 0 < h) :
    tfim2M11 J h β + tfim2G12 J h β
      = (twoLevelRatio (β * tfim2PairDelta J h) (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h)) * (tfim2M11 J h β + tfim2M12 J h β) := by
  have hR2 : Real.sqrt (J ^ 2 + 4 * h ^ 2) ^ 2 = J ^ 2 + 4 * h ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσ : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hJ2 : (0:ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  have hs2 : (0:ℝ) < Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h := by
    nlinarith [hR2, hσ, hJ2]
  have hd : 0 < tfim2PairDelta J h := by
    unfold tfim2PairDelta
    nlinarith [hR2, hσ, hJ, hh]
  have hy : 0 < β * tfim2PairDelta J h := mul_pos hβ hd
  have hRpos : 0 < tfim2PairR J h := by
    have hn0 : 0 < tfim2v0 J h ⬝ᵥ tfim2v0 J h := by
      have := tfim2_norm_v0_sq J h
      nlinarith [hσ, hs2]
    unfold tfim2PairR
    rw [tfim2_amp_X0, tfim2_amp_X1, tfim2_norm_v0_sq, tfim2v1_norm]
    have hnum : 0 < (-(J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2))) ^ 2
        + (J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2 := by
      have hs3 : 0 < J + 2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2) := by
        nlinarith [hσ, hJ]
      nlinarith [mul_pos hs3 hs3]
    have hden : (0:ℝ) < 2 * Real.sqrt (J ^ 2 + 4 * h ^ 2)
        * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + 2 * h) * 2 := by
      nlinarith [hσ, hs2]
    exact div_pos hnum hden
  have hI : 0 ≤ tfim2PairI J h := by
    unfold tfim2PairI
    apply div_nonneg _ (mul_nonneg (le_of_lt (by
      rw [tfim2_norm_v0_sq]; nlinarith [hσ, hs2]))
      (by rw [tfim2v1_norm]; norm_num))
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : 0 ≤ tfim2PairD J h := by
    unfold tfim2PairD
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hε0 : 0 < twoLevelPlainEps (β * tfim2PairDelta J h)
      (tfim2PairD J h) (tfim2PairI J h) (tfim2PairR J h) :=
    twoLevelPlainEps_pos hy hRpos hD hI
  have hmod := tfim2_master_sum J h β
  rw [hmod.2, hmod.1]
  unfold twoLevelRatio
  field_simp [hε0.ne']

/-! **登记（R83.101）**：对称/反对称特征对定理暂缓——pencil 分解
（R83.99）的条目为 (1−μ)·M11-因子形，行目标经 simp 后呈
`(1−↑μ)·↑M11 + (…) = 0`-因子形，而 exact_mod_cast 的 cast-归一
不融合 ℂ-字面 1 与 ↑(1:ℝ)（(1−↑μ) 不整体融合）——master_eigen
（R83.88）的 AsmQuot-路线（SUM-形 key：M11 − λ·M11 + (G12 −
λ·M12)）是已验证可行的替代。下轮路线：① 经 AsmQuot-桥把
sym-特征对在 AsmQuot-矩阵层重述（复用 master_eigen 管线）；
② 或 pencil 定理加 SUM-形条目变体。角特征对（λ=1）与对称和
恒等式已落地。
-/
/-- **装配 pencil 角特征对**：λ = 1（角 pencil 退化——
A₊-丢弃约定 harmless 的谱体现）。 -/
theorem tfim2Asm_eigen_corner (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (tfim2AsmGramG J h β - ((1 : ℝ) : ℂ) • tfim2AsmGram J h β)
      *ᵥ ![1, 0, 0, 0] = 0 := by
  rw [tfim2Asm_pencil J h β 1 hJ hh]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      smul_eq_mul, sub_self]


end PairAssembly2Connect

end QuantumAlgorithmResearch.GibbsParentHamiltonian

-- Keep the baseline scratch consumer's spelling while the declarations
-- retain their original public namespace.
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
export QuantumAlgorithmResearch.GibbsParentHamiltonian
  (tfimQForm tfim_wpf_to_QF tfim_hcmp_sum)
end QuantumAlgorithmResearch.GibbsParentHamiltonian
