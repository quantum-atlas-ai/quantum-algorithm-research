import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductStateDomination
open QuantumAlgorithmResearch.GibbsParentHamiltonian

-- 求和引理：逐项界 → 总和界（½ 已在权重内）
example {m n : ℕ} (Λ : ℝ) (Wm Wg : Fin m → Fin m → ℝ)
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

-- hcmp 导出：wpf_to_QF + hcmp_sum（W' 传 /2-版）
example {m n : ℕ} {Λ : ℝ}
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
  exact tfim_hcmp_sum Λ (fun a b => Wm a b / 2)
    (fun a b => Wg a b / 2) f hbound
