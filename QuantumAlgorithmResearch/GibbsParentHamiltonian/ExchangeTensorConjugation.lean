import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralFrame
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeTensor
abbrev Reg (m : ℕ) := Fin m→Fin 4
abbrev CellMat := Matrix (Fin 4) (Fin 4) ℂ
noncomputable def tensor {m : ℕ} (M : Fin m→CellMat) : Matrix (Reg m) (Reg m) ℂ :=
  fun x y => ∏ i, M i (x i) (y i)

theorem tensor_mul {m : ℕ} (M N : Fin m→CellMat) :
    tensor M * tensor N = tensor (fun i => M i*N i) := by
  ext x y
  simp only [tensor,Matrix.mul_apply,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => M i (x i) a * N i a (y i))).symm

theorem tensor_star {m : ℕ} (M : Fin m→CellMat) : (tensor M)ᴴ=tensor fun i => (M i)ᴴ := by
  ext x y
  simp [tensor,Matrix.conjTranspose_apply]

theorem tensor_one {m : ℕ} : tensor (m:=m) (fun _ => (1:CellMat)) = 1 := by
  ext x y
  simp only [tensor,Matrix.one_apply,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  have he : (∀ i, x i=y i) ↔ x=y := ⟨funext,congrFun⟩
  simp only [he]

def site {m : ℕ} (j : Fin m) (A : CellMat) : Matrix (Reg m) (Reg m) ℂ :=
  fun x y => if ∀ k, k ≠ j → x k=y k then A (x j) (y j) else 0

theorem tensor_site {m : ℕ} (j : Fin m) (A : CellMat) :    tensor (fun k => if k=j then A else 1)=site j A := by
  classical
  ext x y
  unfold tensor site
  by_cases h : ∀ k, k≠j → x k=y k
  · rw [if_pos h,Finset.prod_eq_single j]
    · simp
    · intro k _ hk; simp only [if_neg hk,Matrix.one_apply,if_pos (h k hk)]
    · simp
  · rw [if_neg h]
    obtain ⟨k,hk'⟩ := not_forall.mp h
    obtain ⟨hkj,hk⟩ := Classical.not_imp.mp hk'
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hkj,hk]

theorem tensor_unitary {m : ℕ} (U : CellMat) (hU : Uᴴ*U=1) :
    (tensor (m:=m) (fun _ => U))ᴴ * tensor (fun _ => U)=1 := by
  rw [tensor_star,tensor_mul]
  simpa [hU] using (tensor_one (m:=m))

/-- Full tensor basis conjugation of one local proposal, with every
spectator retained. Matrix identity, independently of energy degeneracies. -/
theorem tensor_unitary_site {m : ℕ} (U : CellMat) (hU : Uᴴ*U=1) (j : Fin m) (A : CellMat) :
    (tensor (fun _ => U))ᴴ * site j A * tensor (fun _ => U) = site j (Uᴴ*A*U) := by
  rw [←tensor_site,←tensor_site,tensor_star,tensor_mul,tensor_mul]
  congr 1
  funext k
  by_cases h:k=j <;> simp [h,hU]
#print axioms tensor_unitary_site
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeTensor
