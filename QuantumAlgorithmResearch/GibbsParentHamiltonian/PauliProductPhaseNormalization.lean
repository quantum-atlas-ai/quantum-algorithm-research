module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidenceNodup
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization

@[expose] public section

/-!
# Phase-preserving normalization of ordered physical Pauli words

Every ordered word is a unit complex phase times a word with distinct sites.
The normalized support is contained in the original support and its length
cannot increase. This is a matrix identity, with no Hermiticity assumption.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

theorem localPauliMatrix_commute_of_ne_site (p q : Fin n × Fin 3)
    (h : p.1 ≠ q.1) : Commute (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q) := by
  have hn : ¬ pauliLetterAnticommutes p q := fun h' => h h'.1
  have hc := localPauliMatrix_conjugate_localPauliMatrix p q
  rw [if_neg hn] at hc
  have hm := congrArg (fun A => A * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hc
  change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q =
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p
  simpa only [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.mul_one] using hm

private theorem localPauli_XY (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.mul_smul, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul]

private theorem localPauli_YX (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i = -Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.smul_mul, Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X,
    mul_neg, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul]
  simp

private theorem localPauli_YZ (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.smul_mul, Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliZ_self_mul, mul_one]

private theorem localPauli_ZY (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i = -Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.mul_smul, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X,
    neg_mul, Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliZ_self_mul, mul_one]
  simp

private theorem localPauli_XZ (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i = -Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, smul_smul]
  simp

private theorem localPauli_ZX (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, smul_smul]
  simp

/-- Multiplication at one site leaves either no letter or exactly one letter. -/
theorem localPauliMatrix_mul_same_site_phase (i : Fin n) (a b : Fin 3) :
    ∃ (z : ℂ) (c : Option (Fin 3)), ‖z‖ = 1 ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, a) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, b) =
        z • pauliProduct (c.toList.map fun γ => (i, γ)) := by
  fin_cases a <;> fin_cases b
  · exact ⟨1, none, by simp, by simp [pauliProduct, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul]⟩
  · exact ⟨Complex.I, some 2, by simp, by simpa [pauliProduct] using localPauli_XY i⟩
  · exact ⟨-Complex.I, some 1, by simp, by simpa [pauliProduct] using localPauli_XZ i⟩
  · exact ⟨-Complex.I, some 2, by simp, by simpa [pauliProduct] using localPauli_YX i⟩
  · exact ⟨1, none, by simp, by simp [pauliProduct, Qatlib.Concepts.GibbsSource.SourceForms.localPauliY_self_mul]⟩
  · exact ⟨Complex.I, some 0, by simp, by simpa [pauliProduct] using localPauli_YZ i⟩
  · exact ⟨Complex.I, some 1, by simp, by simpa [pauliProduct] using localPauli_ZX i⟩
  · exact ⟨-Complex.I, some 0, by simp, by simpa [pauliProduct] using localPauli_ZY i⟩
  · exact ⟨1, none, by simp, by simp [pauliProduct, Qatlib.Concepts.GibbsSource.SourceForms.localPauliZ_self_mul]⟩


/-- Inserting a letter into a site-distinct word preserves a unit phase and
never adds any site other than the inserted one. -/
theorem pauliProduct_insert_phase_normalization (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) (hL : (L.map Prod.fst).Nodup) :
    ∃ (z : ℂ) (R : List (Fin n × Fin 3)), ‖z‖ = 1 ∧
      (R.map Prod.fst).Nodup ∧ R.length ≤ L.length + 1 ∧
      pauliProductSupport R ⊆ insert p.1 (pauliProductSupport L) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L = z • pauliProduct R := by
  revert hL
  induction L with
  | nil =>
      intro _
      refine ⟨1, [p], by simp, by simp, by simp, ?_, ?_⟩
      · simp [pauliProductSupport]
      · simp [pauliProduct]
  | cons q L ih =>
      intro hL
      have hparts : q.1 ∉ L.map Prod.fst ∧ (L.map Prod.fst).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using hL
      have hq : q.1 ∉ pauliProductSupport L := by
        simpa only [pauliProductSupport, List.mem_toFinset] using hparts.1
      have hs : pauliProductSupport (q :: L) = insert q.1 (pauliProductSupport L) := by
        simp [pauliProductSupport]
      by_cases hpq : p.1 = q.1
      · obtain ⟨z, c, hz, hc⟩ := localPauliMatrix_mul_same_site_phase p.1 p.2 q.2
        have hqeq : (p.1, q.2) = q := by ext <;> simp [hpq]
        rw [hqeq] at hc
        cases c with
        | none =>
            simp only [Option.toList_none, List.map_nil, pauliProduct, List.prod_nil] at hc
            refine ⟨z, L, hz, hparts.2, by simp only [List.length_cons]; omega, ?_, ?_⟩
            · rw [hs]
              exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
            · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) = _
              rw [← Matrix.mul_assoc, hc, Matrix.smul_mul, one_mul]
        | some a =>
            simp only [Option.toList_some, List.map_cons, List.map_nil, pauliProduct,
              List.prod_cons, List.prod_nil, mul_one] at hc
            refine ⟨z, (p.1, a) :: L, hz, ?_, by simp, ?_, ?_⟩
            · simpa only [List.map_cons, List.nodup_cons] using
                And.intro (hpq ▸ hparts.1) hparts.2
            · simp only [pauliProductSupport, List.map_cons, List.toFinset_cons]
              exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
            · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) =
                z • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (p.1, a) * pauliProduct L)
              rw [← Matrix.mul_assoc, hc, Matrix.smul_mul]
      · obtain ⟨z, R, hz, hR, hlen, hsupport, hprod⟩ := ih hparts.2
        have hqR : q.1 ∉ pauliProductSupport R := by
          intro hmem
          rcases Finset.mem_insert.mp (hsupport hmem) with heq | hmemL
          · exact hpq heq.symm
          · exact hq hmemL
        refine ⟨z, q :: R, hz, ?_, by simpa using Nat.succ_le_succ hlen, ?_, ?_⟩
        · have hn : q.1 ∉ R.map Prod.fst := by
            simpa only [pauliProductSupport, List.mem_toFinset] using hqR
          simpa only [List.map_cons, List.nodup_cons] using And.intro hn hR
        · simp only [pauliProductSupport, List.map_cons, List.toFinset_cons] at *
          intro i hi
          rcases Finset.mem_insert.mp hi with heq | hiR
          · subst i
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp (hsupport hiR) with heq | hiL
            · exact Finset.mem_insert.mpr (Or.inl heq)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hiL)
        · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) =
            z • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct R)
          rw [← Matrix.mul_assoc, (localPauliMatrix_commute_of_ne_site p q hpq).eq,
            Matrix.mul_assoc, hprod, Matrix.mul_smul]

/-- Every arbitrary ordered Pauli word has a site-distinct representative up to
unit phase, with no new site and no increase in length. -/
theorem pauliProduct_exists_phase_normalization (L : List (Fin n × Fin 3)) :
    ∃ (z : ℂ) (R : List (Fin n × Fin 3)), ‖z‖ = 1 ∧
      (R.map Prod.fst).Nodup ∧ R.length ≤ L.length ∧
      pauliProductSupport R ⊆ pauliProductSupport L ∧
      pauliProduct L = z • pauliProduct R := by
  induction L with
  | nil => exact ⟨1, [], by simp, by simp, by simp, by rfl, by simp⟩
  | cons p L ih =>
      obtain ⟨z, R, hz, hR, hlen, hsupport, hprod⟩ := ih
      obtain ⟨u, S, hu, hS, hlenS, hsupportS, hprodS⟩ :=
        pauliProduct_insert_phase_normalization p R hR
      refine ⟨z * u, S, by rw [norm_mul, hz, hu, one_mul], hS, ?_, ?_, ?_⟩
      · simpa only [List.length_cons] using hlenS.trans (Nat.add_le_add_right hlen 1)
      · have hs : pauliProductSupport (p :: L) = insert p.1 (pauliProductSupport L) := by
          simp [pauliProductSupport]
        rw [hs]
        exact hsupportS.trans (Finset.insert_subset_insert p.1 hsupport)
      · change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L = _
        rw [hprod, Matrix.mul_smul, hprodS, smul_smul]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
