import QuantumAlgorithmResearch.DenseHistory.PaidLocalY
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-!
The actual open-chain Majoranas in the original X-field / ZZ-bond basis.
Their indices are Fin n x Bool: false is a_j=X_<j Z_j, true is
b_j=X_<j Y_j. These are literal Pauli words on the original n wires,
not fields of an abstract CAR structure. All algebra is obtained from
Frozen's proved physical Pauli-word multiplication and symplectic laws.

The signs are a_j b_j=-i X_j and b_j a_(j+1)=-i Z_j Z_(j+1).
Thus the full original real-coefficient chain is exactly quadratic in
these same physical matrices. No field/gap/nonzero-coupling assumption is
introduced. At n=0 the index type is empty and the existing boundary
observable remains identity; no Fin 0 address is fabricated.

This bounded algebra module does not implement an ODE, a classical
precision producer, a new quantum compilation, or a readout algorithm.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAlgebra

open Matrix


open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev MajoranaIndex (n : ℕ) := Fin n × Bool

/-- A finite, computable Pauli-letter word; its physical matrix is defined below. -/
def word {n : ℕ} (j : Fin n) (b : Bool) : PauliWord n :=
  fun i => if i<j then .X else if i=j then (if b then .Y else .Z) else .I

noncomputable def gamma {n : ℕ} (u : MajoranaIndex n) : Matrix (Reg n) (Reg n) ℂ :=
  pauliWordOp n (word u.1 u.2)

theorem gamma_productMatrix {n : ℕ} (u : MajoranaIndex n) :
    gamma u=productMatrix (fun i => P1 (word u.1 u.2 i)) := pauliWordOp_eq n _

theorem gamma_hermitian {n : ℕ} (u : MajoranaIndex n) : (gamma u).IsHermitian :=
  pauliWordOp_herm n _

theorem gamma_unitary {n : ℕ} (u : MajoranaIndex n) :
    gamma u ∈ Matrix.unitaryGroup (Reg n) ℂ := pauliWordOp_unitary n _

theorem gamma_square {n : ℕ} (u : MajoranaIndex n) : gamma u*gamma u=1 := by
  have hh:=(gamma_unitary u).1
  change (gamma u)ᴴ * gamma u = 1 at hh
  have hherm : (gamma u)ᴴ=gamma u:=gamma_hermitian u
  rw [hherm] at hh
  exact hh

/-- For distinct sites, exactly the earlier endpoint anticommutes locally. -/
theorem siteForm_of_lt {n : ℕ} (j k : Fin n) (a b : Bool) (hjk : j<k) (i : Fin n) :
    siteForm (word j a i) (word k b i)=if i=j then 1 else 0 := by
  by_cases hij : i=j
  · subst i
    cases a <;> simp [word,hjk,siteForm,siteX,siteZ]
  · by_cases hi : i<j
    · have hk : i<k:=lt_trans hi hjk
      simp [word,hi,hk,hij,siteForm,siteX,siteZ]
    · by_cases hk : i<k
      · simp [word,hi,hk,hij,siteForm,siteX,siteZ]
      · by_cases hik : i=k
        · subst i
          cases b <;> simp [word,hi,hij,siteForm,siteX,siteZ]
        · simp [word,hi,hij,hik,siteForm,siteX,siteZ]

theorem siteForm_same_site {n : ℕ} (j : Fin n) (a b : Bool) (hab : a≠b) (i : Fin n) :
    siteForm (word j a i) (word j b i)=if i=j then 1 else 0 := by
  by_cases hij : i=j
  · subst i
    cases a <;> cases b <;> simp_all [word,siteForm,siteX,siteZ]
  · by_cases hi : i<j <;> simp [word,hij,hi,siteForm,siteX,siteZ]

theorem gamma_anticommute_of_lt {n : ℕ} (j k : Fin n) (a b : Bool) (hjk : j<k) :
    gamma (j,a)*gamma (k,b)=-(gamma (k,b)*gamma (j,a)) := by
  have hs : symplecticForm (symplecticX (word j a),symplecticZ (word j a))
      (symplecticX (word k b),symplecticZ (word k b))=1 := by
    rw [symplecticForm_eq_sum_site]
    simp_rw [siteForm_of_lt j k a b hjk]
    simp
  have hh:=pauliWordOp_symplectic n (word j a) (word k b)
  rw [hs] at hh
  simpa only [gamma,zmod2_val_one,pow_one,neg_one_smul] using hh

theorem gamma_anticommute_same_site {n : ℕ} (j : Fin n) (a b : Bool) (hab : a≠b) :
    gamma (j,a)*gamma (j,b)=-(gamma (j,b)*gamma (j,a)) := by
  have hs : symplecticForm (symplecticX (word j a),symplecticZ (word j a))
      (symplecticX (word j b),symplecticZ (word j b))=1 := by
    rw [symplecticForm_eq_sum_site]
    simp_rw [siteForm_same_site j a b hab]
    simp
  have hh:=pauliWordOp_symplectic n (word j a) (word j b)
  rw [hs] at hh
  simpa only [gamma,zmod2_val_one,pow_one,neg_one_smul] using hh

/-- Physical CAR, proved rather than assumed as a model field. -/
theorem gamma_anticommute {n : ℕ} (u v : MajoranaIndex n) (huv : u≠v) :
    gamma u*gamma v=-(gamma v*gamma u) := by
  rcases u with ⟨j,a⟩
  rcases v with ⟨k,b⟩
  rcases lt_trichotomy j k with h | h | h
  · exact gamma_anticommute_of_lt j k a b h
  · subst k
    have hab : a≠b := by intro he; exact huv (Prod.ext rfl he)
    exact gamma_anticommute_same_site j a b hab
  · have hh:=gamma_anticommute_of_lt k j b a h
    simpa only [neg_neg] using (congrArg (fun M => -M) hh).symm

theorem gamma_car {n : ℕ} (u v : MajoranaIndex n) :
    gamma u*gamma v+gamma v*gamma u=
      if u=v then (2:ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) else 0 := by
  by_cases huv : u=v
  · subst v
    rw [if_pos rfl,gamma_square]
    simp only [two_smul]
  · rw [if_neg huv,gamma_anticommute u v huv]
    exact neg_add_cancel _

private theorem onsite_phase {n : ℕ} (j i : Fin n) :
    pauliMulPhase (word j false i) (word j true i)=if i=j then 3 else 0 := by
  by_cases hij : i=j
  · subst i
    simp [word,pauliMulPhase]
  · by_cases hi : i<j <;> simp [word,hij,hi,pauliMulPhase]

private theorem onsite_word {n : ℕ} (j i : Fin n) :
    pauliMul1 (word j false i) (word j true i)=
      FilteredEvolution.PauliChain.singleWord n .X j.val i := by
  by_cases hij : i=j
  · subst i
    simp [word,FilteredEvolution.PauliChain.singleWord,pauliMul1]
  · have hv : i.val≠j.val := fun he => hij (Fin.ext he)
    by_cases hi : i<j <;>
      simp [word,hij,hi,hv,FilteredEvolution.PauliChain.singleWord,pauliMul1]

/-- The sign uses exactly the original P1.Y convention. -/
theorem onsite_pair {n : ℕ} (j : Fin n) :
    gamma (j,false)*gamma (j,true)=
      (-Complex.I) • FilteredEvolution.PauliChain.single n .X j.val := by
  have hs : (∑ i : Fin n,pauliMulPhase (word j false i) (word j true i))=3 := by
    simp_rw [onsite_phase]
    simp
  have hw : (fun i => pauliMul1 (word j false i) (word j true i))=
      FilteredEvolution.PauliChain.singleWord n .X j.val := funext (onsite_word j)
  have hh:=pauliWordOp_mul n (word j false) (word j true)
  rw [hs,hw] at hh
  simpa only [gamma,FilteredEvolution.PauliChain.single,zmod4_val_three,I_pow_three] using hh

private theorem adjacent_phase {n : ℕ} (j k : Fin n) (hnext : k.val=j.val+1) (i : Fin n) :
    pauliMulPhase (word j true i) (word k false i)=if i=j then 3 else 0 := by
  have hjk : j<k := by omega
  by_cases hij : i=j
  · subst i
    simp [word,hjk,pauliMulPhase]
  · by_cases hi : i<j
    · have hk : i<k:=lt_trans hi hjk
      simp [word,hij,hi,hk,pauliMulPhase]
    · simp [word,hij,hi,pauliMulPhase]

private theorem adjacent_word {n : ℕ} (j k : Fin n) (hnext : k.val=j.val+1) (i : Fin n) :
    pauliMul1 (word j true i) (word k false i)=
      FilteredEvolution.PauliChain.bondWord n j.val i := by
  have hjk : j<k := by omega
  by_cases hij : i=j
  · subst i
    simp [word,hjk,FilteredEvolution.PauliChain.bondWord,pauliMul1]
  by_cases hik : i=k
  · subst i
    have hkj : ¬k<j:=not_lt_of_ge (le_of_lt hjk)
    have hne : k≠j:=(ne_of_lt hjk).symm
    simp [word,hkj,hne,hnext,FilteredEvolution.PauliChain.bondWord,pauliMul1]
  have hvj : i.val≠j.val := fun he => hij (Fin.ext he)
  have hvk : i.val≠j.val+1 := by
    intro he
    apply hik
    apply Fin.ext
    omega
  by_cases hi : i<j
  · have hk : i<k:=lt_trans hi hjk
    simp [word,hi,hk,hvj,hvk,FilteredEvolution.PauliChain.bondWord,pauliMul1]
  · have hk : ¬i<k := by omega
    simp [word,hij,hik,hi,hk,hvj,hvk,FilteredEvolution.PauliChain.bondWord,pauliMul1]

theorem adjacent_pair {n : ℕ} (j k : Fin n) (hnext : k.val=j.val+1) :
    gamma (j,true)*gamma (k,false)=
      (-Complex.I) • FilteredEvolution.PauliChain.bond n j.val := by
  have hs : (∑ i : Fin n,pauliMulPhase (word j true i) (word k false i))=3 := by
    simp_rw [adjacent_phase j k hnext]
    simp
  have hw : (fun i => pauliMul1 (word j true i) (word k false i))=
      FilteredEvolution.PauliChain.bondWord n j.val := funext (adjacent_word j k hnext)
  have hh:=pauliWordOp_mul n (word j true) (word k false)
  rw [hs,hw] at hh
  simpa only [gamma,FilteredEvolution.PauliChain.bond,zmod4_val_three,I_pow_three] using hh

theorem field_reconstruction {n : ℕ} (j : Fin n) :
    Complex.I • (gamma (j,false)*gamma (j,true))=
      FilteredEvolution.PauliChain.single n .X j.val := by
  rw [onsite_pair,smul_smul]
  norm_num

theorem bond_reconstruction {n : ℕ} (j k : Fin n) (hnext : k.val=j.val+1) :
    Complex.I • (gamma (j,true)*gamma (k,false))=
      FilteredEvolution.PauliChain.bond n j.val := by
  rw [adjacent_pair j k hnext,smul_smul]
  norm_num

/-- The boundary b_0 is exactly the observable already used by PaidLocalY. -/
theorem boundary_y {n : ℕ} (hn : 0<n) :
    gamma ((⟨0,hn⟩ : Fin n),true)=PaidLocalY.localTarget n := by
  change pauliWordOp n (word (⟨0,hn⟩ : Fin n) true)=
    pauliWordOp n (FilteredEvolution.PauliChain.singleWord n .Y 0)
  apply congrArg (pauliWordOp n)
  funext i
  have hlt : ¬i<(⟨0,hn⟩ : Fin n) := by change ¬i.val < 0; omega
  by_cases hi : i.val=0
  · have he : i=(⟨0,hn⟩ : Fin n):=Fin.ext hi
    subst i
    simp [word,FilteredEvolution.PauliChain.singleWord]
  · have he : i≠(⟨0,hn⟩ : Fin n):=fun h => hi (congrArg Fin.val h)
    simp [word,hlt,he,hi,FilteredEvolution.PauliChain.singleWord]

theorem boundary_zero : PaidLocalY.localTarget 0=(1 : Matrix (Reg 0) (Reg 0) ℂ) :=
  PaidLocalY.localTarget_zero

def bondLeft {n : ℕ} (j : Fin (n-1)) : Fin n := ⟨j.val,by have := j.isLt; omega⟩
def bondRight {n : ℕ} (j : Fin (n-1)) : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩

/-- Exact reconstruction of the original full open-chain Hamiltonian,
including arbitrary real fields, signed couplings, zeros and n=0. -/
theorem full_reconstruction (n : ℕ) (h J : ℕ → ℝ) :
    FilteredEvolution.PauliChain.full n h J=
      (∑ j : Fin n,h j.val • (Complex.I • (gamma (j,false)*gamma (j,true))))+
        ∑ j : Fin (n-1),J j.val •
          (Complex.I • (gamma (bondLeft j,true)*gamma (bondRight j,false))) := by
  have hb (j : Fin (n-1)) :
      Complex.I • (gamma (bondLeft j,true)*gamma (bondRight j,false))=
        FilteredEvolution.PauliChain.bond n j.val := bond_reconstruction _ _ rfl
  simp_rw [field_reconstruction,hb]
  rw [Fin.sum_univ_eq_sum_range (fun j => h j • FilteredEvolution.PauliChain.single n .X j),
    Fin.sum_univ_eq_sum_range (fun j => J j • FilteredEvolution.PauliChain.bond n j)]
  rfl

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAlgebra
