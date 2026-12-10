import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaLinear
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang

/-!
The row generator of the actual X-prefix Z/Y Majoranas.  K is the sum of
the oriented onsite and nearest-neighbour edge matrices of the original
open-chain Hamiltonian.  Its four entry formulas expose precisely the
two possible neighbours of each row, with finite site indices and ordinary
Nat successor guards.  There is no wrap at either boundary and no Fin 0
address is constructed.

The commutator identity is derived from the already proved physical CAR
and full-H reconstruction.  It supplies no caller closure law and does
not substitute a different prefix-Z Jordan--Wigner representation.  Its
transpose is the coefficient convention needed by a later ODE consumer;
this module does not prove that ODE, an exponential, an integral, resource
bounds, or a gap certificate.  These are ordinary CAR consequences, not
a new simulation principle.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGenerator

open BoundaryMajoranaAlgebra
open Matrix hiding single
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- The real-linear physical derivative as a function of H, for fixed gamma_u. -/
def commutatorLinear {n : ℕ} (u : MajoranaIndex n) :
    Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] Matrix (Reg n) (Reg n) ℂ where
  toFun H := Complex.I • pfComm H (gamma u)
  map_add' H G := by
    simp only [pfComm,Matrix.add_mul,Matrix.mul_add,smul_sub,smul_add]
    abel
  map_smul' c H := by
    simp only [pfComm,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    exact smul_comm Complex.I c _

/-- [AB,C]=A{B,C}-{A,C}B, instantiated with the physical CAR.
It remains valid when a=b; the two terms then cancel. -/
theorem pair_commutator {n : ℕ} (a b u : MajoranaIndex n) :
    pfComm (gamma a*gamma b) (gamma u)=
      (if b=u then (2:ℂ) • gamma a else 0)-
        (if a=u then (2:ℂ) • gamma b else 0) := by
  calc
    _ = gamma a*(gamma b*gamma u+gamma u*gamma b)-
        (gamma a*gamma u+gamma u*gamma a)*gamma b := by
      unfold pfComm
      noncomm_ring
    _ = _ := by
      rw [gamma_car,gamma_car]
      by_cases hb : b=u <;> by_cases ha : a=u <;>
        simp [hb,ha]

/-- Multiplication by the two factors i reverses the bare quadratic
commutator sign, retaining +2 on the first endpoint's outgoing row. -/
theorem quadratic_action {n : ℕ} (a b u : MajoranaIndex n) :
    commutatorLinear u (Complex.I • (gamma a*gamma b))=
      (if a=u then (2:ℝ) • gamma b else 0)-
        (if b=u then (2:ℝ) • gamma a else 0) := by
  change Complex.I • pfComm (Complex.I • (gamma a*gamma b)) (gamma u)=_
  have hs : pfComm (Complex.I • (gamma a*gamma b)) (gamma u)=
      Complex.I • pfComm (gamma a*gamma b) (gamma u) := by
    simp only [pfComm,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  rw [hs,smul_smul,show Complex.I*Complex.I=(-1:ℂ) by norm_num,
    neg_one_smul,pair_commutator]
  by_cases ha : a=u <;> by_cases hb : b=u <;>
    simp [ha,hb,two_smul]

/-- An oriented physical quadratic edge c*i*gamma_a*gamma_b has
row a -> +2c b and row b -> -2c a. -/
def edgeCoefficient {n : ℕ} (c : ℝ) (a b u v : MajoranaIndex n) : ℝ :=
  (if a=u ∧ b=v then 2*c else 0)-(if b=u ∧ a=v then 2*c else 0)

/-- The actual real row generator.  Both sums range over genuine finite
onsite/bond indices of the original n-site open chain. -/
def K (n : ℕ) (h J : ℕ → ℝ) (u v : MajoranaIndex n) : ℝ :=
  (∑ j : Fin n,edgeCoefficient (h j.val) (j,false) (j,true) u v)+
    ∑ j : Fin (n-1),edgeCoefficient (J j.val) (bondLeft j,true) (bondRight j,false) u v

theorem edge_action {n : ℕ} (c : ℝ) (a b u : MajoranaIndex n) :
    (∑ v : MajoranaIndex n,edgeCoefficient c a b u v • gamma v)=
      c • commutatorLinear u (Complex.I • (gamma a*gamma b)) := by
  rw [quadratic_action]
  by_cases ha : a=u <;> by_cases hb : b=u <;>
    simp [edgeCoefficient,ha,hb,ite_smul,smul_smul,mul_comm]

theorem row_action_eq_edges (n : ℕ) (h J : ℕ → ℝ) (u : MajoranaIndex n) :
    (∑ v : MajoranaIndex n,K n h J u v • gamma v)=
      (∑ j : Fin n,h j.val • commutatorLinear u (Complex.I • (gamma (j,false)*gamma (j,true))))+
        ∑ j : Fin (n-1),J j.val • commutatorLinear u
          (Complex.I • (gamma (bondLeft j,true)*gamma (bondRight j,false))) := by
  calc
    _ = (∑ v : MajoranaIndex n,∑ j : Fin n,
          edgeCoefficient (h j.val) (j,false) (j,true) u v • gamma v)+
        ∑ v : MajoranaIndex n,∑ j : Fin (n-1),
          edgeCoefficient (J j.val) (bondLeft j,true) (bondRight j,false) u v • gamma v := by
      simp only [K,add_smul,Finset.sum_smul,Finset.sum_add_distrib]
    _ = (∑ j : Fin n,∑ v : MajoranaIndex n,
          edgeCoefficient (h j.val) (j,false) (j,true) u v • gamma v)+
        ∑ j : Fin (n-1),∑ v : MajoranaIndex n,
          edgeCoefficient (J j.val) (bondLeft j,true) (bondRight j,false) u v • gamma v := by
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by simp_rw [edge_action]

/-- Actual i[H_full,gamma_u] closure, not a model field or supplied law. -/
theorem full_commutator (n : ℕ) (h J : ℕ → ℝ) (u : MajoranaIndex n) :
    Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J) (gamma u)=
      ∑ v : MajoranaIndex n,K n h J u v • gamma v := by
  change commutatorLinear u (FilteredEvolution.PauliChain.full n h J)=_
  rw [full_reconstruction]
  simp only [map_add,map_sum,map_smul]
  exact (row_action_eq_edges n h J u).symm

/-- The same statement in the complex-scalar convention of observable. -/
theorem full_commutator_observable (n : ℕ) (h J : ℕ → ℝ) (u : MajoranaIndex n) :
    Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J) (gamma u)=
      BoundaryMajoranaLinear.observable (fun v => K n h J u v) := by
  rw [full_commutator]
  simp only [BoundaryMajoranaLinear.observable,Complex.coe_smul]

private theorem field_incidence_sum {n : ℕ} (h : ℕ → ℝ) (j k : Fin n) :
    (∑ i : Fin n,if i=j ∧ i=k then 2*h i.val else 0)=
      if j=k then 2*h j.val else 0 := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · exact fun hj => (hj (Finset.mem_univ j)).elim

/-- This finite incidence proof constructs a bond index only in the genuine
successor branch. The missing left/right boundary bond contributes zero. -/
private theorem bond_incidence_sum {n : ℕ} (J : ℕ → ℝ) (j k : Fin n) :
    (∑ i : Fin (n-1),if bondLeft i=j ∧ bondRight i=k then 2*J i.val else 0)=
      if j.val+1=k.val then 2*J j.val else 0 := by
  by_cases hnext : j.val+1=k.val
  · let i : Fin (n-1):=⟨j.val,by have hk:=k.isLt; omega⟩
    have hl : bondLeft i=j:=Fin.ext rfl
    have hr : bondRight i=k:=Fin.ext hnext
    rw [if_pos hnext,Finset.sum_eq_single i]
    · simp [hl,hr,i]
    · intro l _ hli
      have hn : bondLeft l≠j := by
        intro he
        apply hli
        apply Fin.ext
        change l.val=j.val
        exact congrArg (fun x : Fin n => x.val) he
      simp [hn]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  · rw [if_neg hnext]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    rintro ⟨hl,hr⟩
    apply hnext
    have hvL:=congrArg Fin.val hl
    have hvR:=congrArg Fin.val hr
    change i.val=j.val at hvL
    change i.val+1=k.val at hvR
    omega

private theorem bond_incidence_sum_rev {n : ℕ} (J : ℕ → ℝ) (j k : Fin n) :
    (∑ i : Fin (n-1),if bondRight i=j ∧ bondLeft i=k then 2*J i.val else 0)=
      if k.val+1=j.val then 2*J k.val else 0 := by
  simpa only [and_comm] using bond_incidence_sum J k j

theorem K_aa (n : ℕ) (h J : ℕ → ℝ) (j k : Fin n) :
    K n h J (j,false) (k,false)=0 := by
  simp [K,edgeCoefficient,Prod.mk.injEq]

theorem K_bb (n : ℕ) (h J : ℕ → ℝ) (j k : Fin n) :
    K n h J (j,true) (k,true)=0 := by
  simp [K,edgeCoefficient,Prod.mk.injEq]

/-- a_j -> +2h_j b_j - 2J_(j-1) b_(j-1), with the predecessor
guard expressed using the only valid candidate k : Fin n. -/
theorem K_ab (n : ℕ) (h J : ℕ → ℝ) (j k : Fin n) :
    K n h J (j,false) (k,true)=
      (if j=k then 2*h j.val else 0)-
        (if k.val+1=j.val then 2*J k.val else 0) := by
  simp [K,edgeCoefficient,Prod.mk.injEq,Finset.sum_neg_distrib,
    field_incidence_sum,bond_incidence_sum_rev,sub_eq_add_neg]

/-- b_j -> -2h_j a_j + 2J_j a_(j+1); the successor equation
cannot hold when j is the last actual physical site. -/
theorem K_ba (n : ℕ) (h J : ℕ → ℝ) (j k : Fin n) :
    K n h J (j,true) (k,false)=
      -(if j=k then 2*h j.val else 0)+
        (if j.val+1=k.val then 2*J j.val else 0) := by
  simp [K,edgeCoefficient,Prod.mk.injEq,Finset.sum_neg_distrib,
    field_incidence_sum,bond_incidence_sum]

/-- At n=0 there are no Majorana rows. This does not identify the original
zero-spin boundary observable I with the empty linear combination zero. -/
theorem zero_qubits_no_row (u : MajoranaIndex 0) : False := Fin.elim0 u.1

end

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGenerator
