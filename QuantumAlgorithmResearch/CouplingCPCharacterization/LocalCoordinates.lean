import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalWord
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Exact local amplitudes and arbitrary physical placements

`Coeff` represents Q[sqrt(2),i]. Sparse lists are proof computations, not
implementation resources; their soundness is with respect to actual gates.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

structure Coeff where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

def cz : Coeff := ⟨0, 0, 0, 0⟩
def co : Coeff := ⟨1, 0, 0, 0⟩
def ca (x y : Coeff) : Coeff := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def cn (x : Coeff) : Coeff := ⟨-x.a, -x.b, -x.c, -x.d⟩
def half (x : Coeff) : Coeff := ⟨x.a / 2, x.b / 2, x.c / 2, x.d / 2⟩
def hscale (x : Coeff) : Coeff := ⟨x.b, x.a / 2, x.d, x.c / 2⟩
def tscale (x : Coeff) : Coeff := ⟨x.b - x.d, (x.a - x.c) / 2, x.b + x.d, (x.a + x.c) / 2⟩
def dscale (x : Coeff) : Coeff := ⟨x.b + x.d, (x.a + x.c) / 2, x.d - x.b, (x.c - x.a) / 2⟩

noncomputable def cv (x : Coeff) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * (Real.sqrt 2 : ℂ) +
    ((x.c : ℂ) + (x.d : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I

noncomputable def zeta : ℂ := (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I

theorem cv_zero : cv cz = 0 := by norm_num [cv, cz]
theorem cv_one : cv co = 1 := by norm_num [cv, co]
theorem cv_add (x y : Coeff) : cv (ca x y) = cv x + cv y := by simp [cv, ca]; ring
theorem cv_neg (x : Coeff) : cv (cn x) = -cv x := by simp [cv, cn]; ring
theorem cv_half (x : Coeff) : cv (half x) = cv x / 2 := by simp [cv, half]; ring
theorem cv_hscale (x : Coeff) : cv (hscale x) = (Real.sqrt 2 : ℂ) / 2 * cv x := by
  simp [cv, hscale]
  ring_nf
  norm_num [sqrt2_sq]
  ring
theorem cv_tscale (x : Coeff) : cv (tscale x) = zeta * cv x := by
  simp [cv, tscale, zeta]
  ring_nf
  norm_num [sqrt2_sq]
  ring
theorem cv_dscale (x : Coeff) : cv (dscale x) = star zeta * cv x := by
  simp [cv, dscale, zeta]
  ring_nf
  norm_num [sqrt2_sq, Complex.I_sq]
  ring

/-- Overwrite only the nine actual local positions; every other bit is a spectator. -/
noncomputable def embed {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N) (z : Reg 9) : Reg N :=
  Function.extend wire z outside

theorem embed_on {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (z : Reg 9) (i : Fin 9) : embed wire outside z (wire i) = z i :=
  hinj.extend_apply _ _ i

theorem embed_off {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N) (z : Reg 9)
    (w : Fin N) (hw : w ∉ Set.range wire) : embed wire outside z w = outside w := by
  apply Function.extend_apply'
  exact hw

theorem embed_update {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (z : Reg 9) (i : Fin 9) (b : Bool) :
    embed wire outside (Function.update z i b) = Function.update (embed wire outside z) (wire i) b := by
  funext w
  by_cases hw : w ∈ Set.range wire
  · obtain ⟨j, rfl⟩ := hw
    rw [embed_on wire hinj]
    by_cases hji : j = i
    · subst j
      simp
    · have hh : wire j ≠ wire i := fun h => hji (hinj h)
      rw [Function.update_of_ne hji, Function.update_of_ne hh, embed_on wire hinj]
  · have hh : w ≠ wire i := fun h => hw ⟨i, h.symm⟩
    rw [embed_off wire outside _ w hw, Function.update_of_ne hh, embed_off wire outside _ w hw]

abbrev Sparse := List (Reg 9 × Coeff)

noncomputable def sv {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (v : Sparse) : Qatlib.Foundations.PureStateMath.QState I :=
  (v.map (fun p => cv p.2 • ket p.1)).sum

private def sameReg (x y : Reg 9) : Bool := decide (List.ofFn x = List.ofFn y)
private theorem sameReg_true (x y : Reg 9) : sameReg x y = true ↔ x = y := by
  simp only [sameReg, decide_eq_true_eq]
  exact List.ofFn_injective.eq_iff

def insert (p : Reg 9 × Coeff) : Sparse → Sparse
  | [] => if p.2 = cz then [] else [p]
  | q :: qs => if sameReg p.1 q.1 then
      let c := ca p.2 q.2
      if c = cz then qs else (q.1, c) :: qs
    else q :: insert p qs

def collect (v : Sparse) : Sparse := v.foldr insert []

theorem sv_cons {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (p : Reg 9 × Coeff) (v : Sparse) :
    sv ket (p :: v) = cv p.2 • ket p.1 + sv ket v := rfl
theorem sv_nil {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) : sv ket [] = 0 := rfl
theorem sv_append {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (v w : Sparse) :
    sv ket (v ++ w) = sv ket v + sv ket w := by simp [sv, List.map_append, List.sum_append]

theorem sv_insert {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (p : Reg 9 × Coeff) (v : Sparse) :
    sv ket (insert p v) = cv p.2 • ket p.1 + sv ket v := by
  induction v with
  | nil =>
    simp only [insert, sv_nil]
    split_ifs with h
    · simp [h, cv_zero, sv_nil]
    · simp [sv, cv]
  | cons q qs ih =>
    simp only [insert]
    split_ifs with h hz
    · have he := (sameReg_true p.1 q.1).mp h
      have hc : cv p.2 + cv q.2 = 0 := by rw [← cv_add, hz, cv_zero]
      rw [sv_cons, he, ← add_assoc, ← add_smul, hc, zero_smul, zero_add]
    · have he := (sameReg_true p.1 q.1).mp h
      rw [sv_cons, sv_cons, cv_add, he, add_smul]
      abel
    · rw [sv_cons, ih, sv_cons]
      abel

theorem sv_collect {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (v : Sparse) : sv ket (collect v) = sv ket v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    change sv ket (insert p (collect v)) = sv ket (p :: v)
    rw [sv_insert, ih, sv_cons]

def basisH (t : Fin 9) (p : Reg 9 × Coeff) : Sparse :=
  [(Function.update p.1 t false, hscale p.2),
    (Function.update p.1 t true, if p.1 t then cn (hscale p.2) else hscale p.2)]

def basisAct (g : Atom) (p : Reg 9 × Coeff) : Sparse :=
  match g with
  | .x t => [(Function.update p.1 t (!p.1 t), p.2)]
  | .h t => basisH t p
  | .t t => [(p.1, if p.1 t then tscale p.2 else p.2)]
  | .tdg t => [(p.1, if p.1 t then dscale p.2 else p.2)]
  | .cx c t => [(Function.update p.1 t (p.1 t ^^ p.1 c), p.2)]
  | .ccx a b t _ => [(Function.update p.1 t (p.1 t ^^ (p.1 a && p.1 b)), p.2)]
  | .ch c t => if p.1 c then basisH t p else [p]

def sparseStep (v : Sparse) (g : Atom) : Sparse := collect (v.flatMap (basisAct g))
def sparseRun (word : List Atom) (v : Sparse) : Sparse := word.foldl sparseStep v

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
