module

public import QuantumAlgorithmResearch.QlsParallelDepth.SparseRefinement

/-!

The explicit sparse router acts on the arithmetic binary layout.
Unused padded addresses are fixed on both forward and inverse calls.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PackedRouter

open SparseRefinement PointRouting

/-- The two routing sectors use their respective original point
interfaces and preserve their sector tags. -/
def sectors {aw slots ticks vw : ℕ}
    (D : Access (aw + 1) (2 ^ slots) (2 ^ ticks) vw) :
    Equiv.Perm (Workspace aw slots ticks) :=
  (router D false).sumCongr (router D true)

/-- Use public integer comparisons to route also on the full
power-of-two register, with identity behavior on every unused code. -/
def step {aw slots ticks vw : ℕ}
    (D : Access (aw + 1) (2 ^ slots) (2 ^ ticks) vw)
    (i : Fin (2 ^ registerBits aw slots ticks)) : Fin (2 ^ registerBits aw slots ticks) :=
  if h : i.val < workspaceSize aw slots ticks then
    address aw slots ticks (sectors D ((layout aw slots ticks).symm ⟨i.val, h⟩))
  else i

theorem step_address {aw slots ticks vw : ℕ}
    (D : Access (aw + 1) (2 ^ slots) (2 ^ ticks) vw) (x : Workspace aw slots ticks) :
    step D (address aw slots ticks x) = address aw slots ticks (sectors D x) := by
  have h : (address aw slots ticks x).val < workspaceSize aw slots ticks :=
    (layout aw slots ticks x).isLt
  unfold step
  rw [dite_eq_left h]
  have hx : (⟨(address aw slots ticks x).val, h⟩ : Fin (workspaceSize aw slots ticks)) =
    layout aw slots ticks x := rfl
  rw [hx, Equiv.symm_apply_apply]

/-- The executable full-space routing map is an involution, including
on arbitrary inactive or unused padded words. -/
theorem step_involutive {aw slots ticks vw : ℕ}
    (D : Access (aw + 1) (2 ^ slots) (2 ^ ticks) vw) :
    Function.Involutive (step D) := by
  intro i
  by_cases h : i.val < workspaceSize aw slots ticks
  · let x := (layout aw slots ticks).symm ⟨i.val, h⟩
    have hx : i = address aw slots ticks x := by
      apply Fin.ext
      change i.val = (layout aw slots ticks x).val
      rw [Equiv.apply_symm_apply]
    rw [hx, step_address, step_address]
    congr 1
    rcases x with x | x
    · exact congrArg Sum.inl (basisStep_involutive D false x)
    · exact congrArg Sum.inr (basisStep_involutive D true x)
  · simp only [step, dite_eq_right h]

end QuantumAlgorithmResearch.QlsParallelDepth.PackedRouter
