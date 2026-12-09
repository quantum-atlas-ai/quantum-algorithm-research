import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindow
import Mathlib.Data.Nat.Factorial.Basic
set_option backward.isDefEq.respectTransparency false
/-!
# Critical-Window Rational Front End ($|a^2 - \omega^2| t^2 \le 1$) — Model

This module defines the critical-window schedule envelope `H = 1 + (a + ω) |t|`,
the schedule radius `R_c = 4 H`, the truncated Taylor tail bound `2 / (2 N + 2)!`,
the dyadic rounding error `2 H 2^{-p_c}`, the finite-gate successful-block error budget
`η = δ + 128 β 2^{-b_c}`, and the unreduced 5-register integer Horner machine
(`CriticalHornerState`, `criticalHornerInit`, `criticalHornerStep`) from Section
`sec:critical-frontend` (`critical_frontend.tex`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Critical-window envelope `H = 1 + (a + ω) |t|`
(`critical_frontend.tex`, Eq. `critical:parameters`). -/
def criticalEnvelopeH (a ω t : ℝ) : ℝ :=
  1 + (a + ω) * |t|

/-- Critical-window schedule radius `R_c = 4 H = 4 (1 + (a + ω) |t|)`
(`critical_frontend.tex`, Eq. `critical:parameters`). -/
def criticalScheduleRadius (a ω t : ℝ) : ℝ :=
  4 * criticalEnvelopeH a ω t

/-- Truncated series tail upper bound `2 / (2 N + 2)!` for `C_N(u)` and `S_N(u)` on `|u| ≤ 1`
(`critical_frontend.tex`, line 119). -/
def criticalTailBound (N : ℕ) : ℝ :=
  (2 : ℝ) / ((2 * N + 2).factorial : ℝ)

/-- Combined truncation and floor-rounding error budget `2 H 2^{-p_c}`
(`critical_frontend.tex`, line 130). -/
def criticalRoundedError (H : ℝ) (p_c : ℕ) : ℝ :=
  2 * H * (2 : ℝ)⁻¹ ^ p_c

/-- Finite-gate successful-block error budget `η = δ + 128 β 2^{-b_c}`
(`critical_frontend.tex`, Eq. `critical:block-error`). -/
def criticalBlockError (δ β : ℝ) (b_c : ℕ) : ℝ :=
  δ + 128 * β * (2 : ℝ)⁻¹ ^ b_c

/-- Unreduced 5-register integer state `(E_*, O_*, V, Z, J)` for simultaneous Horner
evaluation of the even and odd entire series `C_N(u)` and `S_N(u)`
(`critical_frontend.tex`, Eq. `critical:horner-initial`). -/
structure CriticalHornerState where
  E_star : ℤ
  O_star : ℤ
  V : ℤ
  Z : ℤ
  J : ℤ
  deriving DecidableEq, Repr

/-- Initial Horner state at truncation degree `N`:
`E_* = 2 N + 1`, `O_* = 1`, `V = 2 N + 1`, `Z = 1`, `J = 1`
(`critical_frontend.tex`, Eq. `critical:horner-initial`). -/
def criticalHornerInit (N : ℕ) : CriticalHornerState :=
  { E_star := 2 * (N : ℤ) + 1
    O_star := 1
    V := 2 * (N : ℤ) + 1
    Z := 1
    J := 1 }

/-- Single downward Horner step at index `j` for unreduced rational argument `u = A_u / D_u`
(`critical_frontend.tex`, Eq. `critical:horner-update`). -/
def criticalHornerStep (A_u D_u : ℤ) (j : ℕ) (st : CriticalHornerState) : CriticalHornerState :=
  let E_star' : ℤ := (2 * (j : ℤ) + 2) * (2 * (j : ℤ) + 1) * st.E_star
  let O_star' : ℤ := (2 * (j : ℤ) + 3) * (2 * (j : ℤ) + 2) * st.O_star
  let J' : ℤ := D_u * st.J
  { E_star := E_star'
    O_star := O_star'
    V := A_u * st.V + E_star' * J'
    Z := A_u * st.Z + O_star' * J'
    J := J' }

end QuantumAlgorithmResearch.LCHSCommutatorScaling
