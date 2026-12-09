import QuantumAlgorithmResearch.TrotterCommutatorTightness.PauliBudgetRepresentation
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterPauliBudgetExactResearch
open Matrix Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
open TrotterIntegralResearch TrotterPauliResearch TrotterOrderedBlockResearch
open TrotterPauliBudgetResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Exact polynomial for the original five XZZX blocks with weights u,u,v,u,u. -/
def budgetPolynomial (u v : ℝ) : ℝ :=
  53096*u^5 + 65792*u^4*v + 32768*u^3*v^2 +
    8448*u^2*v^3 + 1152*u*v^4 + 58*v^5

def symbolicState1 (u : ℝ) : AxisBudgetState where
  u1 := ![2 * u,
    4 * u,
    2 * u]
  u2 := ![8 * u^2,
    8 * u^2,
    8 * u^2]
  u3 := ![14 * u^3,
    34 * u^3,
    20 * u^3]
  u4 := ![56 * u^4,
    80 * u^4,
    104 * u^4]
  total := 58 * u^5

def symbolicState2 (u : ℝ) : AxisBudgetState where
  u1 := ![4 * u,
    8 * u,
    4 * u]
  u2 := ![32 * u^2,
    32 * u^2,
    32 * u^2]
  u3 := ![124 * u^3,
    260 * u^3,
    136 * u^3]
  u4 := ![992 * u^4,
    1088 * u^4,
    1184 * u^4]
  total := 1716 * u^5

def symbolicState3 (u v : ℝ) : AxisBudgetState where
  u1 := ![4 * u + 2 * v,
    8 * u + 4 * v,
    4 * u + 2 * v]
  u2 := ![32 * u^2 + 32 * u * v + 8 * v^2,
    32 * u^2 + 32 * u * v + 8 * v^2,
    32 * u^2 + 32 * u * v + 8 * v^2]
  u3 := ![124 * u^3 + 192 * u^2 * v + 96 * u * v^2 + 14 * v^3,
    260 * u^3 + 384 * u^2 * v + 192 * u * v^2 + 34 * v^3,
    136 * u^3 + 192 * u^2 * v + 96 * u * v^2 + 20 * v^3]
  u4 := ![992 * u^4 + 2080 * u^3 * v + 1536 * u^2 * v^2 + 448 * u * v^3 + 56 * v^4,
    1088 * u^4 + 2080 * u^3 * v + 1536 * u^2 * v^2 + 544 * u * v^3 + 80 * v^4,
    1184 * u^4 + 2080 * u^3 * v + 1536 * u^2 * v^2 + 640 * u * v^3 + 104 * v^4]
  total := 1716 * u^5 + 4352 * u^4 * v + 4160 * u^3 * v^2 + 1920 * u^2 * v^3 + 512 * u * v^4 + 58 * v^5

def symbolicState4 (u v : ℝ) : AxisBudgetState where
  u1 := ![6 * u + 2 * v,
    12 * u + 4 * v,
    6 * u + 2 * v]
  u2 := ![72 * u^2 + 48 * u * v + 8 * v^2,
    72 * u^2 + 48 * u * v + 8 * v^2,
    72 * u^2 + 48 * u * v + 8 * v^2]
  u3 := ![426 * u^3 + 432 * u^2 * v + 144 * u * v^2 + 14 * v^3,
    870 * u^3 + 864 * u^2 * v + 288 * u * v^2 + 34 * v^3,
    444 * u^3 + 432 * u^2 * v + 144 * u * v^2 + 20 * v^3]
  u4 := ![5112 * u^4 + 6912 * u^3 * v + 3456 * u^2 * v^2 + 720 * u * v^3 + 56 * v^4,
    5328 * u^4 + 6960 * u^3 * v + 3456 * u^2 * v^2 + 816 * u * v^3 + 80 * v^4,
    5544 * u^4 + 7008 * u^3 * v + 3456 * u^2 * v^2 + 912 * u * v^3 + 104 * v^4]
  total := 12718 * u^5 + 20992 * u^4 * v + 13856 * u^3 * v^2 + 4640 * u^2 * v^3 + 832 * u * v^4 + 58 * v^5


theorem symbolic_cp1 (u : ℝ) : blockStep zeroState u = symbolicState1 u := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, zeroState, symbolicState1,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]
  all_goals ring

theorem symbolic_cp2 (u : ℝ) : blockStep (symbolicState1 u) u = symbolicState2 u := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, symbolicState1, symbolicState2,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]
  all_goals ring

theorem symbolic_cp3 (u v : ℝ) : blockStep (symbolicState2 u) v = symbolicState3 u v := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, symbolicState2, symbolicState3,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]
  all_goals ring

theorem symbolic_cp4 (u v : ℝ) : blockStep (symbolicState3 u v) u = symbolicState4 u v := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, symbolicState3, symbolicState4,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]
  all_goals ring

theorem symbolic_cp5 (u v : ℝ) :
    (blockStep (symbolicState4 u v) u).total = budgetPolynomial u v := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  norm_num [blockStep, axisStep, pauliThird, symbolicState4, budgetPolynomial,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]
  ring

theorem five_block_total (u v : ℝ) :
    (blockStep (blockStep (blockStep (blockStep
      (blockStep zeroState u) u) v) u) u).total = budgetPolynomial u v := by
  rw [symbolic_cp1, symbolic_cp2, symbolic_cp3, symbolic_cp4, symbolic_cp5]

#print axioms symbolic_cp1
#print axioms symbolic_cp2
#print axioms symbolic_cp3
#print axioms symbolic_cp4
#print axioms symbolic_cp5
#print axioms five_block_total

/-- The unreduced degree-five expression for the actual normalized budget. -/
def budgetR (a : ℝ) : ℝ :=
  -(29/24 : ℝ) + (289/6 : ℝ)*a - (2260/3 : ℝ)*a^2 +
    5872*a^3 - (68912/3 : ℝ)*a^4 + (216941/6 : ℝ)*a^5

/-- The exact P2 representative modulo the Suzuki cubic. -/
def budgetP2 (a : ℝ) : ℝ :=
  (124949/2250 : ℝ) - (400111/750 : ℝ)*a + (12437093/9000 : ℝ)*a^2

theorem budget_polynomial_normalized (a : ℝ) :
    budgetPolynomial (12*a) (12*(4*a-1)) = 11943936 * budgetR a := by
  unfold budgetPolynomial budgetR
  ring

theorem budgetR_sub_P2 (a : ℝ) :
    budgetR a - budgetP2 a =
      (60*a^3-48*a^2+12*a-1) *
        ((216941/360 : ℝ)*a^2 + (14887/150 : ℝ)*a + (510671/9000 : ℝ)) := by
  unfold budgetR budgetP2
  ring

theorem budgetR_eq_P2 (a : ℝ) (ha : 60*a^3-48*a^2+12*a-1=0) :
    budgetR a = budgetP2 a := by
  have h := budgetR_sub_P2 a
  rw [ha, zero_mul] at h
  exact sub_eq_zero.mp h

theorem pauli_local_ordered_budget_eq_R :
    pauliLocalOrderedBudget = budgetR suzukiP := by
  have ha := suzukiP_window_and_alpha
  have ha0 : 0 < suzukiP := by linarith [ha.1]
  have hc : 1 - 4*suzukiP ≤ 0 := by linarith [ha.1]
  have h := congrArg AxisBudgetState.total (state_pauliWord suzukiP)
  rw [five_block_total, abs_of_pos ha0, abs_of_nonpos hc] at h
  have hn : -(1 - 4*suzukiP) = 4*suzukiP-1 := by ring
  rw [hn, budget_polynomial_normalized] at h
  change 11943936 * orderedPrefixBudget (pauliWord suzukiP) 4 =
    11943936 * budgetR suzukiP at h
  have hb : pauliLocalOrderedBudget = orderedPrefixBudget (pauliWord suzukiP) 4 := by
    simp only [pauliLocalOrderedBudget, recursive_pauli_generators]
  rw [hb]
  linarith

theorem pauli_local_ordered_budget_eq_P2 :
    pauliLocalOrderedBudget = budgetP2 suzukiP := by
  rw [pauli_local_ordered_budget_eq_R, budgetR_eq_P2 suzukiP suzukiP_cubic]

theorem budgetP2_sub (x y : ℝ) :
    budgetP2 y - budgetP2 x =
      (y-x)*((12437093 : ℝ)*(x+y)/9000-400111/750) := by
  unfold budgetP2
  ring

theorem budgetP2_lt {x y : ℝ} (hx : (2/5 : ℝ) ≤ x) (hxy : x < y) :
    budgetP2 x < budgetP2 y := by
  have hs : 0 < (12437093 : ℝ)*(x+y)/9000-400111/750 := by linarith
  apply sub_pos.mp
  rw [budgetP2_sub]
  exact mul_pos (sub_pos.mpr hxy) hs

theorem budgetP2_enclosure {a : ℝ}
    (ha : (2/5 : ℝ) < a) (hb : a < (5/12 : ℝ)) :
    63 < budgetP2 a ∧ budgetP2 a < 74 := by
  constructor
  · have h := budgetP2_lt (x := (2/5 : ℝ)) (y := a) (by norm_num) ha
    have he : (63 : ℝ) < budgetP2 (2/5) := by norm_num [budgetP2]
    exact lt_trans he h
  · have h := budgetP2_lt (x := a) (y := (5/12 : ℝ)) ha.le hb
    have he : budgetP2 (5/12) < (74 : ℝ) := by norm_num [budgetP2]
    exact lt_trans h he

theorem pauli_local_ordered_budget_enclosure_exact :
    63 < pauliLocalOrderedBudget ∧ pauliLocalOrderedBudget < 74 := by
  rw [pauli_local_ordered_budget_eq_P2]
  exact budgetP2_enclosure suzukiP_window_and_alpha.1 suzukiP_window_and_alpha.2.1

theorem pauli_ordered_match_lower_exact :
    (1/3300 : ℝ) ≤ pauliOrderedMatch := by
  have hb := pauli_local_ordered_budget_pos
  have hu := pauli_local_ordered_budget_enclosure_exact.2
  have hp : Real.pi * pauliLocalOrderedBudget < 4 * 74 := by
    calc
      _ ≤ 4 * pauliLocalOrderedBudget :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb.le
      _ < _ := by linarith
  unfold pauliOrderedMatch
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) hb)).mpr
  nlinarith

theorem actual_pauli_ordered_exact_two_sided
    (N : ℕ) (a t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    min (pauliOrderedMajorant N a t r / 3300) 1 ≤
      ‖(recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
        (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
          (a • iX) (a • iZ)).sum)‖ ∧
    ‖(recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
        (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
          (a • iX) (a • iZ)).sum)‖ ≤ pauliOrderedMajorant N a t r := by
  have h := actual_pauli_ordered_two_sided N a t r hN hr ht
  refine ⟨?_, h.2⟩
  apply le_trans (min_le_min_right 1 ?_) h.1
  have hm := mul_le_mul_of_nonneg_right pauli_ordered_match_lower_exact
    (pauli_ordered_majorant_nonneg N a t r)
  nlinarith

/-- Explicit bound for the same actual block-scaled budget. -/
theorem pauli_ordered_majorant_upper_exact (N : ℕ) (a t : ℝ) (r : ℕ) :
    pauliOrderedMajorant N a t r ≤
      (74/5 : ℝ) * N * |a|^5 * |t|^5 / (r : ℝ)^4 := by
  rw [pauli_ordered_majorant_eq]
  have h := pauli_local_ordered_budget_enclosure_exact.2.le
  have hm := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (N : ℝ) * |a|^5 * |t|^5 / (5 * (r : ℝ)^4) by positivity)
  convert hm using 1 <;> ring

#print axioms budget_polynomial_normalized
#print axioms budgetR_sub_P2
#print axioms budgetR_eq_P2
#print axioms pauli_local_ordered_budget_eq_R
#print axioms pauli_local_ordered_budget_eq_P2
#print axioms budgetP2_sub
#print axioms budgetP2_lt
#print axioms budgetP2_enclosure
#print axioms pauli_local_ordered_budget_enclosure_exact
#print axioms pauli_ordered_match_lower_exact
#print axioms actual_pauli_ordered_exact_two_sided
#print axioms pauli_ordered_majorant_upper_exact

end TrotterPauliBudgetExactResearch
