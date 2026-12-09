import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteMagnitudeEncoding
import Qatlib.Concepts.CoherentSim.FactorialTaylor.FactorialTaylorSimulation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.FactorialTaylor

/-!
Pure finite precision data and arithmetic for one coherent Taylor segment.
The emitted schedule reads only a natural requested precision. The finite
check reads rational enclosure endpoints and rational time; it does not
certify that those endpoints enclose the actual normalization.

The error expression is the existing finite rational error, not a supplied
LCU or amplification success law. No quantum circuit consumer is added here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFinitePrecision


def preparationBits (s : ℕ) : ℕ := 2*s+8

def magnitudeBits (s : ℕ) : ℕ := 2*s+6

def truncation (s : ℕ) : ℕ := Qatlib.Concepts.CoherentSim.FactorialTaylor.factorialTaylorCutoff (2*s+7)

structure Schedule where
  k : ℕ
  b : ℕ
  K : ℕ
  deriving DecidableEq, Repr

/-- The actual natural schedule; no normalization or real input is read. -/
def produce (s : ℕ) : Schedule :=
  ⟨preparationBits s,magnitudeBits s,truncation s⟩

theorem produce_fields (s : ℕ) :
    (produce s).k=2*s+8 ∧ (produce s).b=2*s+6 ∧
      (produce s).K=Qatlib.Concepts.CoherentSim.FactorialTaylor.factorialTaylorCutoff (2*s+7) :=
  ⟨rfl,rfl,rfl⟩

/-- Decidable width-times-time test on supplied finite rational data. -/
def widthOK (L U τ : ℚ) (s : ℕ) : Bool :=
  decide ((U-L)*abs τ≤1/(2:ℚ)^(2*s+6))

theorem widthOK_iff (L U τ : ℚ) (s : ℕ) :
    widthOK L U τ s=true ↔ (U-L)*abs τ≤1/(2:ℚ)^(2*s+6) := by
  simp only [widthOK,decide_eq_true_eq]

/-- This checks finite admissibility and width, not semantic enclosure. -/
def finiteCheck (L U τ : ℚ) (s : ℕ) : Bool :=
  TaylorMagnitudeData.inputOK L U τ && widthOK L U τ s

theorem finiteCheck_iff (L U τ : ℚ) (s : ℕ) :
    finiteCheck L U τ s=true ↔
      TaylorMagnitudeData.inputOK L U τ=true ∧ widthOK L U τ s=true := by
  simp [finiteCheck]

/-- The same existing finite error evaluated at the actual emitted schedule. -/
def finiteError (L U τ : ℚ) (s : ℕ) : ℚ :=
  TaylorFiniteMagnitudeEncoding.finiteError L U τ
    (magnitudeBits s) (truncation s) (preparationBits s)

theorem finiteError_eq_produce (L U τ : ℚ) (s : ℕ) :
    finiteError L U τ s=TaylorFiniteMagnitudeEncoding.finiteError L U τ
      (produce s).b (produce s).K (produce s).k := rfl

theorem truncation_factorial (s : ℕ) :
    2^(2*s+7)≤(truncation s+1).factorial :=
  (Qatlib.Concepts.CoherentSim.FactorialTaylor.factorial_taylor_native_cutoff_and_rate.1 (2*s+7)).1

theorem truncation_bound (s : ℕ) : truncation s≤4*s+15 := by
  have h : truncation s≤2*(2*s+7)+1 :=
    (Qatlib.Concepts.CoherentSim.FactorialTaylor.factorial_taylor_native_cutoff_and_rate.1 (2*s+7)).2.2.1
  omega

private theorem reciprocal_pow_add (u v : ℕ) :
    1/(2:ℝ)^(u+v)=(1/(2:ℝ)^u)*(1/(2:ℝ)^v) := by
  rw [pow_add]
  exact (one_div_mul_one_div _ _).symm

private theorem preparation_budget (s : ℕ) :
    4*(1/(2:ℝ)^(2*s+8))=1/(2:ℝ)^(2*s+6) := by
  rw [show 2*s+8=(2*s+6)+2 by omega,reciprocal_pow_add]
  norm_num
  ring

private theorem tail_budget (s : ℕ) :
    2/(2:ℝ)^(2*s+7)=1/(2:ℝ)^(2*s+6) := by
  calc
    _ = 2*(1/(2:ℝ)^((2*s+6)+1)) := by
      rw [show 2*s+7=(2*s+6)+1 by omega]
      ring
    _ = 1/(2:ℝ)^(2*s+6) := by
      rw [reciprocal_pow_add]
      norm_num
      ring

private theorem four_budgets (s : ℕ) :
    4*(1/(2:ℝ)^(2*s+6))=1/(2:ℝ)^(2*s+4) := by
  rw [show 2*s+6=(2*s+4)+2 by omega,reciprocal_pow_add]
  norm_num
  ring

/-- The rational error of this schedule has the desired real block budget.
Only finite admissibility and the finite width check are needed here. -/
theorem finiteError_bounds (L U τ : ℚ) (s : ℕ)
    (hinput : TaylorMagnitudeData.inputOK L U τ=true)
    (hwidth : widthOK L U τ s=true) :
    0≤(finiteError L U τ s:ℝ) ∧
      (finiteError L U τ s:ℝ)≤1/(2:ℝ)^(2*s+4) := by
  have hnonnegRat : 0≤finiteError L U τ s :=
    TaylorFiniteMagnitudeEncoding.finiteError_nonneg L U τ
      (magnitudeBits s) (truncation s) (preparationBits s) hinput
  have hnonneg : 0≤(finiteError L U τ s:ℝ) := by
    exact_mod_cast hnonnegRat
  refine ⟨hnonneg,?_⟩
  obtain ⟨hL,hLU,hcap⟩ := (TaylorMagnitudeData.inputOK_iff L U τ).mp hinput
  have hU : (0:ℝ)≤(U:ℝ) := by exact_mod_cast hL.trans hLU
  have hθ0 : (0:ℝ)≤(U:ℝ)*abs (τ:ℝ) := mul_nonneg hU (abs_nonneg _)
  have hθcap : (U:ℝ)*abs (τ:ℝ)≤1/2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hcap
    push_cast at h
    exact h
  have hpow : ((U:ℝ)*abs (τ:ℝ))^(truncation s+1)≤1 :=
    pow_le_one₀ hθ0 (hθcap.trans (by norm_num))
  have hfac : (2:ℝ)^(2*s+7)≤((truncation s+1).factorial:ℝ) := by
    exact_mod_cast truncation_factorial s
  have htail :
      2*((U:ℝ)*abs (τ:ℝ))^(truncation s+1)/((truncation s+1).factorial:ℝ)≤
        1/(2:ℝ)^(2*s+6) := by
    calc
      _ ≤ 2/((truncation s+1).factorial:ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [hpow]) (by positivity)
      _ ≤ 2/(2:ℝ)^(2*s+7) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac
      _ = 1/(2:ℝ)^(2*s+6) := tail_budget s
  have hw : ((U:ℝ)-(L:ℝ))*abs (τ:ℝ)≤1/(2:ℝ)^(2*s+6) := by
    have h := (Rat.cast_le (K := ℝ)).2 ((widthOK_iff L U τ s).mp hwidth)
    push_cast at h
    exact h
  change (TaylorFiniteMagnitudeEncoding.finiteError L U τ
    (magnitudeBits s) (truncation s) (preparationBits s):ℝ)≤_
  rw [TaylorFiniteMagnitudeEncoding.finiteError_cast,preparationBits,magnitudeBits,
    preparation_budget]
  have hsum := four_budgets s
  nlinarith

theorem checked_finiteError_bounds (L U τ : ℚ) (s : ℕ)
    (hcheck : finiteCheck L U τ s=true) :
    0≤(finiteError L U τ s:ℝ) ∧
      (finiteError L U τ s:ℝ)≤1/(2:ℝ)^(2*s+4) := by
  obtain ⟨hi,hw⟩ := (finiteCheck_iff L U τ s).mp hcheck
  exact finiteError_bounds L U τ s hi hw

/-- The elementary constant used by the coherent precision budget. -/
theorem coherentOAAError_le_five (E : ℝ) (hE0 : 0≤E) (hE1 : E≤1) :
    coherentOAAError E≤5*E := by
  unfold coherentOAAError
  have hsq := pow_le_one₀ hE0 hE1 (n := 2)
  nlinarith

private theorem dyadic_square_margin (s : ℕ) :
    1/(2:ℝ)^(2*s+4)=(1/(2:ℝ)^s)^2/16 := by
  rw [reciprocal_pow_add (2*s) 4,show 2*s=s+s by omega,
    reciprocal_pow_add s s]
  norm_num
  ring

/-- A normalization-two block error with this dyadic bound has the stated
whole-workspace coherent OAA budget. This is arithmetic, not a success law. -/
theorem coherent_budget (s : ℕ) (E : ℝ) (hE0 : 0≤E)
    (hE : E≤1/(2:ℝ)^(2*s+4)) :
    Real.sqrt (2*coherentOAAError E)≤1/(2:ℝ)^s := by
  have hsmall : 1/(2:ℝ)^(2*s+4)≤1 := by
    have h := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)≤1) (n := 2*s+4)
    simpa only [_root_.one_div_pow] using h
  have hcoh := coherentOAAError_le_five E hE0 (hE.trans hsmall)
  have hscaled := hE
  rw [dyadic_square_margin] at hscaled
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_nonneg (1/(2:ℝ)^s)]

/-- The actual finite rational error of the emitted schedule meets the
coherent OAA scalar budget after the finite input checks succeed. -/
theorem checked_coherent_budget (L U τ : ℚ) (s : ℕ)
    (hcheck : finiteCheck L U τ s=true) :
    Real.sqrt (2*coherentOAAError (finiteError L U τ s:ℝ))≤1/(2:ℝ)^s := by
  obtain ⟨h0,hb⟩ := checked_finiteError_bounds L U τ s hcheck
  exact coherent_budget s _ h0 hb

end QuantumAlgorithmResearch.DenseHistory.TaylorFinitePrecision
