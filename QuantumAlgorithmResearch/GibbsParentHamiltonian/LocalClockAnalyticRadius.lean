import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalClockEnergyDerivatives
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidMomentBudget
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Closed higher derivative and genuine Taylor remainder bounds for the
dimensionless physical time variable. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Set Filter
open scoped BigOperators Topology
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Exact rising-factorial convolution avoids an exponential overestimate
from the number of terms in Leibniz's rule. -/
theorem clockLeibnizCost_factorial_closed (A R : ℝ) (d i j : ℕ) :
    clockLeibnizCost (fun l : ℕ => A*((l+1).factorial:ℝ)*R^l) d i j =
      A^2*((i+1).factorial:ℝ)*((j+1).factorial:ℝ)*((i+j+4).ascFactorial d:ℝ)*R^(i+j+d) := by
  induction d generalizing i j with
  | zero =>
    simp only [clockLeibnizCost, Nat.ascFactorial_zero, Nat.cast_one, mul_one,
      Nat.add_zero, pow_add]
    ring
  | succ d ih =>
    rw [clockLeibnizCost, ih, ih]
    have ha : (i+j+4).ascFactorial (d+1) = (i+j+4)*(i+j+4+1).ascFactorial d := by
      rw [Nat.ascFactorial_succ, Nat.succ_ascFactorial]
    rw [ha, show i+(j+1)+4 = i+j+4+1 by omega,
      show i+1+j+4=i+j+4+1 by omega,
      show i+(j+1)+d=i+j+(d+1) by omega, show i+1+j+d=i+j+(d+1) by omega,
      Nat.factorial_succ (i+1), Nat.factorial_succ (j+1)]
    push_cast
    ring

noncomputable def clockJetPrefactor : ℝ := (21/10:ℝ)*(97/56:ℝ)

/-- Closed matching coefficient, valid also at x=0 and d=0. -/
theorem clockLeibnizCost_local_closed (x : ℝ) (d : ℕ) :
    clockLeibnizCost (localClockJetCost x) d 0 0 =
      clockJetPrefactor^2/6*((d+3).factorial:ℝ)*((40/19:ℝ)*x)^d := by
  change clockLeibnizCost (fun l : ℕ => clockJetPrefactor*((l+1).factorial:ℝ)*((40/19:ℝ)*x)^l) d 0 0 = _
  rw [clockLeibnizCost_factorial_closed]
  have h₀ : (6:ℕ)*Nat.ascFactorial 4 d = (d+3).factorial := by
    simpa [Nat.add_comm] using! Nat.factorial_mul_ascFactorial 3 d
  have h : (6:ℝ)*(Nat.ascFactorial 4 d : ℝ) = ((d+3).factorial:ℝ) := by exact_mod_cast h₀
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,mul_one]
  rw [←h]
  ring

/-- A smooth function and its genuine Taylor polynomial (ordinary derivatives
at the basepoint), with a single intermediate ordinary derivative. -/
private theorem clock_taylor_lagrange {f : ℝ → ℝ} (d : ℕ) {t y : ℝ} (hne : t ≠ y)
    (hf : ContDiff ℝ ⊤ f) : ∃ z ∈ uIoo t y,
    f y - taylorWithinEval f d univ t y = iteratedDeriv (d+1) f z * (y-t)^(d+1) / ((d+1).factorial:ℝ) := by
  have hu : UniqueDiffOn ℝ (uIcc t y) := uniqueDiffOn_Icc (by grind)
  have hd : ContDiff ℝ (d+1 : ℕ) f := hf.of_le (by simp)
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=d) hne hd.contDiffOn
  refine ⟨z,hz,?_⟩
  convert he using 2
  rw [taylor_within_apply,taylor_within_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedDerivWithin_univ,iteratedDerivWithin_eq_iteratedDeriv hu]
  · exact (hf.of_le (show (i:WithTop ℕ∞)≤⊤ from le_top)).contDiffAt
  · exact left_mem_uIcc

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
  (hH : (pauliProductHamiltonian w J).IsHermitian)
  {β : ℝ} (hβ : 0<β) (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
  (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
  (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
  (hs : |β| * (k:ℝ)*K ≤ 1/10)

include hβ hK0 hk1 hk hK hs in
theorem physicalDllTimePlainEnergy_deriv_closed_oneTenth (hn : 0<n)
    (d : ℕ) (u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |iteratedDeriv d (fun t => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤
      clockJetPrefactor^2/6*((d+3).factorial:ℝ)*((40/19:ℝ)*(|β| * (k:ℝ)*K))^d *
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  rw [← clockLeibnizCost_local_closed]
  exact physicalDllTimePlainEnergy_local_iteratedDeriv_bound w J hH hβ K hK0 k hk1 hk hK hs hn d u X

/-- The finite Taylor error factor, with the derivative factorial cancelled.
Here n is the first omitted order. -/
def clockTaylorFactor (q : ℝ) (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ)*((n+3:ℕ):ℝ)*q^n

private theorem clock_taylor_factorial_cancel (n : ℕ) (R h : ℝ) :
    ((n+3).factorial : ℝ) * R^n * |h|^n / (n.factorial:ℝ) = clockTaylorFactor (R*|h|) n := by
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ (n+2), Nat.factorial_succ (n+1), Nat.factorial_succ n]
  simp only [clockTaylorFactor,Nat.cast_mul,mul_pow]
  field_simp

include hβ hK0 hk1 hk hK hs in
/-- Dimension-independent genuine Taylor remainder at ANY real center. The
polynomial only uses the ordinary derivatives at t; the uniform radius in h
is 19/(40x) for x>0. The bound itself is valid also outside that radius. -/
theorem physicalDllTimePlainEnergy_taylor_bound_oneTenth (hn : 0<n)
    (d : ℕ) (t h : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    let F := fun u => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    let x := |β| * (k:ℝ)*K
    |F (t+h)-taylorWithinEval F d univ t (t+h)| ≤
      (clockJetPrefactor^2/6 * dllCentroidBudgetGrowth (|t|+|h|) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) *
        clockTaylorFactor ((40/19:ℝ)*x*|h|) (d+1) := by
  let H := pauliProductHamiltonian w J
  let F := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let x := |β| * (k:ℝ)*K
  let R := (40/19:ℝ)*x
  let F₀ := physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let G := dllCentroidBudgetGrowth (|t|+|h|)
  have hF₀ : 0≤F₀ := physicalDllPlainEnergy_nonneg H hH β _ X
  have hx : 0≤x := by dsimp [x]; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hG : 0≤G := by dsimp [G,dllCentroidBudgetGrowth]; positivity
  have hpoly : 0≤clockTaylorFactor (R*|h|) (d+1) := by unfold clockTaylorFactor; positivity
  change |F (t+h)-taylorWithinEval F d univ t (t+h)| ≤ clockJetPrefactor^2/6*G*F₀*clockTaylorFactor (R*|h|) (d+1)
  by_cases hh : h=0
  · subst h; simp only [add_zero,taylorWithinEval_self,sub_self,abs_zero] at *
    positivity
  have ht : t ≠ t+h := by intro h'; apply hh; linarith
  have hf : ContDiff ℝ ⊤ F := contDiff_physicalDllTimePlainEnergy_scaled _ H hH β _ X
  obtain ⟨z,hz,he⟩ := clock_taylor_lagrange d ht hf
  have hz' : |z| ≤ |t|+|h| := by
    rcases le_total t (t+h) with hp|hp
    · rw [uIoo_of_le hp] at hz
      exact abs_le.mpr ⟨by linarith [hz.1,neg_abs_le t,abs_nonneg h],
        by linarith [hz.2,le_abs_self t,le_abs_self h]⟩
    · rw [uIoo_of_ge hp] at hz
      exact abs_le.mpr ⟨by linarith [hz.1, neg_abs_le t,neg_abs_le h],
        by linarith [hz.2,le_abs_self t,abs_nonneg h]⟩
  have hloc : |iteratedDeriv (d+1) F z| ≤ clockJetPrefactor^2/6 * (((d+1)+3).factorial:ℝ) *
      R^(d+1) * F z := physicalDllTimePlainEnergy_deriv_closed_oneTenth w J hH hβ K hK0 k hk1 hk hK hs hn _ _ X
  have hgr : F z ≤ G*F₀ := physicalDllTimePlainEnergy_centroid_budget_growth hn w J hH β K hK0 k hk1 hk hK hs
    z (|t|+|h|) hz' X
  rw [he,abs_div,abs_mul,abs_pow,add_sub_cancel_left,abs_of_nonneg (by positivity : 0≤((d+1).factorial:ℝ))]
  calc
    _ ≤ (clockJetPrefactor^2/6 * (((d+1)+3).factorial:ℝ) * R^(d+1) * (G*F₀)) *
        |h|^(d+1)/((d+1).factorial:ℝ) := by gcongr; exact hloc.trans (by gcongr)
    _ = _ := by rw [← clock_taylor_factorial_cancel]; ring

theorem clockTaylorFactor_tendsto_zero {q : ℝ} (hq : 0≤q) (hqlt : q<1) :
    Tendsto (clockTaylorFactor q) atTop (𝓝 0) := by
  have h (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k hq hqlt
  have t := (((h 3).add ((h 2).const_mul 6)).add ((h 1).const_mul 11)).add ((h 0).const_mul 6)
  simp only [mul_zero,add_zero] at t
  apply t.congr
  intro n
  simp only [clockTaylorFactor,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

include hβ hK0 hk1 hk hK hs in
/-- Convergence of the genuine Taylor polynomial to the physical energy at
every offset obeying the uniform local radius criterion (including x=0). -/
theorem physicalDllTimePlainEnergy_taylor_tendsto_oneTenth (hn : 0<n)
    (t h : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hlocal : (40/19:ℝ)*(|β| * (k:ℝ)*K)*|h| < 1) :
    let F := fun u => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    Tendsto (fun d : ℕ => taylorWithinEval F d univ t (t+h)) atTop (𝓝 (F (t+h))) := by
  let F := fun u : ℝ => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
    (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let q := (40/19:ℝ)*(|β| * (k:ℝ)*K)*|h|
  let B := clockJetPrefactor^2/6*dllCentroidBudgetGrowth (|t|+|h|)*
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hq : 0≤q := by dsimp [q]; positivity
  have hlim : Tendsto (fun d : ℕ => B*clockTaylorFactor q (d+1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using! ((clockTaylorFactor_tendsto_zero hq hlocal).comp
      (tendsto_add_atTop_nat 1)).const_mul B
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun d => ?_) hlim
  rw [Real.dist_eq,abs_sub_comm]
  exact physicalDllTimePlainEnergy_taylor_bound_oneTenth w J hH hβ K hK0 k hk1 hk hK hs hn d t h X

#print axioms physicalDllTimePlainEnergy_taylor_bound_oneTenth
#print axioms physicalDllTimePlainEnergy_taylor_tendsto_oneTenth
end QuantumAlgorithmResearch.GibbsParentHamiltonian
