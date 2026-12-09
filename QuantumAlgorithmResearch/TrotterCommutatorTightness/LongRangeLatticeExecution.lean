import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeShellBudget
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePairLedger
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeExecution

/-! Concrete finite-grid shell envelopes feed the original physical source
list and its actual Suzuki word. Edge order is retained by the ledger. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeDist_comm
  latticeDist_eq_zero_iff)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def latticeRetainedProfile (d R : ℕ) (weight : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 R, (latticeShellCapacity d m : ℝ)*weight m

def latticeCutoffKernel {d L : ℕ} (R : ℕ) (c : ℝ) (weight : ℕ → ℝ)
    (x y : LatticeSite d L) : ℝ :=
  if 1 ≤ latticeDist x y ∧ latticeDist x y ≤ R then c*weight (latticeDist x y) else 0

theorem latticeCutoffKernel_neighbor_bound {d L : ℕ}
    (R : ℕ) (c : ℝ) (hc : 0 ≤ c) (weight : ℕ → ℝ) (hw : ∀ m, 0 ≤ weight m)
    (x : LatticeSite d L) :
    (∑ y ∈ Finset.univ.erase x, latticeCutoffKernel R c weight x y) ≤
      c*latticeRetainedProfile d R weight := by
  calc
    _ ≤ ∑ y, latticeCutoffKernel R c weight x y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro y _ _
      unfold latticeCutoffKernel
      split_ifs
      · exact mul_nonneg hc (hw _)
      · exact le_refl 0
    _ = latticeWindowWeight x 1 R (fun m => c*weight m) := rfl
    _ ≤ ∑ m ∈ Finset.Icc 1 R, (latticeShellCapacity d m : ℝ)*(c*weight m) :=
      latticeWindowWeight_le x 1 R (by decide) _ (fun m _ => mul_nonneg hc (hw m))
    _ = _ := by
      simp only [latticeRetainedProfile, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring

/-- Only local matrix norm bounds are supplied. The finite geometry proves
the mass and incident budgets; no commutator or stage budget is a premise. -/
theorem lattice_physical_source_budgets {d L : ℕ}
    (sites : List (LatticeSite d L)) (edges : OrientedPairLedger (LatticeSite d L))
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R a b : ℕ) (c : ℝ) (weight : ℕ → ℝ)
    (hsites : sites.Nodup) (hc : 0 ≤ c) (hw : ∀ m, 0 ≤ weight m)
    (hprofile : ∀ m ∈ Finset.Icc 1 R, rationalDecay (m+1) a b ≤ weight m)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ edges.edges, (B e).IsHermitian)
    (hAnorm : ∀ v ∈ sites, ‖A v‖ ≤ c)
    (hBnorm : ∀ e ∈ edges.edges, ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (hcutoff : ∀ e ∈ edges.edges, latticeDist e.1 e.2 ≤ R) :
    let base := combinedHamiltonianSources sites edges A B
    let S := latticeRetainedProfile d R weight
    (base.map (fun z => ‖z.2‖)).sum ≤ (L^d : ℕ)*c*(1+S/2) ∧
      ∀ v, (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum ≤ c*(1+S) := by
  have hn (e) (he : e ∈ edges.edges) : 1 ≤ latticeDist e.1 e.2 := by
    have hne := edges.noSelf e he
    have hzero := latticeDist_eq_zero_iff e.1 e.2
    exact Nat.one_le_iff_ne_zero.mpr (fun hz => hne (hzero.mp hz))
  have hs : ∀ x y : LatticeSite d L,
      latticeCutoffKernel R c weight x y = latticeCutoffKernel R c weight y x := by
    intro x y
    simp only [latticeCutoffKernel, latticeDist_comm x y]
  have hq : ∀ x y : LatticeSite d L, 0 ≤ latticeCutoffKernel R c weight x y := by
    intro x y
    unfold latticeCutoffKernel
    split_ifs
    · exact mul_nonneg hc (hw _)
    · exact le_refl 0
  have hlocal : ∀ e ∈ edges.edges, ‖B e‖ ≤ latticeCutoffKernel R c weight e.1 e.2 := by
    intro e he
    rw [latticeCutoffKernel, if_pos ⟨hn e he,hcutoff e he⟩]
    exact (hBnorm e he).trans
      (mul_le_mul_of_nonneg_left (hprofile _ (Finset.mem_Icc.mpr ⟨hn e he,hcutoff e he⟩)) hc)
  have h := combinedSources_mass_incident_bound sites edges A B
    (latticeCutoffKernel R c weight) c (c*latticeRetainedProfile d R weight)
    hsites hc hA hB hs hq hAnorm hlocal
    (latticeCutoffKernel_neighbor_bound R c hc weight hw)
  have hcard : Fintype.card (LatticeSite d L) = L^d := by
    simp only [LatticeSite, Fintype.card_fun, Fintype.card_fin]
  rw [hcard] at h
  dsimp only
  constructor
  · convert h.1 using 1
    ring
  · intro v
    convert h.2 v using 1
    ring

/-- Actual local Hermitian data on a finite open grid consume the original
word with geometrically derived budgets. The supplied edge order is unchanged. -/
theorem lattice_physical_suzuki_execution {d L : ℕ}
    (sites : List (LatticeSite d L)) (edges : OrientedPairLedger (LatticeSite d L))
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R a b : ℕ) (c : ℝ) (weight : ℕ → ℝ)
    (hsites : sites.Nodup) (hc : 0 ≤ c) (hw : ∀ m, 0 ≤ weight m)
    (hprofile : ∀ m ∈ Finset.Icc 1 R, rationalDecay (m+1) a b ≤ weight m)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ edges.edges, (B e).IsHermitian)
    (hAnorm : ∀ v ∈ sites, ‖A v‖ ≤ c)
    (hBnorm : ∀ e ∈ edges.edges, ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (hcutoff : ∀ e ∈ edges.edges, latticeDist e.1 e.2 ≤ R)
    (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    let base := combinedHamiltonianSources sites edges A B
    let S := latticeRetainedProfile d R weight
    let p := 2*(k+1)
    let w := recursiveSuzukiWord (base.map Prod.snd) k t r
    w.prod ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      w.length = r*(2*(sites.length+edges.edges.length)*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (base.map Prod.snd).sum)‖ ≤
        2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*c*(1+S/2)*
          (c*(1+S))^p*|t|^(p+1)/(r : ℝ)^p := by
  let base := combinedHamiltonianSources sites edges A B
  let S := latticeRetainedProfile d R weight
  have hS : 0 ≤ S := by
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (by positivity) (hw m))
  have hbgt := lattice_physical_source_budgets sites edges A B R a b c weight
    hsites hc hw hprofile hA hB hAnorm hBnorm hcutoff
  have hspec := combinedSources_spec sites edges A B hA hB
  have h := local_source_suzuki_execution_coarse base k r t (c*(1+S))
    (mul_nonneg hc (by linarith))
    (fun z hz => (hspec z hz).1) (fun z hz => (hspec z hz).2.1) hbgt.2
    (fun z hz => (hspec z hz).2.2) hr
  dsimp only
  refine ⟨h.1,?_,h.2.2.trans ?_⟩
  · simpa only [base,combinedHamiltonianSources,pairLedgerSources,
      List.length_append,List.length_map] using h.2.1
  · let p := 2*(k+1)
    let rest : ℝ := 2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*
      (c*(1+S))^p*|t|^(p+1)/(r : ℝ)^p
    have hrest : 0 ≤ rest := by dsimp [rest]; positivity
    change 2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*
      (base.map (fun z => ‖z.2‖)).sum*(c*(1+S))^p*|t|^(p+1)/(r : ℝ)^p ≤ _
    calc
      _ = (base.map (fun z => ‖z.2‖)).sum*rest := by dsimp [rest]; ring
      _ ≤ ((L^d : ℕ)*c*(1+S/2))*rest := mul_le_mul_of_nonneg_right hbgt.1 hrest
      _ = _ := by dsimp [rest]; ring

#print axioms latticeRetainedProfile
#print axioms latticeCutoffKernel
#print axioms latticeCutoffKernel_neighbor_bound
#print axioms lattice_physical_source_budgets
#print axioms lattice_physical_suzuki_execution
end TrotterLongRangeResearch
