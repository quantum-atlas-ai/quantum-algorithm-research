import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeShellBudget
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePairLedger
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialStability

/-! Cutoffs filter the original oriented edge ledger without changing the
relative order of retained terms. Finite-shell tail estimates bound the actual
discarded generator sum and the full-phase matrix exponential error. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeDist_comm
  latticeDist_le_diameter)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def filteredLedger {V : Type} [DecidableEq V] (edges : OrientedPairLedger V)
    (p : V × V → Bool) : OrientedPairLedger V where
  edges := edges.edges.filter p
  nodup := edges.nodup.filter p
  noSelf := by
    intro e he
    exact edges.noSelf e (List.mem_filter.mp he).1
  noReverse := by
    intro e he hr
    exact edges.noReverse e (List.mem_filter.mp he).1 (List.mem_filter.mp hr).1

def latticeCutoffLedger {d L : ℕ} (edges : OrientedPairLedger (LatticeSite d L))
    (R : ℕ) : OrientedPairLedger (LatticeSite d L) :=
  filteredLedger edges (fun e => decide (latticeDist e.1 e.2 ≤ R))

def latticeDiscardedLedger {d L : ℕ} (edges : OrientedPairLedger (LatticeSite d L))
    (R : ℕ) : OrientedPairLedger (LatticeSite d L) :=
  filteredLedger edges (fun e => decide (R < latticeDist e.1 e.2))

theorem mem_latticeCutoffLedger {d L : ℕ} (edges : OrientedPairLedger (LatticeSite d L))
    (R : ℕ) (e : LatticeSite d L × LatticeSite d L) :
    e ∈ (latticeCutoffLedger edges R).edges ↔ e ∈ edges.edges ∧ latticeDist e.1 e.2 ≤ R := by
  simp only [latticeCutoffLedger, filteredLedger, List.mem_filter, decide_eq_true_eq]

theorem mem_latticeDiscardedLedger {d L : ℕ} (edges : OrientedPairLedger (LatticeSite d L))
    (R : ℕ) (e : LatticeSite d L × LatticeSite d L) :
    e ∈ (latticeDiscardedLedger edges R).edges ↔ e ∈ edges.edges ∧ R < latticeDist e.1 e.2 := by
  simp only [latticeDiscardedLedger, filteredLedger, List.mem_filter, decide_eq_true_eq]

theorem latticeCutoffLedger_sublist {d L : ℕ}
    (edges : OrientedPairLedger (LatticeSite d L)) (R : ℕ) :
    (latticeCutoffLedger edges R).edges.Sublist edges.edges := List.filter_sublist

theorem latticeDiscardedLedger_sublist {d L : ℕ}
    (edges : OrientedPairLedger (LatticeSite d L)) (R : ℕ) :
    (latticeDiscardedLedger edges R).edges.Sublist edges.edges := List.filter_sublist

theorem latticeCutoffLedger_full {d L : ℕ} (edges : OrientedPairLedger (LatticeSite d L))
    (R : ℕ) (hR : L-1 ≤ R) : (latticeCutoffLedger edges R).edges = edges.edges := by
  apply List.filter_eq_self.mpr
  intro e _
  exact decide_eq_true ((latticeDist_le_diameter e.1 e.2).trans hR)

theorem latticeDiscardedLedger_full {d L : ℕ} (edges : OrientedPairLedger (LatticeSite d L))
    (R : ℕ) (hR : L-1 ≤ R) : (latticeDiscardedLedger edges R).edges = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have ht := (mem_latticeDiscardedLedger edges R e).mp he
  have hd := latticeDist_le_diameter e.1 e.2
  omega

private theorem sum_cutoff_partition {d L : ℕ} {E : Type*} [AddCommGroup E]
    (xs : List (LatticeSite d L × LatticeSite d L)) (R : ℕ)
    (f : LatticeSite d L × LatticeSite d L → E) :
    (xs.map f).sum =
      ((xs.filter (fun e => decide (latticeDist e.1 e.2 ≤ R))).map f).sum +
      ((xs.filter (fun e => decide (R < latticeDist e.1 e.2))).map f).sum := by
  have hpred : (fun e : LatticeSite d L × LatticeSite d L =>
      !decide (latticeDist e.1 e.2 ≤ R)) = (fun e => decide (R < latticeDist e.1 e.2)) := by
    funext e
    simp only [← decide_not, not_le]
  have h := (((List.filter_append_perm
    (fun e : LatticeSite d L × LatticeSite d L => decide (latticeDist e.1 e.2 ≤ R)) xs).map f).sum_eq).symm
  simpa only [hpred, List.map_append, List.sum_append] using h

/-- Onsite positions cancel exactly; no commuting or reordering of the executed word is used. -/
theorem combinedSources_truncation_eq {d L : ℕ}
    (sites : List (LatticeSite d L)) (edges : OrientedPairLedger (LatticeSite d L))
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R : ℕ) :
    ((combinedHamiltonianSources sites edges A B).map Prod.snd).sum -
      ((combinedHamiltonianSources sites (latticeCutoffLedger edges R) A B).map Prod.snd).sum =
      ((pairLedgerSources (latticeDiscardedLedger edges R) B).map Prod.snd).sum := by
  simp only [combinedHamiltonianSources, pairLedgerSources, latticeCutoffLedger,
    latticeDiscardedLedger, filteredLedger, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]
  rw [sum_cutoff_partition edges.edges R (fun e => (pairHamiltonianSource e.1 e.2 (B e)).2)]
  abel

def latticeTailProfile (d L R : ℕ) (weight : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (R+1) (L-1), (latticeShellCapacity d m : ℝ)*weight m

theorem latticeTailProfile_full (d L R : ℕ) (weight : ℕ → ℝ) (hR : L-1 ≤ R) :
    latticeTailProfile d L R weight = 0 := by
  simp only [latticeTailProfile, Finset.Icc_eq_empty_of_lt (by omega : L-1 < R+1),
    Finset.sum_empty]

private def discardedKernel {d L : ℕ} (R : ℕ) (c : ℝ) (weight : ℕ → ℝ)
    (x y : LatticeSite d L) : ℝ :=
  if R+1 ≤ latticeDist x y ∧ latticeDist x y ≤ L-1 then c*weight (latticeDist x y) else 0

private theorem discardedKernel_neighbor_bound {d L : ℕ}
    (R : ℕ) (c : ℝ) (hc : 0 ≤ c) (weight : ℕ → ℝ) (hw : ∀ m, 0 ≤ weight m)
    (x : LatticeSite d L) :
    (∑ y ∈ Finset.univ.erase x, discardedKernel R c weight x y) ≤
      c*latticeTailProfile d L R weight := by
  calc
    _ ≤ ∑ y, discardedKernel R c weight x y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro y _ _
      unfold discardedKernel
      split_ifs
      · exact mul_nonneg hc (hw _)
      · exact le_refl 0
    _ = latticeWindowWeight x (R+1) (L-1) (fun m => c*weight m) := rfl
    _ ≤ ∑ m ∈ Finset.Icc (R+1) (L-1),
        (latticeShellCapacity d m : ℝ)*(c*weight m) :=
      latticeWindowWeight_le x (R+1) (L-1) (by omega) _ (fun m _ => mul_nonneg hc (hw m))
    _ = _ := by
      simp only [latticeTailProfile, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring

private theorem norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (xs : List E) :
    ‖xs.sum‖ ≤ (xs.map (fun X => ‖X‖)).sum := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Actual removed local Hamiltonians consume finite geometry and local norm bounds. -/
theorem lattice_discarded_generator_bound {d L : ℕ}
    (edges : OrientedPairLedger (LatticeSite d L))
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R a b : ℕ) (c : ℝ) (weight : ℕ → ℝ) (hc : 0 ≤ c) (hw : ∀ m, 0 ≤ weight m)
    (hprofile : ∀ m ∈ Finset.Icc (R+1) (L-1), rationalDecay (m+1) a b ≤ weight m)
    (hB : ∀ e ∈ edges.edges, (B e).IsHermitian)
    (hBnorm : ∀ e ∈ edges.edges, ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b) :
    ‖((pairLedgerSources (latticeDiscardedLedger edges R) B).map Prod.snd).sum‖ ≤
      (L^d : ℕ)*c*latticeTailProfile d L R weight/2 := by
  let removed := latticeDiscardedLedger edges R
  have hrmem (e) (he : e ∈ removed.edges) : e ∈ edges.edges ∧ R < latticeDist e.1 e.2 :=
    (mem_latticeDiscardedLedger edges R e).mp he
  have hs : ∀ x y : LatticeSite d L,
      discardedKernel R c weight x y = discardedKernel R c weight y x := by
    intro x y
    simp only [discardedKernel, latticeDist_comm x y]
  have hq : ∀ x y : LatticeSite d L, 0 ≤ discardedKernel R c weight x y := by
    intro x y
    unfold discardedKernel
    split_ifs
    · exact mul_nonneg hc (hw _)
    · exact le_refl 0
  have hlocal : ∀ e ∈ removed.edges, ‖B e‖ ≤ discardedKernel R c weight e.1 e.2 := by
    intro e he
    have heR := (hrmem e he).2
    have hd := latticeDist_le_diameter e.1 e.2
    have hwin : latticeDist e.1 e.2 ∈ Finset.Icc (R+1) (L-1) :=
      Finset.mem_Icc.mpr ⟨by omega, hd⟩
    rw [discardedKernel, if_pos (Finset.mem_Icc.mp hwin)]
    exact (hBnorm e (hrmem e he).1).trans
      (mul_le_mul_of_nonneg_left (hprofile _ hwin) hc)
  have hinc : ∀ v, edgeIncident removed (fun e => ‖B e‖) v ≤
      c*latticeTailProfile d L R weight := fun v =>
    (edgeIncident_le_neighbor_sum removed _ (discardedKernel R c weight) hs hq hlocal v).trans
      (discardedKernel_neighbor_bound R c hc weight hw v)
  have hmass := edgeMass_le_incident removed (fun e => ‖B e‖)
    (c*latticeTailProfile d L R weight) hinc
  have hcard : Fintype.card (LatticeSite d L) = L^d := by
    simp only [LatticeSite, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ (((pairLedgerSources removed B).map Prod.snd).map (fun X => ‖X‖)).sum :=
      norm_list_sum_le _
    _ = ((pairLedgerSources removed B).map (fun z => ‖z.2‖)).sum := by
      simp only [List.map_map, Function.comp_def]
    _ = edgeMass removed (fun e => ‖B e‖) :=
      pairSources_norm_mass removed B (fun e he => hB e (hrmem e he).1)
    _ ≤ _ := by
      rw [hcard] at hmass
      simpa only [mul_assoc] using hmass

theorem lattice_truncation_generator_bound {d L : ℕ}
    (sites : List (LatticeSite d L)) (edges : OrientedPairLedger (LatticeSite d L))
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R a b : ℕ) (c : ℝ) (weight : ℕ → ℝ) (hc : 0 ≤ c) (hw : ∀ m, 0 ≤ weight m)
    (hprofile : ∀ m ∈ Finset.Icc (R+1) (L-1), rationalDecay (m+1) a b ≤ weight m)
    (hB : ∀ e ∈ edges.edges, (B e).IsHermitian)
    (hBnorm : ∀ e ∈ edges.edges, ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b) :
    ‖((combinedHamiltonianSources sites edges A B).map Prod.snd).sum -
      ((combinedHamiltonianSources sites (latticeCutoffLedger edges R) A B).map Prod.snd).sum‖ ≤
      (L^d : ℕ)*c*latticeTailProfile d L R weight/2 := by
  rw [combinedSources_truncation_eq]
  exact lattice_discarded_generator_bound edges B R a b c weight hc hw hprofile hB hBnorm

private theorem sum_skew {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (hxs : ∀ X ∈ xs, Xᴴ = -X) : xs.sumᴴ = -xs.sum := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    simp only [List.sum_cons, Matrix.conjTranspose_add, hxs X (by simp),
      ih (fun Y hY => hxs Y (by simp [hY])), neg_add]

/-- All real times, with full operator phase retained and no N-dependent domain. -/
theorem lattice_truncation_exp_bound {d L : ℕ}
    (sites : List (LatticeSite d L)) (edges : OrientedPairLedger (LatticeSite d L))
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R a b : ℕ) (c : ℝ) (weight : ℕ → ℝ) (hc : 0 ≤ c) (hw : ∀ m, 0 ≤ weight m)
    (hprofile : ∀ m ∈ Finset.Icc (R+1) (L-1), rationalDecay (m+1) a b ≤ weight m)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ edges.edges, (B e).IsHermitian)
    (hBnorm : ∀ e ∈ edges.edges, ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (t : ℝ) :
    ‖NormedSpace.exp (t • ((combinedHamiltonianSources sites edges A B).map Prod.snd).sum) -
      NormedSpace.exp (t • (List.map Prod.snd
        (combinedHamiltonianSources sites (latticeCutoffLedger edges R) A B)).sum)‖ ≤
      |t| * ((L^d : ℕ)*c*latticeTailProfile d L R weight/2) := by
  have hskew (ledger : OrientedPairLedger (LatticeSite d L))
      (hB' : ∀ e ∈ ledger.edges, (B e).IsHermitian) :
      ((combinedHamiltonianSources sites ledger A B).map Prod.snd).sumᴴ =
        -((combinedHamiltonianSources sites ledger A B).map Prod.snd).sum := by
    apply sum_skew
    intro X hX
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hX
    exact (combinedSources_spec sites ledger A B hA hB' z hz).2.2
  have hkept : ∀ e ∈ (latticeCutoffLedger edges R).edges, (B e).IsHermitian := by
    intro e he
    exact hB e ((mem_latticeCutoffLedger edges R e).mp he).1
  exact (TrotterNonquadraticResearch.skew_exp_lipschitz _ _ t
    (hskew edges hB) (hskew _ hkept)).trans
      (mul_le_mul_of_nonneg_left
        (lattice_truncation_generator_bound sites edges A B R a b c weight hc hw hprofile hB hBnorm)
        (abs_nonneg t))

#print axioms latticeCutoffLedger
#print axioms latticeDiscardedLedger
#print axioms mem_latticeCutoffLedger
#print axioms mem_latticeDiscardedLedger
#print axioms latticeCutoffLedger_sublist
#print axioms latticeDiscardedLedger_sublist
#print axioms latticeCutoffLedger_full
#print axioms latticeDiscardedLedger_full
#print axioms combinedSources_truncation_eq
#print axioms latticeTailProfile
#print axioms latticeTailProfile_full
#print axioms lattice_discarded_generator_bound
#print axioms lattice_truncation_generator_bound
#print axioms lattice_truncation_exp_bound
end TrotterLongRangeResearch
