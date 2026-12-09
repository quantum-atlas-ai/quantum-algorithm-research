import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeGlobalClean
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeDoubledLattice
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEnvelopeSelection
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeLogExpDecay
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeAutomaticDecayPrecision
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitLabels

/-! The actual automatically selected original lattice word, simulated on the
doubled clean register. Local clean implementation contracts remain explicit;
the old ideal-word error is proved from the original Hermitian source data. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The real configuration equivalence between the library's Fin 2 logical
sites and the Boolean clean-register representation. It introduces no phase. -/
def latticeFin2BoolEquiv (S : Type*) : (S → Fin 2) ≃ (S → Bool) where
  toFun x := fun s => boolEquivFin2.symm (x s)
  invFun x := fun s => boolEquivFin2 (x s)
  left_inv x := by funext s; simp
  right_inv x := by funext s; simp

def doubledCleanConfig (d L : ℕ) (x : LatticeSite d L → Fin 2) :
    LatticeSite d (2*L) → Bool :=
  globalCleanBits doubledSite (latticeFin2BoolEquiv (LatticeSite d L) x)

theorem doubledCleanConfig_injective (d L : ℕ) :
    Function.Injective (doubledCleanConfig d L) :=
  (globalCleanBits_injective doubledSite (doubledSite_injective d L)).comp
    (latticeFin2BoolEquiv (LatticeSite d L)).injective

def doubledCleanInput (d L : ℕ) :
    Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d L → Fin 2) ℂ :=
  fun p x => if p=doubledCleanConfig d L x then 1 else 0

/-- This is the existing site-map clean input with only its logical columns
reindexed by the actual Fin2/Bool equivalence, not a new embedding convention. -/
theorem doubledCleanInput_reindex (d L : ℕ) :
    doubledCleanInput d L = Matrix.reindex (Equiv.refl (LatticeSite d (2*L) → Bool))
      (latticeFin2BoolEquiv (LatticeSite d L)).symm
      (globalCleanInput (doubledSite (d := d) (L := L))) := by
  ext p x
  simp [Matrix.reindex_apply,Matrix.submatrix_apply,doubledCleanInput,doubledCleanConfig,
    globalCleanInput]

theorem doubledCleanConfig_data (d L : ℕ) (x : LatticeSite d L → Fin 2)
    (i : LatticeSite d L) :
    doubledCleanConfig d L x (doubledSite i)=boolEquivFin2.symm (x i) := by
  exact globalCleanBits_data doubledSite (doubledSite_injective d L)
    (latticeFin2BoolEquiv (LatticeSite d L) x) i

theorem doubledCleanInput_isometry (d L : ℕ) :
    (doubledCleanInput d L)ᴴ*doubledCleanInput d L=1 := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,doubledCleanInput]
  simp [Matrix.one_apply,(doubledCleanConfig_injective d L).eq_iff,eq_comm]

theorem doubledCleanInput_norm (d L : ℕ) : ‖doubledCleanInput d L‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (doubledCleanInput d L)
  rw [doubledCleanInput_isometry,norm_one] at h
  nlinarith [norm_nonneg (doubledCleanInput d L)]

def doubledVisitOperation {d L : ℕ}
    (hs : List (Matrix (LatticeSite d L → Fin 2) (LatticeSite d L → Fin 2) ℂ))
    (t : ℝ) (r : ℕ) (v : SuzukiVisit hs.length) :
    Matrix (LatticeSite d L → Fin 2) (LatticeSite d L → Fin 2) ℂ :=
  NormedSpace.exp ((visitTime t r v) • hs.get v.origin)

theorem doubledVisitOperation_same_word {d L : ℕ}
    (hs : List (Matrix (LatticeSite d L → Fin 2) (LatticeSite d L → Fin 2) ℂ))
    (k : ℕ) (t : ℝ) (r : ℕ) :
    globalChronologicalMatrix (chronologicalVisits hs.length k r)
      (doubledVisitOperation hs t r)=(recursiveSuzukiWord hs k t r).prod := by
  have h := chronologicalVisits_operation hs k t r
  simpa only [globalChronologicalMatrix,doubledVisitOperation,operation_eq_prod] using! h

/-- R, r, the true original visit list, and the full-Hamiltonian comparison
are all obtained from the existing envelope selector and its actual theorem. -/
theorem doubled_envelope_clean_simulation
    (d L a b k : ℕ) (upper : ℕ → ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hsound : ∀ base, 0 < base → rationalDecay base a b ≤ (upper base : ℝ))
    (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let hs := (actualLatticeSources d L R A B).map Prod.snd
    let visits := chronologicalVisits hs.length k r
    ∀ C : SuzukiVisit hs.length → Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d (2*L) → Bool) ℂ,
    ∀ η : SuzukiVisit hs.length → ℝ,
      (∀ v ∈ visits, C v ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ) →
      (∀ v ∈ visits, ‖C v*doubledCleanInput d L-
        doubledCleanInput d L*doubledVisitOperation hs (t : ℝ) r v‖ ≤ η v) →
      R ≤ L-1 ∧ 0 < r ∧
        globalChronologicalMatrix visits C ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ ∧
        ‖globalChronologicalMatrix visits C*doubledCleanInput d L-
          doubledCleanInput d L*NormedSpace.exp ((t : ℝ) •
            ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
          2*(delta : ℝ)/3+(visits.map η).sum := by
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let hs := (actualLatticeSources d L R A B).map Prod.snd
  let visits := chronologicalVisits hs.length k r
  change ∀ C : SuzukiVisit hs.length → _, ∀ η : SuzukiVisit hs.length → ℝ, _
  intro C η hC herr
  have hi := envelope_lattice_simulation d L a b k upper hnonneg hsound c t delta hc hd
    A B hA hB hAnorm hBnorm
  change R ≤ L-1 ∧ 0 < r ∧ _ at hi
  have hsub (e) (he : e ∈ pairSeq d L R) : e ∈ pairSeq d L (L-1) := by
    have h := (mem_pairSeq R e.1 e.2).mp he
    exact (mem_pairSeq (L-1) e.1 e.2).mpr ⟨h.1,h.2.trans hi.1⟩
  have hskew (v : SuzukiVisit hs.length) : (hs.get v.origin)ᴴ= -hs.get v.origin := by
    have hm := List.get_mem hs v.origin
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    rw [← he]
    exact (actualLatticeSources_spec d L R A B hA (fun e he => hB e (hsub e he)) z hz).2.2
  have hU (v : SuzukiVisit hs.length) (_hv : v ∈ visits) :
      doubledVisitOperation hs (t : ℝ) r v ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ :=
    general_trotter_exp_unitary (hs.get v.origin) (visitTime (t : ℝ) r v) (hskew v)
  have hideal : ‖globalChronologicalMatrix visits (doubledVisitOperation hs (t : ℝ) r)-
      NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
      2*(delta : ℝ)/3 := by
    rw [doubledVisitOperation_same_word]
    exact hi.2.2.2.2
  have ht := globalClean_chronological_target_error visits (doubledCleanInput d L)
    (doubledCleanInput_norm d L).le C (doubledVisitOperation hs (t : ℝ) r) η
    (NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum))
    (2*(delta : ℝ)/3) hC hU herr hideal
  exact ⟨hi.1,hi.2.1,globalChronologicalMatrix_unitary visits C hC,by simpa only [add_comm] using ht⟩

/-- The current logarithmic envelope and its automatic precision select the
same original visits; neither R/r nor the ideal full-target error are inputs. -/
theorem doubled_logexp_selected_clean_simulation
    (d L a b k : ℕ) (hb : 0 < b) (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b) :
    let w := automaticDecayBits d L c t delta
    let upper := fun m => logExpDecayUpper m a b w
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let hs := (actualLatticeSources d L R A B).map Prod.snd
    let visits := chronologicalVisits hs.length k r
    ∀ C : SuzukiVisit hs.length → Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d (2*L) → Bool) ℂ,
    ∀ η : SuzukiVisit hs.length → ℝ,
      (∀ v ∈ visits, C v ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ) →
      (∀ v ∈ visits, ‖C v*doubledCleanInput d L-
        doubledCleanInput d L*doubledVisitOperation hs (t : ℝ) r v‖ ≤ η v) →
      R ≤ L-1 ∧ 0 < r ∧
        globalChronologicalMatrix visits C ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ ∧
        ‖globalChronologicalMatrix visits C*doubledCleanInput d L-
          doubledCleanInput d L*NormedSpace.exp ((t : ℝ) •
            ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
          2*(delta : ℝ)/3+(visits.map η).sum :=
  doubled_envelope_clean_simulation d L a b k
    (fun m => logExpDecayUpper m a b (automaticDecayBits d L c t delta))
    (fun m hm => logExpDecayUpper_nonneg m a b _ hm hb)
    (fun m hm => logExpDecayUpper_sound m a b _ hm hb)
    c t delta hc hd A B hA hB hAnorm hBnorm

/-- A separately paid physical input encoder can be conjugated around the
encoded simulation. This lemma does not claim any particular encoder route. -/
theorem globalClean_encoder_conjugation
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (J0 J2 : Matrix Y X ℂ) (R C : Matrix Y Y ℂ) (T : Matrix X X ℂ) (η : ℝ)
    (hR : R ∈ Matrix.unitaryGroup Y ℂ) (hencode : R*J0=J2)
    (herr : ‖C*J2-J2*T‖ ≤ η) :
    ‖Rᴴ*C*R*J0-J0*T‖ ≤ η := by
  have hRR : Rᴴ*R=1 := by simpa only [Matrix.star_eq_conjTranspose] using hR.1
  have hRJ : Rᴴ*J2=J0 := by rw [← hencode,← Matrix.mul_assoc,hRR,Matrix.one_mul]
  have he : Rᴴ*C*R*J0-J0*T=Rᴴ*(C*J2-J2*T) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc Rᴴ J2 T,hRJ]
    simp only [Matrix.mul_assoc,hencode]
  have hn : ‖Rᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one hR
  rw [he]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hn)).trans herr

#print axioms latticeFin2BoolEquiv
#print axioms doubledCleanConfig
#print axioms doubledCleanConfig_injective
#print axioms doubledCleanInput
#print axioms doubledCleanInput_reindex
#print axioms doubledCleanConfig_data
#print axioms doubledCleanInput_isometry
#print axioms doubledCleanInput_norm
#print axioms doubledVisitOperation
#print axioms doubledVisitOperation_same_word
#print axioms doubled_envelope_clean_simulation
#print axioms doubled_logexp_selected_clean_simulation
#print axioms globalClean_encoder_conjugation
end TrotterLongRangeResearch
