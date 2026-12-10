import QuantumAlgorithmResearch.CouplingWarmStart.NativeGraph
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw


/-! Actual neighbor-list preheat from the empty bit configuration. The
execution never takes an independent-set numbering or stationary table.
Its cost ledger counts fresh random bits, not RAM or Python bit-time. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Direct finite neighbor-list test and one selected-bit write. -/
def hcListRawUpdate (v : Fin n) (neighbors : List (Fin n)) (b : Bool) (x : Reg n) : Reg n :=
  Function.update x v (b && neighbors.all (fun w => !(x w)))

theorem hcListRawUpdate_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (neighbors : List (Fin n)) (hmem : ∀ w,w∈neighbors ↔ G.Adj v w)
    (b : Bool) (x : Reg n) : hcListRawUpdate v neighbors b x=hcRawUpdate G v b x := by
  have hf : neighbors.all (fun w => !(x w))=hcFreeBit G v x := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,Bool.not_eq_true',hcFreeBit,decide_eq_true_eq,hcFree]
    constructor
    · intro h w hw
      exact h w ((hmem w).mpr hw)
    · intro h w hw
      exact h w ((hmem w).mp hw)
  simp only [hcListRawUpdate,hcRawUpdate,hf]

/-- Proof erasure leaves exactly the list test and bit write above. -/
def hcListUpdate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (neighbors : List (Fin n)) (hmem : ∀ w,w∈neighbors ↔ G.Adj v w)
    (b : Bool) (x : HCConfig G) : HCConfig G :=
  ⟨hcListRawUpdate v neighbors b x.val,by
    rw [hcListRawUpdate_eq G v neighbors hmem]
    exact hcRawUpdate_legal G v b x.val x.property⟩

theorem hcListUpdate_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (neighbors : List (Fin n)) (hmem : ∀ w,w∈neighbors ↔ G.Adj v w)
    (b : Bool) (x : HCConfig G) : hcListUpdate G v neighbors hmem b x=hcUpdate G v b x := by
  apply Subtype.ext
  exact hcListRawUpdate_eq G v neighbors hmem b x.val

/-- Every stage samples fresh selector and coin bits after the actual prior
state. Both incurred costs are retained, including selector timeouts. -/
noncomputable def hcListPreheatRun (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h : ℕ) : ℕ → CostedLaw (HCConfig G)
  | 0 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret (hcEmpty G)
  | r+1 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind (hcListPreheatRun G Ls hmem hn a d h r) (fun x =>
      (hcFiniteSeedRun n hn a d h).map (fun z =>
        (hcListUpdate G z.1.1 (Ls z.1.1) (hmem z.1.1) z.1.2 x,z.2)))

theorem hcListPreheatRun_bit_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy (hcListPreheatRun G Ls hmem hn a d h r)
      (r*(h*Nat.clog 2 n+h)) := by
  induction r with
  | zero => exact Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.boundedBy_ret _ _
  | succ r ih =>
    rw [hcListPreheatRun,Nat.succ_mul]
    apply Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy.bind ih
    intro x z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hcFiniteSeedRun_bit_bound n hn a d h y hy

private theorem preheat_event_point {A : Type} (p : PMF A) (a : A) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z=a)=p a := by
  classical
  simp [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation]

private theorem preheat_outcome_point {A : Type} (p : CostedLaw A) (a : A) :
    p.map Prod.fst a=Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1=a) := by
  rw [← preheat_event_point (p.map Prod.fst) a,Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]

private theorem preheat_outcome_bind {A B : Type} (p : CostedLaw A) (f : A → CostedLaw B) :
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind p f).map Prod.fst=(p.map Prod.fst).bind (fun a => (f a).map Prod.fst) := by
  simp [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge,PMF.map_bind,PMF.bind_map,
    PMF.map_comp,Function.comp_def]

/-- The finite marginal forgets only the retained bit ledger, not any failed
selector mass. Its state is still the directly updated legal bit string. -/
noncomputable def hcListPreheatLaw (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) : PMF (HCConfig G) :=
  (hcListPreheatRun G Ls hmem hn a d h r).map Prod.fst

private theorem preheat_bind_real {A B : Type} [Fintype A]
    (p : PMF A) (f : A → PMF B) (b : B) :
    (p.bind f b).toReal=∑ a, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

private theorem preheat_map_real {A B : Type} [Fintype A] [DecidableEq B]
    (p : PMF A) (f : A → B) (b : B) :
    (p.map f b).toReal=∑ a, if b=f a then (p a).toReal else 0 := by
  classical
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [apply_ite,ENNReal.toReal_zero]
  · intro a _
    split_ifs
    · exact p.apply_ne_top a
    · simp

theorem hcListPreheatLaw_succ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) :
    hcListPreheatLaw G Ls hmem hn a d h (r+1)=
      (hcListPreheatLaw G Ls hmem hn a d h r).bind (fun x =>
        ((hcFiniteSeedRun n hn a d h).map Prod.fst).map (fun s =>
          hcListUpdate G s.1 (Ls s.1) (hmem s.1) s.2 x)) := by
  simp only [hcListPreheatLaw,hcListPreheatRun,preheat_outcome_bind,
    PMF.map_comp,Function.comp_def]

private theorem preheat_transition_real {N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h : ℕ) (x : HCConfig G) (i : Fin N) :
    (((hcFiniteSeedRun n hn a d h).map Prod.fst).map (fun s =>
      hcListUpdate G s.1 (Ls s.1) (hmem s.1) s.2 x) (e i)).toReal=
        hcFiniteMarginal G e hn a d h i (e.symm x) := by
  rw [preheat_map_real]
  simp only [hcFiniteMarginal,grandMarginal,hcEncodedUpdate,Equiv.apply_symm_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [preheat_outcome_point,hcFiniteSeedRun_mass,hcListUpdate_eq]
  have he : e i=hcUpdate G s.1 s.2 x ↔ i=e.symm (hcUpdate G s.1 s.2 x) := by
    constructor
    · intro hi
      rw [← hi,Equiv.symm_apply_apply]
    · intro hi
      rw [hi,Equiv.apply_symm_apply]
  simp only [he]

/-- The direct bit execution has exactly the old source preheat law in any
proof-only numbering e. No execution function above accepts e or its inverse. -/
theorem hcListPreheatLaw_eq_classical {N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) (i : Fin N) :
    (hcListPreheatLaw G Ls hmem hn a d h r (e i)).toReal=
      classicalRun (fun _ => hcFiniteMarginal G e hn a d h)
        (classicalPointMass (e.symm (hcEmpty G))) r i := by
  induction r generalizing i with
  | zero =>
    have he : e i=hcEmpty G ↔ i=e.symm (hcEmpty G) := by
      constructor
      · intro hi
        rw [← hi,Equiv.symm_apply_apply]
      · intro hi
        rw [hi,Equiv.apply_symm_apply]
    simp [hcListPreheatLaw,hcListPreheatRun,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,PMF.pure_map,
      PMF.pure_apply,classicalPointMass,he]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [hcListPreheatLaw_succ,preheat_bind_real]
    rw [← e.sum_comp]
    simp_rw [preheat_transition_real G e Ls hmem hn,Equiv.symm_apply_apply]
    simp only [classicalRun_succ,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih j]
    ring

end QuantumAlgorithmResearch.CouplingWarmStart
