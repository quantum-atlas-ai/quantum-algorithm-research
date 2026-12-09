import QuantumAlgorithmResearch.CouplingWarmStart.ClassicalExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ENNReal
set_option autoImplicit false
namespace CouplingWarmStartClassicalExecutionRegression

/-- Occupation at the last listed neighbor must block an insertion. -/
theorem last_neighbor_blocks :
    hcListRawUpdate (0 : Fin 3) [1,2] true ![false,false,true]=![false,false,true] := by
  funext i
  fin_cases i <;> decide

/-- A false coin clears a previously occupied free site. -/
theorem false_coin_deletes :
    hcListRawUpdate (0 : Fin 3) [1,2] false ![true,false,false]=![false,false,false] := by
  funext i
  fin_cases i <;> decide

/-- The direct list operation is meaningful on every raw bitstring, including
illegal ones; a blocked occupied selected bit is cleared rather than retained. -/
theorem illegal_blocked_selected_clears :
    hcListRawUpdate (0 : Fin 2) [1] true ![true,true]=![false,true] := by
  funext i
  fin_cases i <;> decide

/-- Exact empty initialization and zero cost, without enumeration input. -/
theorem actual_zero_steps {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h : ℕ) :
    hcListPreheatRun G Ls hmem hn a d h 0=PMF.pure (hcEmpty G,0) := rfl

private theorem marginal_point {A : Type} (p : CostedLaw A) (a : A) :
    (p.map Prod.fst) a=Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1=a) := by
  classical
  rw [PMF.map_apply]
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation]
  apply tsum_congr
  intro x
  by_cases h : x.1=a
  · simp [h]
  · simp [h,Ne.symm h]

private theorem finite_map_real {A B : Type} [Fintype A] [DecidableEq B]
    (p : PMF A) (g : A → B) (b : B) :
    ((p.map g) b).toReal=∑ a : A,if b=g a then (p a).toReal else 0 := by
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  · intro a _
    split_ifs
    · exact p.apply_ne_top a
    · simp

private theorem finite_bind_real {A B : Type} [Fintype A]
    (p : PMF A) (f : A → PMF B) (b : B) :
    ((p.bind f) b).toReal=∑ a : A,(p a).toReal*(f a b).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

private theorem initial_law {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h : ℕ) :
    hcListPreheatLaw G Ls hmem hn a d h 0=PMF.pure (hcEmpty G) := by
  simp [hcListPreheatLaw,hcListPreheatRun,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,PMF.pure_map]

private theorem one_step_law {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h : ℕ) :
    hcListPreheatLaw G Ls hmem hn a d h 1=
      ((hcFiniteSeedRun n hn a d h).map Prod.fst).map
        (fun s => hcListUpdate G s.1 (Ls s.1) (hmem s.1) s.2 (hcEmpty G)) := by
  rw [show 1=0+1 from rfl,hcListPreheatLaw_succ,initial_law,PMF.pure_bind]

private theorem two_step_law {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h : ℕ) :
    hcListPreheatLaw G Ls hmem hn a d h 2=
      ((hcFiniteSeedRun n hn a d h).map Prod.fst).bind (fun s =>
        ((hcFiniteSeedRun n hn a d h).map Prod.fst).map (fun t =>
          hcListUpdate G t.1 (Ls t.1) (hmem t.1) t.2
            (hcListUpdate G s.1 (Ls s.1) (hmem s.1) s.2 (hcEmpty G)))) := by
  rw [hcListPreheatLaw_succ,one_step_law,PMF.bind_map]
  rfl

private abbrev singleGraph : SimpleGraph (Fin 1) := ⊥
private def singleLs (_ : Fin 1) : List (Fin 1) := []
private theorem single_mem (v w : Fin 1) : w∈singleLs v ↔ singleGraph.Adj v w := by
  simp [singleLs,singleGraph]
private def singleOccupied : HCConfig singleGraph := ⟨![true],by simp [hcLegal,singleGraph]⟩

/-- Actual fresh selector/coin law, raw list update, and empty start yield
1/8 occupied mass, without using the old transition matrix or e. -/
theorem singleton_one_step_true :
    (hcListPreheatLaw singleGraph singleLs single_mem (by decide) 1 5 3 1
      singleOccupied).toReal=1/8 := by
  rw [one_step_law,finite_map_real]
  simp_rw [marginal_point,hcFiniteSeedRun_mass]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,
    hcFiniteSeedWeight,hcSelectorProbability_formula,hcSelectorReject,
    hcDyadicCoinMass_formula 1 5 3 (by decide) (by decide),
    hcDyadicProbability,hcDyadicThreshold,hcListUpdate,hcListRawUpdate,
    singleGraph,singleLs,singleOccupied,hcEmpty,funext_iff,Fin.forall_fin_one]

/-- n=1 selector takes no random bits; all r stages still pay fresh h-bit
coins. This counts bits only, not neighbor tests or host time. -/
theorem singleton_preheat_bits (a d h r : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy
      (hcListPreheatRun singleGraph singleLs single_mem (by decide) a d h r) (r*h) := by
  simpa using hcListPreheatRun_bit_bound singleGraph singleLs single_mem (by decide) a d h r

private abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤
private def edgeLs (v : Fin 2) : List (Fin 2) := if v=0 then [1] else [0]
private theorem edge_mem (v w : Fin 2) : w∈edgeLs v ↔ edgeGraph.Adj v w := by
  fin_cases v <;> fin_cases w <;> decide
private def edgeLeft : HCConfig edgeGraph := ⟨![true,false],by decide⟩
private def edgeRight : HCConfig edgeGraph := ⟨![false,true],by decide⟩

/-- Two sequential fresh seeds give a different law than reusing the same
seed. This expands actual binds/maps and direct list updates, never the old
classical transition kernel or an independent-set numbering. -/
theorem edge_two_steps_empty :
    (hcListPreheatLaw edgeGraph edgeLs edge_mem (by decide) 1 5 3 2
      (hcEmpty edgeGraph)).toReal=105/128 := by
  rw [two_step_law,finite_bind_real]
  simp_rw [finite_map_real,marginal_point,hcFiniteSeedRun_mass]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,
    hcFiniteSeedWeight,hcSelectorProbability_formula,hcSelectorReject,
    hcDyadicCoinMass_formula 1 5 3 (by decide) (by decide),
    hcDyadicProbability,hcDyadicThreshold,hcListUpdate,hcListRawUpdate,
    edgeLs,hcEmpty,funext_iff,Fin.forall_fin_two]

theorem edge_two_steps_left :
    (hcListPreheatLaw edgeGraph edgeLs edge_mem (by decide) 1 5 3 2
      edgeLeft).toReal=23/256 := by
  rw [two_step_law,finite_bind_real]
  simp_rw [finite_map_real,marginal_point,hcFiniteSeedRun_mass]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,
    hcFiniteSeedWeight,hcSelectorProbability_formula,hcSelectorReject,
    hcDyadicCoinMass_formula 1 5 3 (by decide) (by decide),
    hcDyadicProbability,hcDyadicThreshold,hcListUpdate,hcListRawUpdate,
    edgeLs,edgeLeft,hcEmpty,funext_iff,Fin.forall_fin_two]

theorem edge_two_steps_right :
    (hcListPreheatLaw edgeGraph edgeLs edge_mem (by decide) 1 5 3 2
      edgeRight).toReal=23/256 := by
  rw [two_step_law,finite_bind_real]
  simp_rw [finite_map_real,marginal_point,hcFiniteSeedRun_mass]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,
    hcFiniteSeedWeight,hcSelectorProbability_formula,hcSelectorReject,
    hcDyadicCoinMass_formula 1 5 3 (by decide) (by decide),
    hcDyadicProbability,hcDyadicThreshold,hcListUpdate,hcListRawUpdate,
    edgeLs,edgeRight,hcEmpty,funext_iff,Fin.forall_fin_two]

end CouplingWarmStartClassicalExecutionRegression
