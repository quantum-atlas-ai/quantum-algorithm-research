import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeSuzukiPath
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler

/-! Source-position visits of the original uncompressed Suzuki execution.
The head of a path is the outermost branch; neither equal matrices nor zero
values remove positions. The empty wrapper bypasses all recursive expansion. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

structure SuzukiVisit (m : ℕ) where
  path : List (Fin 5)
  backwardHalf : Bool
  origin : Fin m
  deriving DecidableEq

def prependVisit {m : ℕ} (b : Fin 5) (v : SuzukiVisit m) : SuzukiVisit m :=
  { v with path := b::v.path }

def stageVisits (m : ℕ) : ℕ → List (SuzukiVisit m)
  | 0 => (List.finRange m).map (fun i => ⟨[],false,i⟩) ++
      (List.finRange m).reverse.map (fun i => ⟨[],true,i⟩)
  | k+1 => (List.finRange 5).flatMap (fun b => (stageVisits m k).map (prependVisit b))

theorem stageVisits_path_length (m k : ℕ) (v : SuzukiVisit m) (hv : v ∈ stageVisits m k) :
    v.path.length=k := by
  induction k generalizing v with
  | zero =>
    rcases List.mem_append.mp hv with hv | hv
    all_goals obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; rfl
  | succ k ih =>
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    simpa only [prependVisit,List.length_cons] using congrArg Nat.succ (ih u hu)

theorem stageVisits_length (m k : ℕ) : (stageVisits m k).length=2*m*5^k := by
  induction k with
  | zero =>
    simp only [stageVisits,List.length_append,List.length_map,List.length_reverse,
      List.length_finRange,pow_zero,mul_one]
    omega
  | succ k ih =>
    have hfive : List.finRange 5=[0,1,2,3,4] := by decide
    simp only [stageVisits,hfive,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_map,ih,pow_succ]
    ring

theorem stageVisits_zero (k : ℕ) : stageVisits 0 k=[] := by
  exact List.eq_nil_of_length_eq_zero (by rw [stageVisits_length]; simp)

def visitGenerator {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (v : SuzukiVisit hs.length) : Matrix I I ℂ :=
  (truePathCoefficient v.path/2) • hs.get v.origin

/-- Exact matrix projection preserves every signed branch and half-word position. -/
theorem stageVisits_map_generator {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k : ℕ) :
    (stageVisits hs.length k).map (visitGenerator hs)=recursiveSuzukiGenerators hs k := by
  induction k with
  | zero =>
    have hid : (List.finRange hs.length).map hs.get=hs := by
      rw [← List.ofFn_eq_map,List.ofFn_get]
    simp only [stageVisits,List.map_append,List.map_map,Function.comp_def,
      visitGenerator,truePathCoefficient]
    have hf : (fun i : Fin hs.length => (1/2 : ℝ) • hs.get i)=
        (fun X => (1/2 : ℝ) • X) ∘ hs.get := rfl
    rw [hf,← List.map_map,hid]
    rw [List.map_reverse,← List.map_map,hid]
    simp only [recursiveSuzukiGenerators,List.map_reverse]
  | succ k ih =>
    have hbranch (b : Fin 5) :
        ((stageVisits hs.length k).map (prependVisit b)).map (visitGenerator hs)=
          (recursiveSuzukiGenerators hs k).map (fun X => suzukiBranchCoefficient k b • X) := by
      calc
        _ = ((stageVisits hs.length k).map (visitGenerator hs)).map
            (fun X => suzukiBranchCoefficient k b • X) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro v hv
          dsimp only [Function.comp_def,visitGenerator,prependVisit]
          rw [truePathCoefficient,stageVisits_path_length hs.length k v hv,smul_smul]
          congr 1
          ring
        _ = _ := by rw [ih]
    have hfive : List.finRange 5=[0,1,2,3,4] := by decide
    simp only [stageVisits,hfive,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,hbranch]
    simp [suzukiBranchCoefficient,recursiveSuzukiGenerators]

def originalVisits (m k r : ℕ) : List (SuzukiVisit m) :=
  if m=0 ∨ r=0 then [] else (List.replicate r (stageVisits m k)).flatten

theorem originalVisits_eq_raw_repeat (m k r : ℕ) :
    originalVisits m k r=(List.replicate r (stageVisits m k)).flatten := by
  by_cases hm : m=0
  · subst m
    simp [originalVisits,stageVisits_zero]
  · by_cases hr : r=0
    · subst r
      simp [originalVisits]
    · simp only [originalVisits,hm,hr,or_self,if_false]

theorem originalVisits_empty (m k r : ℕ) (h : m=0 ∨ r=0) :
    originalVisits m k r=[] := by simp only [originalVisits,if_pos h]

theorem originalVisits_length (m k r : ℕ) :
    (originalVisits m k r).length=r*(2*m*5^k) := by
  rw [originalVisits_eq_raw_repeat]
  simp only [List.length_flatten,List.map_replicate,stageVisits_length,
    List.sum_replicate,nsmul_eq_mul]
  norm_cast

theorem originalVisits_path_length (m k r : ℕ) (v : SuzukiVisit m)
    (hv : v ∈ originalVisits m k r) : v.path.length=k := by
  rw [originalVisits_eq_raw_repeat] at hv
  obtain ⟨xs,hxs,hv⟩ := List.mem_flatten.mp hv
  have he := List.eq_of_mem_replicate hxs
  rw [he] at hv
  exact stageVisits_path_length m k v hv

def visitTime {m : ℕ} (t : ℝ) (r : ℕ) (v : SuzukiVisit m) : ℝ :=
  t/(2*(r : ℝ))*truePathCoefficient v.path

theorem visitTime_smul {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (t : ℝ) (r : ℕ) (v : SuzukiVisit hs.length) :
    (visitTime t r v) • hs.get v.origin=(t/(r : ℝ)) • visitGenerator hs v := by
  simp only [visitTime,visitGenerator,smul_smul]
  congr 1
  ring

/-- The finite-provider target is the same original exponential at every visit,
for arbitrary real time and every r, including its empty r=0 execution. -/
theorem originalVisits_word {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k : ℕ) (t : ℝ) (r : ℕ) :
    (originalVisits hs.length k r).map
      (fun v => NormedSpace.exp ((visitTime t r v) • hs.get v.origin))=
      recursiveSuzukiWord hs k t r := by
  simp_rw [visitTime_smul]
  rw [originalVisits_eq_raw_repeat]
  simp only [List.map_flatten,List.map_replicate,recursiveSuzukiWord]
  rw [show (fun v : SuzukiVisit hs.length =>
      NormedSpace.exp ((t/(r : ℝ)) • visitGenerator hs v))=
      (fun X => NormedSpace.exp ((t/(r : ℝ)) • X)) ∘ visitGenerator hs from rfl,
    ← List.map_map,stageVisits_map_generator]

def chronologicalVisits (m k r : ℕ) : List (SuzukiVisit m) := (originalVisits m k r).reverse

theorem chronologicalVisits_reverse_word {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k : ℕ) (t : ℝ) (r : ℕ) :
    ((chronologicalVisits hs.length k r).map
      (fun v => NormedSpace.exp ((visitTime t r v) • hs.get v.origin))).reverse=
      recursiveSuzukiWord hs k t r := by
  rw [chronologicalVisits,List.map_reverse,List.reverse_reverse,originalVisits_word]

/-- The repository's chronological operation convention reverses its input
under List.prod, recovering exactly the same original Suzuki execution. -/
theorem chronologicalVisits_operation {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k : ℕ) (t : ℝ) (r : ℕ) :
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler.operation
      (fun v => NormedSpace.exp ((visitTime t r v) • hs.get v.origin))
      (chronologicalVisits hs.length k r)=(recursiveSuzukiWord hs k t r).prod := by
  rw [QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler.operation_eq_prod,
    chronologicalVisits,List.reverse_reverse,originalVisits_word]

#print axioms SuzukiVisit
#print axioms prependVisit
#print axioms stageVisits
#print axioms stageVisits_path_length
#print axioms stageVisits_length
#print axioms stageVisits_zero
#print axioms visitGenerator
#print axioms stageVisits_map_generator
#print axioms originalVisits
#print axioms originalVisits_eq_raw_repeat
#print axioms originalVisits_empty
#print axioms originalVisits_length
#print axioms originalVisits_path_length
#print axioms visitTime
#print axioms visitTime_smul
#print axioms originalVisits_word
#print axioms chronologicalVisits
#print axioms chronologicalVisits_reverse_word
#print axioms chronologicalVisits_operation
end TrotterLongRangeResearch
