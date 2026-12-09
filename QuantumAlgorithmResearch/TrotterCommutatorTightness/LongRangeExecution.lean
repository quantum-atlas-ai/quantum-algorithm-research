import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeRawBound
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSuzukiStages
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! The original supported source list consumes the actual recursive
execution theorem. Stage supports and incidence bounds are derived from
the signed tagged recursion, with no caller-supplied stage budget. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix TrotterNonquadraticResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

/-- All original positions, including repeated matrices and negative middle
stages, are charged in the actual word and its exact visit count. Only base
tensor supports and base incident norm sums are hypotheses. -/
theorem local_source_suzuki_execution
    (base : List (LocalSource V)) (k r : ℕ) (t localStrength : ℝ)
    (hlocal : 0 ≤ localStrength)
    (hsupport : ∀ z ∈ base, TensorSupported z.1 z.2)
    (hcard : ∀ z ∈ base, z.1.card ≤ 2)
    (hinc : ∀ v, (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum ≤ localStrength)
    (hskew : ∀ z ∈ base, z.2ᴴ = -z.2) (hr : 0 < r) :
    let p := 2*(k+1)
    let w := recursiveSuzukiWord (base.map Prod.snd) k t r
    w.prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      w.length = r*(2*base.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (base.map Prod.snd).sum)‖ ≤
        2^p*(p.factorial : ℝ)*(rho k)^(p+1)*(base.map (fun z => ‖z.2‖)).sum*
          localStrength^p*|t|^(p+1)/(r : ℝ)^p := by
  dsimp only
  let tags := localSourceStages base k
  let xs := recursiveSuzukiGenerators (base.map Prod.snd) k
  have hmap : tags.map Prod.snd = xs := localSourceStages_map_snd base k
  have hlen : xs.length=tags.length := by rw [← hmap,List.length_map]
  let e : Fin xs.length ≃ Fin tags.length := finCongr hlen
  let support : Fin xs.length → Finset V := fun i => (tags.get (e i)).1
  have hget (i : Fin xs.length) : xs.get i = (tags.get (e i)).2 := by
    simp only [List.get_eq_getElem]
    have hv : (e i).val=i.val := rfl
    simp only [hv]
    have htag : i.val < tags.length := by have := i.isLt; omega
    have hlookup := congrArg
      (fun ys : List (Matrix (V → Fin 2) (V → Fin 2) ℂ) => ys.getD i.val 0) hmap
    change (tags.map Prod.snd).getD i.val 0 = xs.getD i.val 0 at hlookup
    rw [List.getD_eq_getElem (tags.map Prod.snd) 0 (by simpa only [List.length_map] using htag),
      List.getElem_map,List.getD_eq_getElem xs 0 i.isLt] at hlookup
    exact hlookup.symm
  have hH : ∀ i, TensorSupported (support i) (xs.get i) := by
    intro i
    rw [hget]
    exact localSourceStages_supported base k hsupport _ (List.get_mem tags (e i))
  have hC : ∀ i, (support i).card ≤ 2 := by
    intro i
    exact localSourceStages_card base k hcard _ (List.get_mem tags (e i))
  have hI : ∀ v, (∑ i : Fin xs.length,
      if v ∈ support i then ‖xs.get i‖ else 0) ≤ rho k*localStrength := by
    intro v
    simp_rw [hget]
    calc
      _ = ∑ j : Fin tags.length, if v ∈ (tags.get j).1 then ‖(tags.get j).2‖ else 0 :=
        Equiv.sum_comp e (fun j => if v ∈ (tags.get j).1 then ‖(tags.get j).2‖ else 0)
      _ = (tags.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum :=
        sum_get_positions tags (fun z : LocalSource V => if v ∈ z.1 then ‖z.2‖ else 0)
      _ = rho k*(base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum :=
        localSourceStages_incident_mass_eq base k v
      _ ≤ _ := mul_le_mul_of_nonneg_left (hinc v) (rho_nonneg k)
  have hmass : suzukiMass xs = rho k*(base.map (fun z => ‖z.2‖)).sum := by
    rw [← hmap]
    simp only [suzukiMass,List.map_map,Function.comp_def]
    exact localSourceStages_total_mass_eq base k
  have hmatrices : ∀ X ∈ base.map Prod.snd, Xᴴ = -X := by
    intro X hX
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hX
    exact hskew z hz
  obtain ⟨hu,hl,he⟩ := recursive_suzuki_stage_locality_execution
    (base.map Prod.snd) k r t (rho k*localStrength)
    (mul_nonneg (rho_nonneg k) hlocal) hmatrices hr support hH hC hI
  refine ⟨hu,by simpa only [List.length_map] using hl,he.trans_eq ?_⟩
  let p := 2*(k+1)
  change 2^p*(p.factorial : ℝ)*suzukiMass xs*(rho k*localStrength)^p*|t|^(p+1)/(r : ℝ)^p = _
  rw [hmass,mul_pow,show (rho k)^(p+1)=(rho k)^p*rho k from pow_succ _ _]
  ring

/-- The same physical source, same word and same visits consume the rational
order-only rho majorant used by the resource selector. -/
theorem local_source_suzuki_execution_coarse
    (base : List (LocalSource V)) (k r : ℕ) (t localStrength : ℝ)
    (hlocal : 0 ≤ localStrength)
    (hsupport : ∀ z ∈ base, TensorSupported z.1 z.2)
    (hcard : ∀ z ∈ base, z.1.card ≤ 2)
    (hinc : ∀ v, (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum ≤ localStrength)
    (hskew : ∀ z ∈ base, z.2ᴴ = -z.2) (hr : 0 < r) :
    let p := 2*(k+1)
    let w := recursiveSuzukiWord (base.map Prod.snd) k t r
    w.prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      w.length = r*(2*base.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (base.map Prod.snd).sum)‖ ≤
        2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(base.map (fun z => ‖z.2‖)).sum*
          localStrength^p*|t|^(p+1)/(r : ℝ)^p := by
  dsimp only
  obtain ⟨hu,hl,he⟩ := local_source_suzuki_execution base k r t localStrength
    hlocal hsupport hcard hinc hskew hr
  refine ⟨hu,hl,he.trans ?_⟩
  let p := 2*(k+1)
  have hmass : 0 ≤ (base.map (fun z => ‖z.2‖)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg _
  have hpow : (rho k)^(p+1) ≤ (7/3 : ℝ)^(k*(p+1)) := by
    calc
      _ ≤ ((7/3 : ℝ)^k)^(p+1) := pow_le_pow_left₀ (rho_nonneg k) (rho_le k) _
      _ = _ := (pow_mul _ _ _).symm
  let rest : ℝ := 2^p*(p.factorial : ℝ)*(base.map (fun z => ‖z.2‖)).sum*
    localStrength^p*|t|^(p+1)/(r : ℝ)^p
  have hrest : 0 ≤ rest := by dsimp [rest]; positivity
  change 2^p*(p.factorial : ℝ)*(rho k)^(p+1)*(base.map (fun z => ‖z.2‖)).sum*
    localStrength^p*|t|^(p+1)/(r : ℝ)^p ≤ _
  calc
    _ = (rho k)^(p+1)*rest := by dsimp [rest]; ring
    _ ≤ (7/3 : ℝ)^(k*(p+1))*rest := mul_le_mul_of_nonneg_right hpow hrest
    _ = _ := by dsimp [rest]; ring

#print axioms local_source_suzuki_execution
#print axioms local_source_suzuki_execution_coarse
end TrotterLongRangeResearch
