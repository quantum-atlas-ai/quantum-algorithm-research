import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteSemantics
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelLayout
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual emitter positions and workspace of a graph site word -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open Matrix
open scoped BigOperators Classical

/-- Python site_word's work count; label retries may reserve extra unused work. -/
def siteWorkCount (degree : ℕ) : ℕ := max 3 (degree - 1)

def siteWire (n q degree : ℕ) (site : Fin n) (i : Fin 9) : Fin (compilerQubits n q degree) :=
  ⟨if i.val < 2 then 2 * site.val + i.val else 2 * n + (i.val - 2), by
    have hs := site.isLt
    have hi := i.isLt
    have hwork : 3 ≤ compilerWorkCount q degree := by unfold compilerWorkCount; omega
    unfold compilerQubits
    split_ifs <;> omega⟩

def siteHigh (n q degree : ℕ) (j : Fin n) : Fin (compilerQubits n q degree) :=
  ⟨2 * j.val + 1, by have hj := j.isLt; unfold compilerQubits; omega⟩

def siteWork (n q degree : ℕ) : List (Fin (compilerQubits n q degree)) :=
  (compilerWork n q degree).take (siteWorkCount degree)

def compilerSiteWord (n q degree : ℕ) (site : Fin n) (neighbours : List (Fin n)) : List FiniteGateCode :=
  siteWord (siteWire n q degree site) (neighbours.map (siteHigh n q degree)) (siteWork n q degree)

theorem siteWire_injective (n q degree : ℕ) (site : Fin n) : Function.Injective (siteWire n q degree site) := by
  intro i j hij
  apply Fin.ext
  have he := congrArg Fin.val hij
  have hs := site.isLt
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [siteWire] at he
  split_ifs at he <;> omega

private theorem siteHigh_injective (n q degree : ℕ) : Function.Injective (siteHigh n q degree) := by
  intro i j hij
  apply Fin.ext
  have he := congrArg Fin.val hij
  dsimp only [siteHigh] at he
  omega

theorem siteWork_length (n q degree : ℕ) : (siteWork n q degree).length = siteWorkCount degree := by
  have hh : siteWorkCount degree ≤ compilerWorkCount q degree := by
    unfold siteWorkCount compilerWorkCount
    omega
  simp [siteWork, compilerWork, hh]

/-- Every physical layout premise of the uniform site semantics is derived
from the actual addresses and elementary adjacency-list validity. -/
theorem compiler_site_layout (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hns : ns.Nodup) (hsite : site ∉ ns) (hdegree : ns.length ≤ degree) :
    let wire := siteWire n q degree site
    let cs := ns.map (siteHigh n q degree)
    let ws := siteWork n q degree
    (wire 5 :: (cs ++ ws)).Nodup ∧ cs.length - 1 ≤ ws.length ∧
      (∀ c ∈ cs, c ∉ Set.range wire) ∧
      (∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i) := by
  let wire := siteWire n q degree site
  let cs := ns.map (siteHigh n q degree)
  let ws := siteWork n q degree
  have hcs0 (c : Fin (compilerQubits n q degree)) (hc : c ∈ cs) : c.val < 2 * n := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hj := j.isLt
    dsimp [siteHigh]
    omega
  have hws0 (w : Fin (compilerQubits n q degree)) (hw : w ∈ ws) : 2 * n + 4 ≤ w.val := by
    have hm : w ∈ compilerWork n q degree := List.mem_of_mem_take hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    simp [compilerWorkWire]
  have hcs : ∀ c ∈ cs, c ∉ Set.range wire := by
    intro c hc hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi⟩ := hr
    have he := congrArg Fin.val hi
    have hjs : j ≠ site := by intro h; subst j; exact hsite hj
    have hjsv : j.val ≠ site.val := fun h => hjs (Fin.ext h)
    have hjn := j.isLt
    have hsn := site.isLt
    dsimp [wire, siteWire, siteHigh] at he
    split_ifs at he <;> omega
  have hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i := by
    intro w hw i hi he
    have hl := hws0 w hw
    have hsn := site.isLt
    have hv := congrArg Fin.val he
    dsimp [wire, siteWire] at hv
    split_ifs at hv <;> omega
  have hcsnd : cs.Nodup := hns.map (siteHigh_injective n q degree)
  have hwsnd : ws.Nodup := (compiler_label_layout n q degree).1.of_cons
    |>.sublist (List.sublist_append_right _ _)
    |>.sublist (List.take_sublist _ _)
  have hd : (wire 5 :: (cs ++ ws)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hc | hw
      · exact hcs _ hc ⟨5, rfl⟩
      · exact hsep _ hw 5 (by decide) rfl
    · apply hcsnd.append hwsnd
      apply List.disjoint_left.mpr
      intro c hc hw
      have h1 := hcs0 c hc
      have h2 := hws0 c hw
      omega
  refine ⟨hd, ?_, hcs, hsep⟩
  change cs.length - 1 ≤ (siteWork n q degree).length
  rw [siteWork_length]
  dsimp [cs, siteWorkCount]
  simpa only [List.length_map] using (show ns.length - 1 ≤ max 3 (degree - 1) by omega)

theorem compiler_site_gate_bound (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hdegree : ns.length ≤ degree) (hmax : degree ≤ 6) :
    GateCount (finiteCodeCircuit (compilerQubits n q degree) (compilerSiteWord n q degree site ns)) ≤ 1717 := by
  have hw : (ns.map (siteHigh n q degree)).length - 1 ≤ (siteWork n q degree).length := by
    rw [siteWork_length, List.length_map]
    unfold siteWorkCount
    omega
  rw [(finiteCodeCircuit_counts _ _).2]
  unfold compilerSiteWord
  rw [siteWord_length _ _ _ hw, List.length_map]
  split_ifs <;> omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
