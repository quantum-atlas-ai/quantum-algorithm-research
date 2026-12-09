import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeHamiltonianSources
import Mathlib.Tactic

/-! Unordered physical pairs retain one chosen orientation and their original
list order. Only scalar ledgers commute; no directed half-weight word replaces
the actual onsite/pair Hamiltonian source list. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

structure OrientedPairLedger (V : Type*) where
  edges : List (V × V)
  nodup : edges.Nodup
  noSelf : ∀ e ∈ edges, e.1 ≠ e.2
  noReverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges

variable {V : Type} [Fintype V] [DecidableEq V]

def pairLedgerOfFinset (edges : Finset (V × V))
    (hself : ∀ e ∈ edges, e.1 ≠ e.2)
    (hreverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges) : OrientedPairLedger V where
  edges := edges.toList
  nodup := edges.nodup_toList
  noSelf := by intro e he; exact hself e (Finset.mem_toList.mp he)
  noReverse := by intro e he; simpa only [Finset.mem_toList] using hreverse e (Finset.mem_toList.mp he)

def edgeMass (ledger : OrientedPairLedger V) (weight : V × V → ℝ) : ℝ :=
  (ledger.edges.map weight).sum

def edgeIncident (ledger : OrientedPairLedger V) (weight : V × V → ℝ) (v : V) : ℝ :=
  (ledger.edges.map (fun e => if v ∈ ({e.1,e.2} : Finset V) then weight e else 0)).sum

private theorem list_incident_double_count (edges : List (V × V))
    (hself : ∀ e ∈ edges, e.1 ≠ e.2) (weight : V × V → ℝ) :
    (∑ v : V, (edges.map (fun e => if v ∈ ({e.1,e.2} : Finset V) then weight e else 0)).sum) =
      2*(edges.map weight).sum := by
  induction edges with
  | nil => simp
  | cons e edges ih =>
    have hne := hself e (List.mem_cons_self)
    have hone : (∑ v : V, if v ∈ ({e.1,e.2} : Finset V) then weight e else 0) = 2*weight e := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v => v ∈ ({e.1,e.2} : Finset V)) = {e.1,e.2} := by
        ext v; simp
      rw [hf]
      simp [hne,two_mul]
    have htail : ∀ f ∈ edges, f.1 ≠ f.2 := fun f hf => hself f (List.mem_cons_of_mem e hf)
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [hone,ih htail]
    ring

/-- Exactly two endpoints are charged for every original edge occurrence. -/
theorem edgeIncident_double_count (ledger : OrientedPairLedger V) (weight : V × V → ℝ) :
    (∑ v : V, edgeIncident ledger weight v) = 2*edgeMass ledger weight :=
  list_incident_double_count ledger.edges ledger.noSelf weight

omit [Fintype V] [DecidableEq V] in
theorem edgeMass_nonneg (ledger : OrientedPairLedger V) (weight : V × V → ℝ)
    (hweight : ∀ e ∈ ledger.edges, 0 ≤ weight e) : 0 ≤ edgeMass ledger weight := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact hweight e he

theorem edgeMass_le_incident (ledger : OrientedPairLedger V) (weight : V × V → ℝ)
    (budget : ℝ) (hbudget : ∀ v, edgeIncident ledger weight v ≤ budget) :
    edgeMass ledger weight ≤ (Fintype.card V : ℝ)*budget/2 := by
  have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hbudget v)
  rw [edgeIncident_double_count] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith

private def otherEndpoint (v : V) (e : V × V) : V := if v=e.1 then e.2 else e.1

omit [Fintype V] in
private theorem incident_representation (v : V) (e : V × V)
    (htouch : v ∈ ({e.1,e.2} : Finset V)) :
    e=(v,otherEndpoint v e) ∨ e=(otherEndpoint v e,v) := by
  rcases e with ⟨a,b⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at htouch
  by_cases ha : v=a
  · left
    change (a,b)=(v,if v=a then b else a)
    rw [if_pos ha]
    exact Prod.ext ha.symm rfl
  · have hb : v=b := htouch.resolve_left ha
    right
    change (a,b)=(if v=a then b else a,v)
    rw [if_neg ha]
    exact Prod.ext rfl hb.symm

omit [Fintype V] in
private theorem otherEndpoint_ne (ledger : OrientedPairLedger V) (v : V) (e : V × V)
    (he : e ∈ ledger.edges) (htouch : v ∈ ({e.1,e.2} : Finset V)) :
    otherEndpoint v e ≠ v := by
  intro ho
  have hrep : e=(v,v) := by
    rcases incident_representation v e htouch with h | h <;> simpa only [ho] using h
  exact ledger.noSelf e he (by rw [hrep])

omit [Fintype V] in
private theorem otherEndpoint_injective (ledger : OrientedPairLedger V) (v : V)
    (e f : V × V) (he : e ∈ ledger.edges) (hf : f ∈ ledger.edges)
    (het : v ∈ ({e.1,e.2} : Finset V)) (hft : v ∈ ({f.1,f.2} : Finset V))
    (ho : otherEndpoint v e=otherEndpoint v f) : e=f := by
  rcases incident_representation v e het with heL | heR <;>
    rcases incident_representation v f hft with hfL | hfR
  · exact heL.trans ((congrArg (fun u => (v,u)) ho).trans hfL.symm)
  · have hs : f=(e.2,e.1) := by
      have h1 := congrArg Prod.fst heL
      have h2 := congrArg Prod.snd heL
      rw [h1,h2,ho]
      exact hfR
    exact False.elim (ledger.noReverse e he (by rw [← hs]; exact hf))
  · have hs : e=(f.2,f.1) := by
      have h1 := congrArg Prod.fst hfL
      have h2 := congrArg Prod.snd hfL
      rw [h1,h2,← ho]
      exact heR
    exact False.elim (ledger.noReverse f hf (by rw [← hs]; exact he))
  · exact heR.trans ((congrArg (fun u => (u,v)) ho).trans hfR.symm)

/-- At a fixed site the other endpoint is injective on original incident
edges. Symmetry is used only on scalar weights, never on local matrices. -/
theorem edgeIncident_le_neighbor_sum (ledger : OrientedPairLedger V) (weight : V × V → ℝ)
    (q : V → V → ℝ) (hsym : ∀ u v, q u v=q v u) (hq : ∀ u v, 0 ≤ q u v)
    (hweight : ∀ e ∈ ledger.edges, weight e ≤ q e.1 e.2) (v : V) :
    edgeIncident ledger weight v ≤ ∑ y ∈ Finset.univ.erase v, q v y := by
  let incident := ledger.edges.toFinset.filter (fun e => v ∈ ({e.1,e.2} : Finset V))
  have hmem (e : V × V) (he : e ∈ incident) :
      e ∈ ledger.edges ∧ v ∈ ({e.1,e.2} : Finset V) := by
    simpa only [incident,Finset.mem_filter,List.mem_toFinset] using he
  have hinj : Set.InjOn (otherEndpoint v) (incident : Set (V × V)) := by
    intro e he f hf ho
    exact otherEndpoint_injective ledger v e f (hmem e he).1 (hmem f hf).1
      (hmem e he).2 (hmem f hf).2 ho
  have hsubset : incident.image (otherEndpoint v) ⊆ Finset.univ.erase v := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨otherEndpoint_ne ledger v e (hmem e he).1 (hmem e he).2,Finset.mem_univ _⟩
  calc
    _ = ∑ e ∈ incident, weight e := by
      rw [edgeIncident,← List.sum_toFinset _ ledger.nodup]
      exact (Finset.sum_filter _ _).symm
    _ ≤ ∑ e ∈ incident, q v (otherEndpoint v e) := by
      apply Finset.sum_le_sum
      intro e he
      apply (hweight e (hmem e he).1).trans_eq
      rcases incident_representation v e (hmem e he).2 with h | h
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        rw [h1,h2]
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        rw [h1,h2,hsym]
    _ = ∑ y ∈ incident.image (otherEndpoint v), q v y := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun y _ _ => hq v y)

def pairLedgerSources (ledger : OrientedPairLedger V)
    (A : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : List (LocalSource V) :=
  ledger.edges.map (fun e => pairHamiltonianSource e.1 e.2 (A e))

def combinedHamiltonianSources (sites : List V) (ledger : OrientedPairLedger V)
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : List (LocalSource V) :=
  sites.map (fun v => onsiteHamiltonianSource v (A v)) ++ pairLedgerSources ledger B

theorem pairSources_norm_mass (ledger : OrientedPairLedger V)
    (A : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ e ∈ ledger.edges, (A e).IsHermitian) :
    ((pairLedgerSources ledger A).map (fun z => ‖z.2‖)).sum = edgeMass ledger (fun e => ‖A e‖) := by
  unfold pairLedgerSources edgeMass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact (pairHamiltonianSource_spec e.1 e.2 (ledger.noSelf e he) (A e) (hA e he)).2.2.2

theorem pairSources_incident (ledger : OrientedPairLedger V)
    (A : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ e ∈ ledger.edges, (A e).IsHermitian) (v : V) :
    ((pairLedgerSources ledger A).map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum =
      edgeIncident ledger (fun e => ‖A e‖) v := by
  unfold pairLedgerSources edgeIncident
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  change (if v ∈ ({e.1,e.2} : Finset V) then ‖(pairHamiltonianSource e.1 e.2 (A e)).2‖ else 0) = _
  rw [(pairHamiltonianSource_spec e.1 e.2 (ledger.noSelf e he) (A e) (hA e he)).2.2.2]

theorem combinedSources_spec (sites : List V) (ledger : OrientedPairLedger V)
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ ledger.edges, (B e).IsHermitian) :
    ∀ z ∈ combinedHamiltonianSources sites ledger A B,
      TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    have h := onsiteHamiltonianSource_spec v (A v) (hA v)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    have h := pairHamiltonianSource_spec e.1 e.2 (ledger.noSelf e he) (B e) (hB e he)
    exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem combinedSources_mass_eq (sites : List V) (ledger : OrientedPairLedger V)
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ ledger.edges, (B e).IsHermitian) :
    ((combinedHamiltonianSources sites ledger A B).map (fun z => ‖z.2‖)).sum =
      (sites.map (fun v => ‖A v‖)).sum + edgeMass ledger (fun e => ‖B e‖) := by
  rw [combinedHamiltonianSources,List.map_append,List.sum_append,pairSources_norm_mass ledger B hB]
  apply congrArg (fun x : ℝ => x+edgeMass ledger (fun e => ‖B e‖))
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact (onsiteHamiltonianSource_spec v (A v) (hA v)).2.2.2

theorem combinedSources_incident_eq (sites : List V) (ledger : OrientedPairLedger V)
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ ledger.edges, (B e).IsHermitian) (v : V) :
    ((combinedHamiltonianSources sites ledger A B).map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum =
      (sites.map (fun u => if v=u then ‖A u‖ else 0)).sum + edgeIncident ledger (fun e => ‖B e‖) v := by
  rw [combinedHamiltonianSources,List.map_append,List.sum_append,pairSources_incident ledger B hB]
  apply congrArg (fun x : ℝ => x+edgeIncident ledger (fun e => ‖B e‖) v)
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  change (if v ∈ ({u} : Finset V) then ‖(onsiteHamiltonianSource u (A u)).2‖ else 0) = _
  rw [(onsiteHamiltonianSource_spec u (A u) (hA u)).2.2.2]
  simp only [Finset.mem_singleton]

/-- A shell neighbor bound consumes the original physical source list.
Onsite vertices may use any duplicate-free order, including the original
cube iterator; pair matrices retain the ledger's chosen endpoint direction. -/
theorem combinedSources_mass_incident_bound (sites : List V) (ledger : OrientedPairLedger V)
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (q : V → V → ℝ) (c budget : ℝ) (hsite : sites.Nodup) (hc : 0 ≤ c)
    (hA : ∀ v, (A v).IsHermitian) (hB : ∀ e ∈ ledger.edges, (B e).IsHermitian)
    (hsym : ∀ u v, q u v=q v u) (hq : ∀ u v, 0 ≤ q u v)
    (hAnorm : ∀ v ∈ sites, ‖A v‖ ≤ c)
    (hBnorm : ∀ e ∈ ledger.edges, ‖B e‖ ≤ q e.1 e.2)
    (hneighbor : ∀ v, (∑ y ∈ Finset.univ.erase v, q v y) ≤ budget) :
    let base := combinedHamiltonianSources sites ledger A B
    (base.map (fun z => ‖z.2‖)).sum ≤ (Fintype.card V : ℝ)*(c+budget/2) ∧
      ∀ v, (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum ≤ c+budget := by
  dsimp only
  have hpair : ∀ v, edgeIncident ledger (fun e => ‖B e‖) v ≤ budget :=
    fun v => (edgeIncident_le_neighbor_sum ledger _ q hsym hq hBnorm v).trans (hneighbor v)
  have hmassPair := edgeMass_le_incident ledger (fun e => ‖B e‖) budget hpair
  have hmassSite : (sites.map (fun v => ‖A v‖)).sum ≤ (Fintype.card V : ℝ)*c := by
    have h := List.sum_le_sum hAnorm
    have hconst : (sites.map (fun _ : V => c)).sum = (sites.length : ℝ)*c := by
      simp
    calc
      _ ≤ (sites.map (fun _ : V => c)).sum := h
      _ = _ := hconst
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsite.length_le_card) hc
  have hsiteInc (v : V) : (sites.map (fun u => if v=u then ‖A u‖ else 0)).sum ≤ c := by
    rw [← List.sum_toFinset _ hsite,Finset.sum_ite_eq]
    by_cases hv : v ∈ sites
    · simpa only [List.mem_toFinset,if_pos hv] using hAnorm v hv
    · simp only [List.mem_toFinset,if_neg hv]
      exact hc
  refine ⟨?_,?_⟩
  · rw [combinedSources_mass_eq sites ledger A B hA hB]
    have h := add_le_add hmassSite hmassPair
    nlinarith
  · intro v
    rw [combinedSources_incident_eq sites ledger A B hA hB]
    exact add_le_add (hsiteInc v) (hpair v)

#print axioms OrientedPairLedger
#print axioms pairLedgerOfFinset
#print axioms edgeMass
#print axioms edgeIncident
#print axioms edgeIncident_double_count
#print axioms edgeMass_nonneg
#print axioms edgeMass_le_incident
#print axioms edgeIncident_le_neighbor_sum
#print axioms pairLedgerSources
#print axioms combinedHamiltonianSources
#print axioms pairSources_norm_mass
#print axioms pairSources_incident
#print axioms combinedSources_spec
#print axioms combinedSources_mass_eq
#print axioms combinedSources_incident_eq
#print axioms combinedSources_mass_incident_bound
end TrotterLongRangeResearch
