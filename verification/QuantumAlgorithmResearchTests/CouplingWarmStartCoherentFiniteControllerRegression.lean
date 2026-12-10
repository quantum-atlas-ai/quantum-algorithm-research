import QuantumAlgorithmResearch.CouplingWarmStart.CoherentFiniteController
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
namespace CouplingWarmStartCoherentFiniteControllerRegression

private abbrev edge : SimpleGraph (Fin 2) := ⊤
private def c0 : HCConfig edge := ⟨![false,false],by decide⟩
private def c1 : HCConfig edge := ⟨![true,false],by decide⟩
private def c2 : HCConfig edge := ⟨![false,true],by decide⟩
def edgeCode : Fin 3 ≃ HCConfig edge where
  toFun i := ![c0,c1,c2] i
  invFun x := if x.val 0 then 1 else if x.val 1 then 2 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    have hx : x.val 0=true → x.val 1=false := x.property 0 1 (by decide)
    apply Subtype.ext
    funext v
    fin_cases v <;> cases h0 : x.val 0 <;> cases h1 : x.val 1 <;> simp_all [c0,c1,c2]
private def edgeLists : Fin 2 → List (Fin 2) := ![[1],[0]]
private theorem edgeLists_mem (v a : Fin 2) : a ∈ edgeLists v ↔ edge.Adj v a := by
  fin_cases v <;> fin_cases a <;> decide
private theorem edgeLists_nodup (v : Fin 2) : (edgeLists v).Nodup := by
  fin_cases v <;> decide

/-- No preparation targets: K=1 still uses the new square-root-tail schedule. -/
theorem literal_empty_support_schedule :
    hcCoherentIntegerTailBits 1 1 4 1 2 0=6 ∧
    hcCoherentIntegerStages 1 0 1 4 1 2 0=6 ∧
    hcCoherentIntegerPrecision 1 0 1 4 1 2 0=9 := by decide

theorem literal_local_support_schedule :
    hcCoherentIntegerTailBits 1 1 4 1 2 1=8 ∧
    hcCoherentIntegerStages 1 0 1 4 1 2 1=8 ∧
    hcCoherentIntegerPrecision 1 0 1 4 1 2 1=9 := by decide

/-- The support change crosses a genuine precision boundary. -/
theorem literal_edge_support_schedule :
    hcCoherentIntegerStages 2 1 1 4 1 2 1=27 ∧
    hcCoherentIntegerPrecision 2 1 1 4 1 2 1=11 ∧
    hcCoherentIntegerStages 2 1 1 4 1 2 2=33 ∧
    hcCoherentIntegerPrecision 2 1 1 4 1 2 2=12 := by decide

theorem unreduced_data_same_schedule :
    hcCoherentIntegerStages 2 1 2 8 2 4 1=27 ∧
    hcCoherentIntegerPrecision 2 1 2 8 2 4 1=11 := by decide

theorem high_fugacity_unit_slack_schedule :
    hcIntegerSlack 1 4 1=1 ∧ hcCoherentIntegerStages 1 1 4 1 1 2 1=40 ∧
    hcCoherentIntegerPrecision 1 1 4 1 1 2 1=12 := by decide

theorem large_exact_power_schedule :
    hcCoherentIntegerTailBits 64 1 4 1 8 31=78 ∧
    hcCoherentIntegerStages 64 0 1 4 1 8 31=4992 ∧
    hcCoherentIntegerPrecision 64 0 1 4 1 8 31=21 := by decide

/-- This numeric tail lemma has a wider positive-epsilon domain than the
Python controller; the final execution consumer below retains epsNum<epsDen. -/
theorem positive_domain_tail (n Δ u v en ed s : ℕ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hen : 0 < en) (hed : 0 < ed) :
    (n : ℝ)*Real.exp (-((1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ))*
      (hcCoherentIntegerStages n Δ u v en ed s : ℝ)) ≤
      (((en : ℝ)/ed)^2)/(16*(hcCoherentWarmFactor u v s : ℝ)) :=
  hcCoherentIntegerStages_tail n Δ u v en ed s hn hu hv hslack hen hed

theorem precision_actual_new_calls (n Δ u v en ed s : ℕ)
    (hen : 0 < en) (hed : 0 < ed) :
    3 ≤ hcCoherentIntegerPrecision n Δ u v en ed s ∧
    (hcCoherentIntegerStages n Δ u v en ed s : ℝ)*
      (2/(2^hcCoherentIntegerPrecision n Δ u v en ed s : ℝ)) ≤ ((en : ℝ)/ed)/16 :=
  hcCoherentIntegerPrecision_error n Δ u v en ed s hen hed

/-- Both stage lengths are arbitrary here; no supplied state, loading error,
warmness, survival bound or quantum call approximation is an input. -/
theorem raw_actual_finite_error {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (Δ u v h r m : ℕ) (hdeg : ∀ a, G.degree a ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hh : 3 ≤ h) :
    let rate := (1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ)
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) m).map
      (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h r vs) -
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤
      (n : ℝ)*Real.exp (-rate*(r : ℝ)) +
        Real.sqrt ((hcCoherentWarmFactor u v vs.toFinset.card : ℝ)*
          ((n : ℝ)*Real.exp (-rate*(m : ℝ)))) + (2*(r : ℝ)+3*(m : ℝ))/(2^h : ℝ) :=
  hcNativeCoherent_finite_error G e Ls hmem hnd vs Δ u v h r m hdeg hn hu hv hh

/-- Literal Nat.ceilDiv/clog schedule and actual native physical output.
No eta-load, warm-reference, mixing or per-call approximation input. -/
theorem raw_integer_full_program {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (Δ u v en ed : ℕ) (hdeg : ∀ a, G.degree a ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hen : 0 < en) (hed : 0 < ed) (hsmall : en < ed) :
    let s := vs.toFinset.card
    let b := max 1 (Nat.clog 2 ((16*n*(max u v)^s*ed^2) ⌈/⌉ ((min u v)^s*en^2)))
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u))*b
    let h := max 3 (Nat.clog 2 ((32*k*ed) ⌈/⌉ en))
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) k).map
      (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h k vs) -
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((en : ℝ)/ed)/32 := by
  simpa only [hcCoherentIntegerStages,hcCoherentIntegerTailBits,hcCoherentIntegerPrecision,
    hcIntegerBlock,hcIntegerSlack,controllerCeilLog2Ratio] using
      hcNativeCoherentController_integer_budget G e Ls hmem hnd vs Δ u v en ed hdeg
        hn hu hv hslack hen hed hsmall

private theorem edge_program_bound (vs : List (Fin 2)) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages 2 1 1 4 1 2 s
    let h := hcCoherentIntegerPrecision 2 1 1 4 1 2 s
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel edge (by decide) edgeLists edgeLists_mem
        1 4 h (by decide)) k).map
      (hcNativeCoherentPreparedDensity edge edgeLists edgeLists_mem (by decide) 1 (1+4) h k vs) -
      outerProduct (hcRegisterQsample edge (((1 : ℕ) : ℝ)/(4 : ℕ))))/2 ≤
        15*(((1 : ℕ) : ℝ)/(2 : ℕ))/32 := by
  exact hcNativeCoherentController_integer_budget edge edgeCode edgeLists edgeLists_mem
    edgeLists_nodup vs 1 1 4 1 2 (by simp) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

theorem edge_two_target_actual_program :
    let vs : List (Fin 2) := [0,1]
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages 2 1 1 4 1 2 s
    let h := hcCoherentIntegerPrecision 2 1 1 4 1 2 s
    k=33 ∧ h=12 ∧
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel edge (by decide) edgeLists edgeLists_mem
        1 4 h (by decide)) k).map
      (hcNativeCoherentPreparedDensity edge edgeLists edgeLists_mem (by decide) 1 (1+4) h k vs) -
      outerProduct (hcRegisterQsample edge (((1 : ℕ) : ℝ)/(4 : ℕ))))/2 ≤
        15*(((1 : ℕ) : ℝ)/(2 : ℕ))/32 := by
  dsimp only
  refine ⟨by decide,by decide,?_⟩
  exact edge_program_bound [0,1]

theorem repeated_target_actual_program :
    let vs : List (Fin 2) := [0,0]
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages 2 1 1 4 1 2 s
    let h := hcCoherentIntegerPrecision 2 1 1 4 1 2 s
    k=27 ∧ h=11 ∧
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel edge (by decide) edgeLists edgeLists_mem
        1 4 h (by decide)) k).map
      (hcNativeCoherentPreparedDensity edge edgeLists edgeLists_mem (by decide) 1 (1+4) h k vs) -
      outerProduct (hcRegisterQsample edge (((1 : ℕ) : ℝ)/(4 : ℕ))))/2 ≤
        15*(((1 : ℕ) : ℝ)/(2 : ℕ))/32 := by
  dsimp only
  refine ⟨by decide,by decide,?_⟩
  exact edge_program_bound [0,0]

theorem empty_target_actual_program :
    let vs : List (Fin 2) := []
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages 2 1 1 4 1 2 s
    let h := hcCoherentIntegerPrecision 2 1 1 4 1 2 s
    k=21 ∧ h=11 ∧
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel edge (by decide) edgeLists edgeLists_mem
        1 4 h (by decide)) k).map
      (hcNativeCoherentPreparedDensity edge edgeLists edgeLists_mem (by decide) 1 (1+4) h k vs) -
      outerProduct (hcRegisterQsample edge (((1 : ℕ) : ℝ)/(4 : ℕ))))/2 ≤
        15*(((1 : ℕ) : ℝ)/(2 : ℕ))/32 := by
  dsimp only
  refine ⟨by decide,by decide,?_⟩
  exact edge_program_bound []

end CouplingWarmStartCoherentFiniteControllerRegression
