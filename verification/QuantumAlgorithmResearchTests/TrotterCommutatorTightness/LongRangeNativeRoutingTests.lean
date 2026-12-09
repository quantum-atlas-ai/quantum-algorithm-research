import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeProvider
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal three-site routing consumers: actual instruction order, full
matrix products, retained zero-time CXs, and signed canonical local data. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeNativeTests
open Matrix TrotterLongRangeResearch
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance manhattanPath manhattanPath_head
  manhattanPath_isChain manhattanPath_last manhattanPath_length)

private abbrev point (a : Fin 3) : LatticeSite 1 3 := fun _ => a

private theorem point_ne (a b : Fin 3) (hab : a ≠ b) : point a ≠ point b := by
  intro h
  exact hab (congrFun h 0)

private theorem three_site_path : manhattanPath (point 0) (point 2)=[point 0,point 1,point 2] := by
  have hlen : (manhattanPath (point 0) (point 2)).length=3 := by
    rw [manhattanPath_length]
    norm_num [latticeL1Distance,Fin.sum_univ_succ,point,Nat.dist]
  obtain ⟨a,b,c,hp⟩ := List.length_eq_three.mp hlen
  have ha := manhattanPath_head (point 0) (point 2)
  simp only [hp,List.head?_cons] at ha
  have ha' := Option.some.inj ha
  subst a
  have hc := manhattanPath_last (point 0) (point 2)
  simp only [hp,List.getLast?_cons_cons,List.getLast?_singleton] at hc
  have hc' := Option.some.inj hc
  subst c
  have hchain := manhattanPath_isChain (point 0) (point 2)
  rw [hp] at hchain
  have hstep := hchain.rel
  have hbval : (b 0).val=1 := by
    simpa [latticeL1Distance,Fin.sum_univ_succ,point,Nat.dist] using! hstep
  have hb : b=point 1 := by
    funext i
    have hi : i=0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    exact Fin.ext hbval
  simpa only [hb] using! hp

theorem literal_route_geometry :
    manhattanPath (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => (2 : Fin 3))=
      [(fun _ => (0 : Fin 3)),(fun _ => (1 : Fin 3)),(fun _ => (2 : Fin 3))] ∧
    manhattanForwardEdges (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => (2 : Fin 3))=
      [((fun _ => (0 : Fin 3)),(fun _ => (1 : Fin 3)))] ∧
    manhattanMovedSite (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => (2 : Fin 3))=
      (fun _ => (1 : Fin 3)) ∧
    routeCXWord (manhattanForwardEdges (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => (2 : Fin 3)))=
      [((fun _ => (0 : Fin 3)),(fun _ => (1 : Fin 3))),
       ((fun _ => (1 : Fin 3)),(fun _ => (0 : Fin 3))),
       ((fun _ => (0 : Fin 3)),(fun _ => (1 : Fin 3)))] := by
  refine ⟨three_site_path,?_,?_,?_⟩
  · rw [manhattanForwardEdges,three_site_path]
    rfl
  · rw [manhattanMovedSite,three_site_path]
    rfl
  · rw [manhattanForwardEdges,three_site_path]
    rfl

/-- U and V are arbitrary unitaries; there is no commutation hypothesis.
The middle chronological instructions are V then U, so the result is U*V. -/
theorem literal_two_factor_native_word
    (U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    let x : LatticeSite 1 3 := fun _ => 0
    let m : LatticeSite 1 3 := fun _ => 1
    let y : LatticeSite 1 3 := fun _ => 2
    let word := routedPairWord x y [U,V]
    word=[.cx x m,.cx m x,.cx x m,.pair m y V,.pair m y U,.cx x m,.cx m x,.cx x m] ∧
      operation nativeMatrix word=embedTwoQubit x y (U*V) ∧ word.length=8 ∧
      ∀ g ∈ word, nativeAdjacent g ∧ nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ := by
  try dsimp only
  have he := literal_route_geometry.2.1
  have hm := literal_route_geometry.2.2.1
  have hxy : point 0 ≠ point 2 := point_ne _ _ (by decide)
  have hw : routedPairWord (point 0) (point 2) [U,V]=
      [.cx (point 0) (point 1),.cx (point 1) (point 0),.cx (point 0) (point 1),
       .pair (point 1) (point 2) V,.pair (point 1) (point 2) U,
       .cx (point 0) (point 1),.cx (point 1) (point 0),.cx (point 0) (point 1)] := by
    rw [routedPairWord,he,hm]
    rfl
  have hword : ∀ W ∈ [U,V], W ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    intro W hW
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl
    · exact hU
    · exact hV
  refine ⟨hw,?_,?_,?_⟩
  · simpa only [List.prod_cons,List.prod_nil,mul_one] using!
      routedPairWord_operation (point 0) (point 2) hxy [U,V]
  · rw [hw]
    rfl
  · intro g hg
    exact ⟨routedPairWord_adjacent (point 0) (point 2) hxy [U,V] g hg,
      routedPairWord_factors_unitary (point 0) (point 2) hxy [U,V] hword g hg⟩

/-- No contract on the backend values is assumed: canonical zero discards
them, but the physical forward and return CX instructions remain present. -/
theorem literal_zero_time_keeps_six_cx
    (one : LatticeSite 1 3 → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite 1 3 × LatticeSite 1 3 → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    let x : LatticeSite 1 3 := fun _ => 0
    let m : LatticeSite 1 3 := fun _ => 1
    let y : LatticeSite 1 3 := fun _ => 2
    let word := nativePhysicalProviderWord one pair (.inr (x,y)) 0
    word=[.cx x m,.cx m x,.cx x m,.cx x m,.cx m x,.cx x m] ∧
      word.length=6 ∧ operation nativeMatrix word=1 := by
  try dsimp only
  have he := literal_route_geometry.2.1
  have hw : nativePhysicalProviderWord one pair (.inr (point 0,point 2)) 0=
      [.cx (point 0) (point 1),.cx (point 1) (point 0),.cx (point 0) (point 1),
       .cx (point 0) (point 1),.cx (point 1) (point 0),.cx (point 0) (point 1)] := by
    rw [nativePhysicalProviderWord_zero_pair,he]
    rfl
  refine ⟨hw,?_,?_⟩
  · rw [hw]
    rfl
  · change operation nativeMatrix
      (routedPairWord (point 0) (point 2) (canonicalLocalWord (pair (point 0,point 2)) 0))=1
    rw [canonicalLocalWord_zero,routedPairWord_operation _ _ (point_ne _ _ (by decide)),List.prod_nil]
    exact TriangleSpectralBound.embedTwoQubit_one _ _

theorem literal_signed_canonical_word
    (U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (q : ℚ) (hq : 0 < q) :
    canonicalLocalWord (fun _ : ℚ => [U,V]) (-q)=[Vᴴ,Uᴴ] ∧
      canonicalLocalWord (fun _ : ℚ => [U,V]) 0=[] ∧
      (canonicalLocalWord (fun _ : ℚ => [U,V]) (-q)).prod=(U*V)ᴴ := by
  have hn : (-q : ℚ) ≠ 0 := by linarith
  have hneg : (-q : ℚ) < 0 := by linarith
  have hw : canonicalLocalWord (fun _ : ℚ => [U,V]) (-q)=[Vᴴ,Uᴴ] := by
    simp [canonicalLocalWord,hn,hneg,adjointLocalWord]
  refine ⟨hw,canonicalLocalWord_zero _,?_⟩
  rw [hw]
  simp only [List.prod_cons,List.prod_nil,mul_one,Matrix.conjTranspose_mul]

#print axioms literal_route_geometry
#print axioms literal_two_factor_native_word
#print axioms literal_zero_time_keeps_six_cx
#print axioms literal_signed_canonical_word
end TrotterLongRangeNativeTests
