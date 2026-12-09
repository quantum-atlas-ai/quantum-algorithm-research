import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitCharges
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! The actual doubled cube layout and charges read from original source
positions. The path below reuses the existing coordinate-first Manhattan
path; correspondence with the Python coordinate ordering and its blockade
proof are separate obligations. Initial data placement is not a free move. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance manhattanPath manhattanPath_head
  manhattanPath_isChain manhattanPath_last manhattanPath_length manhattanPath_nodup)
open scoped Classical BigOperators

def doubledSite {d L : ℕ} (x : LatticeSite d L) : LatticeSite d (2*L) :=
  fun i => ⟨2*(x i).val, by have h := (x i).isLt; omega⟩

theorem doubledSite_injective (d L : ℕ) :
    Function.Injective (doubledSite (d := d) (L := L)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrArg Fin.val (congrFun h i)
  dsimp only [doubledSite] at hi
  omega

def doubledDataSites (d L : ℕ) : Finset (LatticeSite d (2*L)) :=
  Finset.univ.image doubledSite

def doubledAuxiliarySites (d L : ℕ) : Finset (LatticeSite d (2*L)) :=
  (doubledDataSites d L)ᶜ

theorem doubledDataSites_card (d L : ℕ) : (doubledDataSites d L).card=L^d := by
  rw [doubledDataSites,Finset.card_image_of_injective _ (doubledSite_injective d L)]
  simp only [Finset.card_univ,LatticeSite,Fintype.card_fun,Fintype.card_fin]

theorem doubledPhysical_card (d L : ℕ) : Fintype.card (LatticeSite d (2*L))=2^d*L^d := by
  simp only [LatticeSite,Fintype.card_fun,Fintype.card_fin,mul_pow]

theorem doubledAuxiliarySites_card (d L : ℕ) :
    (doubledAuxiliarySites d L).card=(2^d-1)*L^d := by
  rw [doubledAuxiliarySites,Finset.card_compl,doubledPhysical_card,doubledDataSites_card]
  rw [Nat.sub_mul]
  simp

theorem doubled_register_card_decomposition (d L : ℕ) :
    (doubledDataSites d L).card+(doubledAuxiliarySites d L).card=
      Fintype.card (LatticeSite d (2*L)) := by
  exact Finset.card_add_card_compl (doubledDataSites d L)

/-- The midpoint in coordinate j is always a real auxiliary grid site. -/
def doubledHelper {d L : ℕ} (x : LatticeSite d L) (j : Fin d) : LatticeSite d (2*L) :=
  fun i => if i=j then ⟨2*(x i).val+1,by have h := (x i).isLt; omega⟩ else doubledSite x i

theorem doubledHelper_not_data {d L : ℕ} (x : LatticeSite d L) (j : Fin d) :
    doubledHelper x j ∉ doubledDataSites d L := by
  intro h
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp h
  have hi := congrArg Fin.val (congrFun he j)
  simp only [doubledSite,doubledHelper,ite_true] at hi
  omega

theorem doubledHelper_auxiliary {d L : ℕ} (x : LatticeSite d L) (j : Fin d) :
    doubledHelper x j ∈ doubledAuxiliarySites d L := by
  exact Finset.mem_compl.mpr (doubledHelper_not_data x j)

theorem doubledHelper_adjacent {d L : ℕ} (x : LatticeSite d L) (j : Fin d) :
    latticeL1Distance (doubledSite x) (doubledHelper x j)=1 := by
  have ht (i : Fin d) :
      Nat.dist ((doubledSite x i).val) ((doubledHelper x j i).val)=if i=j then 1 else 0 := by
    by_cases hi : i=j
    · subst i
      simp [doubledSite,doubledHelper,Nat.dist]
    · simp [doubledHelper,hi,Nat.dist_self]
  simp only [latticeL1Distance,ht]
  simp

def doubledNeighbor {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : LatticeSite d (2*L) :=
  fun i => if h : i=j then
    ⟨2*(x i).val+2,by have hy := (y j).isLt; subst i; omega⟩ else doubledSite x i

theorem doubled_neighbor_distance {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    latticeL1Distance (doubledSite y) (doubledNeighbor x y j hpos)+2=
      2*latticeL1Distance x y := by
  have ht (i : Fin d) :
      Nat.dist ((doubledSite y i).val) ((doubledNeighbor x y j hpos i).val)+
        (if i=j then 2 else 0)=2*Nat.dist (x i).val (y i).val := by
    by_cases hi : i=j
    · subst i
      simp only [doubledSite,doubledNeighbor,↓reduceDIte,if_true]
      rw [Nat.dist_eq_sub_of_le_right (by omega),Nat.dist_eq_sub_of_le (by omega)]
      omega
    · simp only [doubledNeighbor,dif_neg hi,doubledSite,if_neg hi,Nat.add_zero]
      unfold Nat.dist
      omega
  have hs : (∑ i : Fin d, (Nat.dist ((doubledSite y i).val)
      ((doubledNeighbor x y j hpos i).val)+(if i=j then 2 else 0)))=
      ∑ i : Fin d, 2*Nat.dist (x i).val (y i).val :=
    Finset.sum_congr rfl (fun i _ => ht i)
  rw [Finset.sum_add_distrib] at hs
  simpa only [latticeL1Distance,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum] using hs

/-- An existing concrete nearest-neighbor path, with a guaranteed endpoint
inside the doubled cube. All its edge costs are actual list lengths. -/
def doubledPairRoute {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : List (LatticeSite d (2*L)) :=
  manhattanPath (doubledSite y) (doubledNeighbor x y j hpos)

theorem doubledPairRoute_head {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    (doubledPairRoute x y j hpos).head?=some (doubledSite y) :=
  manhattanPath_head _ _

theorem doubledPairRoute_last {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    (doubledPairRoute x y j hpos).getLast?=some (doubledNeighbor x y j hpos) :=
  manhattanPath_last _ _

theorem doubledPairRoute_length {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    (doubledPairRoute x y j hpos).length=2*latticeL1Distance x y-1 := by
  rw [doubledPairRoute,manhattanPath_length]
  have h := doubled_neighbor_distance x y j hpos
  omega

theorem doubledPairRoute_nearest {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    (doubledPairRoute x y j hpos).IsChain (fun u v => latticeL1Distance u v=1) :=
  manhattanPath_isChain _ _

theorem doubledPairRoute_nodup {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : (doubledPairRoute x y j hpos).Nodup :=
  manhattanPath_nodup _ _

def doubledPairRouteCX {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : ℕ :=
  6*((doubledPairRoute x y j hpos).length-1)+6

theorem doubledPairRouteCX_eq {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    doubledPairRouteCX x y j hpos=12*(latticeL1Distance x y-1)+6 := by
  rw [doubledPairRouteCX,doubledPairRoute_length]
  have h := doubled_neighbor_distance x y j hpos
  omega

def doubledLabelRouteCX {d L : ℕ} :
    (LatticeSite d L ⊕ (LatticeSite d L × LatticeSite d L)) → ℕ
  | .inl _ => 0
  | .inr e => 12*(latticeL1Distance e.1 e.2-1)+6

/-- Every genuine pair source supplies the positive coordinate needed by the
concrete doubled route; no alternate unordered source list is substituted. -/
theorem doubledPairSource_route_charge {d L R : ℕ} (x y : LatticeSite d L)
    (hsource : (x,y) ∈ pairSeq d L R) :
    ∃ j : Fin d, ∃ hpos : (x j).val < (y j).val,
      doubledLabelRouteCX (Sum.inr (x,y))=doubledPairRouteCX x y j hpos := by
  obtain ⟨j,hj,_⟩ := ((mem_pairSeq R x y).mp hsource).1
  have hpos : (x j).val < (y j).val := by dsimp only [latticeDisplacement] at hj; omega
  exact ⟨j,hpos,(doubledPairRouteCX_eq x y j hpos).symm⟩

private theorem doubled_pair_sum {d L : ℕ} (xs : List (LatticeSite d L × LatticeSite d L)) :
    (xs.map (fun e => 12*(latticeL1Distance e.1 e.2-1)+6)).sum=
      12*(xs.map (fun e => latticeL1Distance e.1 e.2-1)).sum+6*xs.length := by
  induction xs with
  | nil => simp
  | cons e xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; ring

theorem doubled_source_route_sum (d L R : ℕ) :
    ((latticeSourceSeq d L R).map doubledLabelRouteCX).sum=
      12*pairRoutingSum d L R+6*(pairSeq d L R).length := by
  simp only [latticeSourceSeq,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    doubledLabelRouteCX,List.sum_map_zero,Nat.zero_add]
  rw [doubled_pair_sum]
  rfl

def doubledCXVisitCharge (d L R k r : ℕ) : ℕ :=
  ((originalVisits (latticeSourceSeq d L R).length k r).map
    (fun v => doubledLabelRouteCX ((latticeSourceSeq d L R).get v.origin))).sum

theorem doubledCXVisitCharge_eq (d L R k r : ℕ) :
    doubledCXVisitCharge d L R k r=
      (24*pairRoutingSum d L R+12*(pairSeq d L R).length)*5^k*r := by
  rw [doubledCXVisitCharge,originalVisits_weight_sum _ k r
    (fun i => doubledLabelRouteCX ((latticeSourceSeq d L R).get i))]
  have hs : (∑ i : Fin (latticeSourceSeq d L R).length,
      doubledLabelRouteCX ((latticeSourceSeq d L R).get i))=
        ((latticeSourceSeq d L R).map doubledLabelRouteCX).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (doubledLabelRouteCX ∘ (latticeSourceSeq d L R).get)).sum=_
    rw [← List.map_ofFn,List.ofFn_get]
  rw [hs,doubled_source_route_sum]
  ring

/-- Two original nearest logical sites still pay both cluster-order swaps in
each of their two Strang visits. This is not the old zero-route CX charge. -/
theorem doubledCXVisitCharge_two_site : doubledCXVisitCharge 1 2 1 0 1=12 := by
  have hQ : pairRoutingSum 1 2 1=0 := by
    rw [pairRoutingSum_formula 1 2 1 (by decide)]
    norm_num [routingAxisMoment]
  have hP : (pairSeq 1 2 1).length=1 := by
    have h := pairSeq_length_closed 1 2 1 (by decide)
    norm_num at h
    omega
  rw [doubledCXVisitCharge_eq,hQ,hP]
  norm_num

#print axioms doubledSite
#print axioms doubledSite_injective
#print axioms doubledDataSites_card
#print axioms doubledPhysical_card
#print axioms doubledAuxiliarySites_card
#print axioms doubled_register_card_decomposition
#print axioms doubledHelper
#print axioms doubledHelper_not_data
#print axioms doubledHelper_auxiliary
#print axioms doubledHelper_adjacent
#print axioms doubledNeighbor
#print axioms doubled_neighbor_distance
#print axioms doubledPairRoute
#print axioms doubledPairRoute_head
#print axioms doubledPairRoute_last
#print axioms doubledPairRoute_length
#print axioms doubledPairRoute_nearest
#print axioms doubledPairRoute_nodup
#print axioms doubledPairRouteCX_eq
#print axioms doubledPairSource_route_charge
#print axioms doubled_source_route_sum
#print axioms doubledCXVisitCharge
#print axioms doubledCXVisitCharge_eq
#print axioms doubledCXVisitCharge_two_site
end TrotterLongRangeResearch
