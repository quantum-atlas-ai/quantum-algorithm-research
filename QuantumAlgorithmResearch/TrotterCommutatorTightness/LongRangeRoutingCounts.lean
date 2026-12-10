import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeCounts
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSuzukiStages
import Mathlib.Algebra.BigOperators.Intervals

/-! Scalar routing charges of the actual offset-major source list. Reindexing
is used only under commutative natural-number sums, never in a matrix word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeDist_comm)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

def latticeManhattan {d L : ℕ} (x y : LatticeSite d L) : ℕ :=
  ∑ i, Nat.dist (x i).val (y i).val

theorem latticeManhattan_comm {d L : ℕ} (x y : LatticeSite d L) :
    latticeManhattan x y=latticeManhattan y x := by
  simp only [latticeManhattan,Nat.dist_comm]

@[simp] theorem latticeManhattan_self {d L : ℕ} (x : LatticeSite d L) :
    latticeManhattan x x=0 := by simp [latticeManhattan]

theorem latticeManhattan_pos {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    0 < latticeManhattan x y := by
  by_contra h
  have hz : latticeManhattan x y=0 := by omega
  apply hxy
  funext i
  apply Fin.ext
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (Nat.dist (x j).val (y j).val))
    (Finset.mem_univ i)
  change Nat.dist (x i).val (y i).val ≤ latticeManhattan x y at hi
  rw [hz] at hi
  unfold Nat.dist at hi
  omega

def coordinateDistanceCount (L R : ℕ) : ℕ :=
  ∑ x : Fin L, ∑ y : Fin L, if Nat.dist x.val y.val ≤ R then Nat.dist x.val y.val else 0

private theorem fin_triangle (L : ℕ) :
    2*(∑ i : Fin L, (i.val+1))=L*(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith

private theorem fin_triangle_truncated (L R : ℕ) (hR : R ≤ L) :
    (∑ i : Fin L, if i.val+1 ≤ R then i.val+1 else 0) = ∑ i : Fin R, (i.val+1) := by
  induction R with
  | zero =>
    simp only [show ∀ i : Fin L, ¬ i.val+1 ≤ 0 by intro i; omega,if_false,
      Finset.sum_const_zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ R ih =>
    let z : Fin L := ⟨R,by omega⟩
    have ht (i : Fin L) : (if i.val+1 ≤ R+1 then i.val+1 else 0)=
        (if i.val+1 ≤ R then i.val+1 else 0)+(if i=z then R+1 else 0) := by
      by_cases hi : i=z
      · subst i
        simp [z]
      · have hn : i.val ≠ R := fun h => hi (Fin.ext h)
        by_cases hl : i.val+1 ≤ R
        · simp [hl,hi,show i.val+1 ≤ R+1 by omega]
        · simp [hl,hi,show ¬ i.val+1 ≤ R+1 by omega]
    simp_rw [ht]
    rw [Finset.sum_add_distrib,ih (by omega)]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]

private theorem coordinateDistanceCount_succ (L R : ℕ) (hR : R ≤ L) :
    coordinateDistanceCount (L+1) R=coordinateDistanceCount L R+R*(R+1) := by
  have hrow := fin_triangle_truncated L R hR
  unfold coordinateDistanceCount
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.dist_zero_left,Nat.dist_zero_right,
    Nat.dist_succ_succ,ite_self,Nat.zero_le]
  rw [Finset.sum_add_distrib]
  simp_rw [hrow]
  have ht := fin_triangle R
  omega

private theorem coordinateDistanceCount_all (L R : ℕ) (hR : L-1 ≤ R) :
    coordinateDistanceCount L R=coordinateDistanceCount L (L-1) := by
  have hd (x y : Fin L) : Nat.dist x.val y.val ≤ L-1 := by
    have hx := x.isLt; have hy := y.isLt
    unfold Nat.dist
    omega
  simp only [coordinateDistanceCount,if_pos (hd _ _),if_pos ((hd _ _).trans hR)]

private theorem coordinateDistanceCount_full (L : ℕ) :
    3*coordinateDistanceCount L (L-1)+L=L^3 := by
  induction L with
  | zero => simp [coordinateDistanceCount]
  | succ L ih =>
    have hs := coordinateDistanceCount_succ L L (by omega)
    rw [coordinateDistanceCount_all L L (by omega)] at hs
    simp only [Nat.add_sub_cancel] at *
    rw [hs]
    nlinarith

/-- A division-free identity for the complete ordered one-axis distance sum. -/
theorem coordinateDistanceCount_closed (L R : ℕ) (hR : R ≤ L-1) :
    3*coordinateDistanceCount L R+R*(R+1)*(2*R+1)=3*L*R*(R+1) := by
  induction L with
  | zero =>
    have hr : R=0 := by omega
    subst R
    simp [coordinateDistanceCount]
  | succ L ih =>
    have hr : R ≤ L := by omega
    by_cases he : R=L
    · subst R
      have h := coordinateDistanceCount_full (L+1)
      simp only [Nat.add_sub_cancel] at h
      nlinarith
    · have h := ih (show R ≤ L-1 by omega)
      rw [coordinateDistanceCount_succ L R hr]
      nlinarith

private def routingCoordinateEquiv (d L R : ℕ) :
    {p : LatticeSite d L × LatticeSite d L // latticeDist p.1 p.2 ≤ R} ≃
      (Fin d → {p : Fin L × Fin L // Nat.dist p.1.val p.2.val ≤ R}) where
  toFun p i := ⟨(p.1.1 i,p.1.2 i),
    (Finset.le_sup (f := fun j : Fin d => Nat.dist (p.1.1 j).val (p.1.2 j).val)
      (Finset.mem_univ i)).trans p.2⟩
  invFun f := ⟨((fun i => (f i).1.1),(fun i => (f i).1.2)),
    Finset.sup_le (fun i _ => (f i).2)⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> rfl
  right_inv f := by funext i; apply Subtype.ext; rfl

private theorem finite_coordinate_sum {Q : Type} [Fintype Q] (f : Q → ℕ) (d : ℕ) :
    (∑ x : Fin d → Q, ∑ i, f (x i))=d*(∑ q, f q)*(Fintype.card Q)^(d-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Q))]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      smul_eq_mul]
    rw [← Finset.mul_sum,ih]
    rcases d with _ | d
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring

def pairManhattanSum (d L R : ℕ) : ℕ :=
  ((pairSeq d L R).map (fun e => latticeManhattan e.1 e.2)).sum

def pairRoutingSum (d L R : ℕ) : ℕ :=
  ((pairSeq d L R).map (fun e => latticeManhattan e.1 e.2-1)).sum

private theorem orderedManhattan_coordinate (d L R : ℕ) :
    (∑ e ∈ orderedNearPairs d L R, latticeManhattan e.1 e.2)=
      d*coordinateDistanceCount L R*(coordinatePairCount L R)^(d-1) := by
  let Q := {p : Fin L × Fin L // Nat.dist p.1.val p.2.val ≤ R}
  have hcard : Fintype.card Q=coordinatePairCount L R := by
    simp only [Q,Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type,coordinatePairCount]
  have hsum : (∑ q : Q, Nat.dist q.1.1.val q.1.2.val)=coordinateDistanceCount L R := by
    have he : (∑ p ∈ Finset.univ.filter
        (fun p : Fin L × Fin L => Nat.dist p.1.val p.2.val ≤ R), Nat.dist p.1.val p.2.val)=
        ∑ q : Q, Nat.dist q.1.1.val q.1.2.val :=
      Finset.sum_subtype _ (by intro p; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _
    rw [← he]
    simp only [Finset.sum_filter,Fintype.sum_prod_type,coordinateDistanceCount]
  have he : (∑ e ∈ orderedNearPairs d L R, latticeManhattan e.1 e.2)=
      ∑ e : {p : LatticeSite d L × LatticeSite d L // latticeDist p.1 p.2 ≤ R},
        latticeManhattan e.1.1 e.1.2 :=
    Finset.sum_subtype _ (by intro p; simp only [orderedNearPairs,Finset.mem_filter,
      Finset.mem_univ,true_and]) _
  rw [he]
  rw [← Equiv.sum_comp (routingCoordinateEquiv d L R).symm]
  change (∑ f : Fin d → Q, ∑ i, Nat.dist (f i).1.1.val (f i).1.2.val)=_
  rw [finite_coordinate_sum (fun q : Q => Nat.dist q.1.1.val q.1.2.val) d,hsum,hcard]

/-- Each retained non-diagonal pair contributes twice to the symmetric ordered
sum. This comparison leaves the actual source list in its original order. -/
theorem pairManhattanSum_twice (d L R : ℕ) :
    2*pairManhattanSum d L R=
      d*coordinateDistanceCount L R*(coordinatePairCount L R)^(d-1) := by
  let E := (pairSeq d L R).toFinset
  let S := E.image Prod.swap
  let D := Finset.univ.image (fun x : LatticeSite d L => (x,x))
  have hswap (p : LatticeSite d L × LatticeSite d L) : p ∈ S ↔ p.swap ∈ E := by
    constructor
    · intro h
      obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp h
      have hp := congrArg Prod.swap hqp
      simpa only [Prod.swap_swap] using hp ▸ hq
    · intro h
      exact Finset.mem_image.mpr ⟨p.swap,h,Prod.swap_swap p⟩
  have hdiag (x y : LatticeSite d L) : (x,y) ∈ D ↔ x=y := by
    constructor
    · intro h
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
      exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
    · intro h
      subst y
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hcover : orderedNearPairs d L R=(E ∪ S) ∪ D := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [orderedNearPairs,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,hswap,hdiag,E,List.mem_toFinset,Prod.swap_prod_mk]
    constructor
    · intro hd
      by_cases hxy : x=y
      · exact Or.inr hxy
      · exact Or.inl (pairSeq_unordered_complete R x y hxy hd).1
    · rintro ((hxy | hyx) | hxy)
      · exact ((mem_pairSeq R x y).mp hxy).2
      · simpa only [latticeDist_comm] using ((mem_pairSeq R y x).mp hyx).2
      · subst y
        simp [latticeDist]
  have hES : Disjoint E S := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    exact pairSeq_no_reverse R e.1 e.2 (List.mem_toFinset.mp he)
      (List.mem_toFinset.mp ((hswap e).mp hs))
  have hD : Disjoint (E ∪ S) D := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ hE hd
    have hxy := (hdiag x y).mp hd
    subst y
    rcases Finset.mem_union.mp hE with h | h
    · exact pairSeq_no_self d L R x (List.mem_toFinset.mp h)
    · exact pairSeq_no_self d L R x (List.mem_toFinset.mp ((hswap _).mp h))
  have hS : (∑ e ∈ S, latticeManhattan e.1 e.2)=
      ∑ e ∈ E, latticeManhattan e.1 e.2 := by
    rw [Finset.sum_image (by intro x _ y _ h; exact Prod.swap_injective h)]
    simp only [Prod.fst_swap,Prod.snd_swap,latticeManhattan_comm]
  have hDzero : (∑ e ∈ D, latticeManhattan e.1 e.2)=0 := by
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ h
    have he := (hdiag x y).mp h
    subst y
    exact latticeManhattan_self x
  have hsum := orderedManhattan_coordinate d L R
  rw [hcover,Finset.sum_union hD,Finset.sum_union hES,hS,hDzero] at hsum
  rw [List.sum_toFinset _ (pairSeq_nodup d L R)] at hsum
  change _ = d*coordinateDistanceCount L R*(coordinatePairCount L R)^(d-1) at hsum
  dsimp only [pairManhattanSum]
  omega

def routingAxisMoment (L R : ℕ) : ℕ :=
  L*R*(R+1)/2-R*(R+1)*(2*R+1)/6

private theorem cubic_six_divisible (R : ℕ) : ∃ q : ℕ, 6*q=R*(R+1)*(2*R+1) := by
  induction R with
  | zero => exact ⟨0,by simp⟩
  | succ R ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q+(R+1)^2,by nlinarith⟩

theorem coordinateDistanceCount_eq_twice_moment (L R : ℕ) (hR : R ≤ L-1) :
    coordinateDistanceCount L R=2*routingAxisMoment L R := by
  obtain ⟨q,hq⟩ := cubic_six_divisible R
  let z := ∑ i : Fin R, (i.val+1)
  have hz : 2*z=R*(R+1) := fin_triangle R
  have hfirst : L*R*(R+1)/2=L*z := by
    have he : L*R*(R+1)=L*z*2 := by nlinarith
    rw [he,Nat.mul_div_cancel _ (by omega)]
  have hsecond : R*(R+1)*(2*R+1)/6=q := by
    rw [← hq]
    omega
  have hc := coordinateDistanceCount_closed L R hR
  have hle : q ≤ L*z := by nlinarith
  have hs := Nat.sub_add_cancel hle
  unfold routingAxisMoment
  rw [hfirst,hsecond]
  nlinarith

/-- The closed first Manhattan moment of the actual one-orientation list. -/
theorem pairManhattanSum_closed (d L R : ℕ) (hR : R ≤ L-1) :
    pairManhattanSum d L R=
      d*routingAxisMoment L R*(L*(2*R+1)-R*(R+1))^(d-1) := by
  have h := pairManhattanSum_twice d L R
  rw [coordinateDistanceCount_eq_twice_moment L R hR,coordinatePairCount_formula L R hR] at h
  nlinarith

theorem pairRoutingSum_add_length (d L R : ℕ) :
    pairRoutingSum d L R+(pairSeq d L R).length=pairManhattanSum d L R := by
  have hp (e) (he : e ∈ pairSeq d L R) : 1 ≤ latticeManhattan e.1 e.2 := by
    rcases e with ⟨x,y⟩
    apply latticeManhattan_pos
    intro h
    change x=y at h
    subst y
    exact pairSeq_no_self d L R x he
  have hs (xs : List (LatticeSite d L × LatticeSite d L))
      (hx : ∀ e ∈ xs, 1 ≤ latticeManhattan e.1 e.2) :
      (xs.map (fun e => latticeManhattan e.1 e.2-1)).sum+xs.length=
        (xs.map (fun e => latticeManhattan e.1 e.2)).sum := by
    induction xs with
    | nil => simp
    | cons e es ih =>
      have he := hx e (by simp)
      have ht := ih (fun a ha => hx a (by simp [ha]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact hs _ hp

theorem pairRoutingSum_closed (d L R : ℕ) (hR : R ≤ L-1) :
    pairRoutingSum d L R=
      d*routingAxisMoment L R*(L*(2*R+1)-R*(R+1))^(d-1)-(pairSeq d L R).length := by
  have h := pairRoutingSum_add_length d L R
  rw [pairManhattanSum_closed d L R hR] at h
  exact Nat.eq_sub_of_add_eq h

/-- Fully closed scalar form used by the executable resource planner. -/
theorem pairRoutingSum_formula (d L R : ℕ) (hR : R ≤ L-1) :
    pairRoutingSum d L R=
      d*routingAxisMoment L R*(L*(2*R+1)-R*(R+1))^(d-1)-
        ((L*(2*R+1)-R*(R+1))^d-L^d)/2 := by
  have hn := Nat.eq_div_of_mul_eq_right (by decide : 2 ≠ 0) (pairSeq_length_closed d L R hR)
  rw [pairRoutingSum_closed d L R hR,hn]

theorem pairRoutingSum_zero_dim (L R : ℕ) : pairRoutingSum 0 L R=0 := by
  have h := pairRoutingSum_add_length 0 L R
  have hm := pairManhattanSum_twice 0 L R
  simp only [Nat.zero_mul] at hm
  omega

theorem pairRoutingSum_zero_side (d R : ℕ) : pairRoutingSum d 0 R=0 := by
  rcases d with _ | d
  · exact pairRoutingSum_zero_dim 0 R
  · simp only [pairRoutingSum,pairSeq_zero_side (d+1) R (by omega),List.map_nil,List.sum_nil]

theorem pairRoutingSum_zero_cutoff (d L : ℕ) : pairRoutingSum d L 0=0 := by
  simp only [pairRoutingSum,pairSeq_zero_cutoff,List.map_nil,List.sum_nil]

/-- The support-level charge for one traversal-and-restoration policy. It is
zero on onsite supports and ℓ-1 on a distinct two-site support. -/
def supportRoutingCharge {d L : ℕ} (S : Finset (LatticeSite d L)) : ℕ :=
  (∑ x ∈ S, ∑ y ∈ S, latticeManhattan x y)/2-(S.card-1)

@[simp] theorem supportRoutingCharge_singleton {d L : ℕ} (x : LatticeSite d L) :
    supportRoutingCharge {x}=0 := by simp [supportRoutingCharge]

theorem supportRoutingCharge_pair {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    supportRoutingCharge {x,y}=latticeManhattan x y-1 := by
  simp only [supportRoutingCharge,Finset.sum_insert,Finset.mem_singleton,hxy,
    not_false_eq_true,Finset.sum_singleton,latticeManhattan_self,latticeManhattan_comm,
    zero_add,add_zero,Finset.card_insert_of_notMem,Finset.card_singleton]
  omega

private theorem localSourceStages_support_sum {V : Type} [Fintype V] [DecidableEq V]
    (base : List (LocalSource V)) (f : Finset V → ℕ) (k : ℕ) :
    ((localSourceStages base k).map (fun z => f z.1)).sum=
      2*5^k*(base.map (fun z => f z.1)).sum := by
  induction k with
  | zero =>
    simp only [localSourceStages,sourceScale,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.map_reverse,List.sum_reverse,pow_zero,mul_one]
    ring
  | succ k ih =>
    simp only [localSourceStages,sourceScale,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,ih,pow_succ]
    ring

theorem actualLatticeSources_routing_sum (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((actualLatticeSources d L R A B).map (fun z => supportRoutingCharge z.1)).sum=
      pairRoutingSum d L R := by
  simp only [actualLatticeSources,combinedHamiltonianSources,pairLedgerSources,
    List.map_append,List.sum_append,List.map_map,Function.comp_def,onsiteHamiltonianSource,
    pairHamiltonianSource,supportRoutingCharge_singleton,List.sum_map_zero,zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact supportRoutingCharge_pair e.1 e.2 ((pairSeqLedger d L R).noSelf e he)

/-- This list retains each signed recursive source occurrence and each segment.
Its exponential projection below is exactly the original Frozen word. -/
def actualRoutingVisits (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) : List (LocalSource (LatticeSite d L)) :=
  (List.replicate r (localSourceStages (actualLatticeSources d L R A B) k)).flatten

theorem actualRoutingVisits_word (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) (t : ℝ) :
    ((actualRoutingVisits d L R A B k r).map
      (fun z => NormedSpace.exp ((t/(r : ℝ)) • z.2)))=
      recursiveSuzukiWord ((actualLatticeSources d L R A B).map Prod.snd) k t r := by
  simp only [actualRoutingVisits,recursiveSuzukiWord,List.map_flatten,List.map_replicate]
  have he : (fun z : LocalSource (LatticeSite d L) =>
      NormedSpace.exp ((t/(r : ℝ)) • z.2))=
      (fun X => NormedSpace.exp ((t/(r : ℝ)) • X)) ∘ Prod.snd := rfl
  rw [he,← List.map_map,localSourceStages_map_snd]

/-- Charged SWAP requests for the standard round trip to an adjacent pair.
This is a cost ledger on actual visits, not a finite-gate synthesis theorem. -/
def actualRoutingSwapCharge (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) : ℕ :=
  ((actualRoutingVisits d L R A B k r).map (fun z => 2*supportRoutingCharge z.1)).sum

theorem actualRoutingSwapCharge_eq (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) :
    actualRoutingSwapCharge d L R A B k r=4*pairRoutingSum d L R*5^k*r := by
  unfold actualRoutingSwapCharge actualRoutingVisits
  rw [List.map_flatten,List.map_replicate,List.sum_flatten]
  simp only [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  have htwo (xs : List (LocalSource (LatticeSite d L))) :
      (xs.map (fun z => 2*supportRoutingCharge z.1)).sum=
        2*(xs.map (fun z => supportRoutingCharge z.1)).sum := by
    induction xs with
    | nil => simp
    | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [htwo,localSourceStages_support_sum,actualLatticeSources_routing_sum]
  norm_cast
  ring

theorem actualRoutingSwapCharge_closed (d L R : ℕ) (hR : R ≤ L-1)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) :
    actualRoutingSwapCharge d L R A B k r=
      4*(d*routingAxisMoment L R*(L*(2*R+1)-R*(R+1))^(d-1)-
        ((L*(2*R+1)-R*(R+1))^d-L^d)/2)*5^k*r := by
  rw [actualRoutingSwapCharge_eq,pairRoutingSum_formula d L R hR]

def actualRoutingCXCharge (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) : ℕ := 3*actualRoutingSwapCharge d L R A B k r

theorem actualRoutingCXCharge_eq (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) :
    actualRoutingCXCharge d L R A B k r=12*pairRoutingSum d L R*5^k*r := by
  rw [actualRoutingCXCharge,actualRoutingSwapCharge_eq]
  ring

#print axioms latticeManhattan
#print axioms latticeManhattan_comm
#print axioms latticeManhattan_self
#print axioms latticeManhattan_pos
#print axioms coordinateDistanceCount
#print axioms coordinateDistanceCount_closed
#print axioms pairManhattanSum
#print axioms pairRoutingSum
#print axioms pairManhattanSum_twice
#print axioms routingAxisMoment
#print axioms coordinateDistanceCount_eq_twice_moment
#print axioms pairManhattanSum_closed
#print axioms pairRoutingSum_add_length
#print axioms pairRoutingSum_closed
#print axioms pairRoutingSum_formula
#print axioms pairRoutingSum_zero_dim
#print axioms pairRoutingSum_zero_side
#print axioms pairRoutingSum_zero_cutoff
#print axioms supportRoutingCharge
#print axioms supportRoutingCharge_singleton
#print axioms supportRoutingCharge_pair
#print axioms actualLatticeSources_routing_sum
#print axioms actualRoutingVisits
#print axioms actualRoutingVisits_word
#print axioms actualRoutingSwapCharge
#print axioms actualRoutingSwapCharge_eq
#print axioms actualRoutingSwapCharge_closed
#print axioms actualRoutingCXCharge
#print axioms actualRoutingCXCharge_eq
end TrotterLongRangeResearch
