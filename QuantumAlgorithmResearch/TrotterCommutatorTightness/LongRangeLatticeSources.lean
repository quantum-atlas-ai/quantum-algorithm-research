import Qatlib.Concepts.FiniteLattice.ShellBounds.LongRangeLatticeShells
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePairLedger
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Ordered finite source labels. Coordinates are enumerated with the first
coordinate outermost, then pairs with signed displacement outermost. Matrix
values are never sorted or deduplicated. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeDist_comm
  latticeDist_eq_zero_iff)
open Matrix
open scoped Classical BigOperators

def cubeSeq : (d L : ℕ) → List (LatticeSite d L)
  | 0, _ => [Fin.elim0]
  | d+1, L => (List.finRange L).flatMap fun a =>
      (cubeSeq d L).map (Fin.cons a)

theorem mem_cubeSeq (d L : ℕ) (x : LatticeSite d L) : x ∈ cubeSeq d L := by
  induction d with
  | zero =>
    have hx : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [cubeSeq, hx]
  | succ d ih =>
    have hx : x = Fin.cons (x 0) (fun i => x i.succ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hx]
    apply List.mem_flatMap.mpr
    refine ⟨x 0, by simp, ?_⟩
    exact List.mem_map.mpr ⟨_, ih (fun i => x i.succ), rfl⟩

theorem cubeSeq_nodup (d L : ℕ) : (cubeSeq d L).Nodup := by
  induction d with
  | zero => simp [cubeSeq]
  | succ d ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro a _
      apply ih.map
      intro x y h
      funext i
      exact congrFun h i.succ
    · apply (List.nodup_finRange L).imp
      intro a b hab z hz1 hz2
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hz1
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hz2
      have h := congrFun (hx.trans hy.symm) 0
      exact hab h

theorem cubeSeq_length (d L : ℕ) : (cubeSeq d L).length = L^d := by
  induction d with
  | zero => simp [cubeSeq]
  | succ d ih =>
    simp [cubeSeq, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

def latticeDisplacement {d L : ℕ} (x y : LatticeSite d L) : Fin d → ℤ :=
  fun i => ((y i).val : ℤ)-((x i).val : ℤ)

/-- Python tuple comparison with the zero tuple: its first nonzero entry is positive. -/
def FirstPositive {d : ℕ} (v : Fin d → ℤ) : Prop :=
  ∃ j, 0 < v j ∧ ∀ i, i < j → v i = 0

def offsetSeq (d R : ℕ) : List (Fin d → ℤ) :=
  ((cubeSeq d (2*R+1)).map (fun z i => ((z i).val : ℤ)-(R : ℤ))).filter
    (fun v => decide (FirstPositive v))

theorem offsetSeq_nodup (d R : ℕ) : (offsetSeq d R).Nodup := by
  apply List.Nodup.filter
  apply (cubeSeq_nodup d (2*R+1)).map
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp only at hi
  omega

theorem mem_offsetSeq {d : ℕ} (R : ℕ) (v : Fin d → ℤ) :
    v ∈ offsetSeq d R ↔ FirstPositive v ∧ ∀ i, -(R : ℤ) ≤ v i ∧ v i ≤ R := by
  constructor
  · intro hv
    obtain ⟨hv, hp⟩ := List.mem_filter.mp hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    refine ⟨of_decide_eq_true hp, ?_⟩
    intro i
    have hi := (z i).isLt
    change -(R : ℤ) ≤ ((z i).val : ℤ)-R ∧ ((z i).val : ℤ)-R ≤ R
    constructor <;> omega
  · rintro ⟨hp,hv⟩
    let z : LatticeSite d (2*R+1) := fun i =>
      ⟨(v i+(R : ℤ)).toNat, by have hi := hv i; omega⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨z,mem_cubeSeq _ _ z,?_⟩, by simpa using hp⟩
    funext i
    have hi := hv i
    simp only [z]
    omega

private def validShift {d L : ℕ} (x : LatticeSite d L) (v : Fin d → ℤ) : Prop :=
  ∀ i, 0 ≤ ((x i).val : ℤ)+v i ∧ ((x i).val : ℤ)+v i < L

private def shiftedSite {d L : ℕ} (x : LatticeSite d L) (v : Fin d → ℤ)
    (h : validShift x v) : LatticeSite d L := fun i =>
  ⟨(((x i).val : ℤ)+v i).toNat, by have hi := h i; omega⟩

private def pairAtOffset {d L : ℕ} (v : Fin d → ℤ) (x : LatticeSite d L) :
    Option (LatticeSite d L × LatticeSite d L) :=
  if h : validShift x v then some (x,shiftedSite x v h) else none

private theorem mem_pairAtOffset {d L : ℕ} (v : Fin d → ℤ)
    (x y z : LatticeSite d L) :
    (y,z) ∈ pairAtOffset v x ↔ y=x ∧ latticeDisplacement x z=v := by
  unfold pairAtOffset
  split_ifs with h
  · simp only [Option.mem_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,hz⟩
      refine ⟨rfl,?_⟩
      rw [← hz]
      funext i
      have hi := h i
      simp only [latticeDisplacement,shiftedSite]
      omega
    · rintro ⟨rfl,hz⟩
      refine ⟨rfl,?_⟩
      funext i
      apply Fin.ext
      have hi := congrFun hz i
      dsimp only [latticeDisplacement] at hi
      simp only [shiftedSite]
      omega
  · simp only [Option.not_mem_none, false_iff]
    rintro ⟨rfl,hz⟩
    apply h
    intro i
    have hi := congrFun hz i
    dsimp only [latticeDisplacement] at hi
    have hzi := (z i).isLt
    constructor <;> omega

def pairOffsetBlock (d L : ℕ) (v : Fin d → ℤ) :
    List (LatticeSite d L × LatticeSite d L) :=
  (cubeSeq d L).filterMap (pairAtOffset v)

theorem mem_pairOffsetBlock {d L : ℕ} (v : Fin d → ℤ) (x y : LatticeSite d L) :
    (x,y) ∈ pairOffsetBlock d L v ↔ latticeDisplacement x y=v := by
  constructor
  · intro h
    obtain ⟨z,_,hp⟩ := List.mem_filterMap.mp h
    have hz := (mem_pairAtOffset v z x y).mp (Option.mem_def.mpr hp)
    simpa only [← hz.1] using hz.2
  · intro h
    exact List.mem_filterMap.mpr ⟨x,mem_cubeSeq _ _ x,
      Option.mem_def.mp ((mem_pairAtOffset v x x y).mpr ⟨rfl,h⟩)⟩

theorem pairOffsetBlock_nodup (d L : ℕ) (v : Fin d → ℤ) :
    (pairOffsetBlock d L v).Nodup := by
  apply List.Nodup.filterMap _ (cubeSeq_nodup d L)
  intro x y p hx hy
  rcases p with ⟨a,b⟩
  have hx' := (mem_pairAtOffset v x a b).mp hx
  have hy' := (mem_pairAtOffset v y a b).mp hy
  exact hx'.1.symm.trans hy'.1

def pairSeq (d L R : ℕ) : List (LatticeSite d L × LatticeSite d L) :=
  (offsetSeq d R).flatMap (pairOffsetBlock d L)

theorem pairSeq_nodup (d L R : ℕ) : (pairSeq d L R).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _
    exact pairOffsetBlock_nodup d L v
  · apply (offsetSeq_nodup d R).imp
    intro v w hvw p hp hq
    rcases p with ⟨x,y⟩
    have hp' := (mem_pairOffsetBlock v x y).mp hp
    have hq' := (mem_pairOffsetBlock w x y).mp hq
    exact hvw (hp'.symm.trans hq')

private theorem dist_le_iff_displacement {d L : ℕ} (x y : LatticeSite d L) (R : ℕ) :
    latticeDist x y ≤ R ↔ ∀ i, -(R : ℤ) ≤ latticeDisplacement x y i ∧
      latticeDisplacement x y i ≤ R := by
  constructor
  · intro h i
    have hi : Nat.dist (x i).val (y i).val ≤ latticeDist x y :=
      Finset.le_sup (f := fun j : Fin d => Nat.dist (x j).val (y j).val)
        (Finset.mem_univ i)
    dsimp only [latticeDisplacement]
    unfold Nat.dist at hi
    constructor <;> omega
  · intro h
    apply Finset.sup_le
    intro i _
    have hi := h i
    dsimp only [latticeDisplacement] at hi
    unfold Nat.dist
    omega

theorem mem_pairSeq {d L : ℕ} (R : ℕ) (x y : LatticeSite d L) :
    (x,y) ∈ pairSeq d L R ↔ FirstPositive (latticeDisplacement x y) ∧
      latticeDist x y ≤ R := by
  simp only [pairSeq, List.mem_flatMap, mem_pairOffsetBlock]
  constructor
  · rintro ⟨v,hv,hxy⟩
    rw [← hxy] at hv
    exact ⟨((mem_offsetSeq R _).mp hv).1,
      (dist_le_iff_displacement x y R).mpr ((mem_offsetSeq R _).mp hv).2⟩
  · rintro ⟨hp,hd⟩
    exact ⟨_,(mem_offsetSeq R _).mpr ⟨hp,(dist_le_iff_displacement x y R).mp hd⟩,rfl⟩

theorem pairSeq_no_self (d L R : ℕ) (x : LatticeSite d L) :
    (x,x) ∉ pairSeq d L R := by
  intro h
  obtain ⟨j,hj,_⟩ := ((mem_pairSeq R x x).mp h).1
  simp only [latticeDisplacement,sub_self] at hj
  omega

private theorem firstPositive_not_reverse {d L : ℕ} (x y : LatticeSite d L)
    (h : FirstPositive (latticeDisplacement x y)) :
    ¬ FirstPositive (latticeDisplacement y x) := by
  rintro ⟨k,hk,hkzero⟩
  obtain ⟨j,hj,hjzero⟩ := h
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hz := hkzero j hjk
    dsimp only [latticeDisplacement] at hz hj
    omega
  · dsimp only [latticeDisplacement] at hk hj
    omega
  · have hz := hjzero k hkj
    dsimp only [latticeDisplacement] at hz hk
    omega

theorem pairSeq_no_reverse {d L : ℕ} (R : ℕ) (x y : LatticeSite d L)
    (h : (x,y) ∈ pairSeq d L R) : (y,x) ∉ pairSeq d L R := by
  intro hr
  exact firstPositive_not_reverse x y ((mem_pairSeq R x y).mp h).1
    ((mem_pairSeq R y x).mp hr).1

private theorem firstPositive_or_reverse {d L : ℕ} (x y : LatticeSite d L)
    (hne : x ≠ y) : FirstPositive (latticeDisplacement x y) ∨
      FirstPositive (latticeDisplacement y x) := by
  let s : Finset (Fin d) := Finset.univ.filter (fun i => x i ≠ y i)
  have hs : s.Nonempty := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  let j := s.min' hs
  have hj : x j ≠ y j := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hz (i : Fin d) (hij : i < j) : x i = y i := by
    by_contra hi
    have hmem : i ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact hi
    have hmin : j ≤ i := Finset.min'_le s i hmem
    exact (not_le_of_gt hij) hmin
  have hval : (x j).val ≠ (y j).val := fun h => hj (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · left
    refine ⟨j,?_,?_⟩
    · dsimp only [latticeDisplacement]
      omega
    · intro i hij
      simp only [latticeDisplacement,hz i hij,sub_self]
  · right
    refine ⟨j,?_,?_⟩
    · dsimp only [latticeDisplacement]
      omega
    · intro i hij
      simp only [latticeDisplacement,hz i hij,sub_self]

/-- Every distinct retained pair occurs, in exactly one endpoint direction. -/
theorem pairSeq_unordered_complete {d L : ℕ} (R : ℕ) (x y : LatticeSite d L)
    (hne : x ≠ y) (hdist : latticeDist x y ≤ R) :
    ((x,y) ∈ pairSeq d L R ∨ (y,x) ∈ pairSeq d L R) ∧
      ¬ ((x,y) ∈ pairSeq d L R ∧ (y,x) ∈ pairSeq d L R) := by
  refine ⟨?_,?_⟩
  · rcases firstPositive_or_reverse x y hne with h | h
    · exact Or.inl ((mem_pairSeq R x y).mpr ⟨h,hdist⟩)
    · exact Or.inr ((mem_pairSeq R y x).mpr ⟨h,by simpa only [latticeDist_comm] using hdist⟩)
  · rintro ⟨hxy,hyx⟩
    exact pairSeq_no_reverse R x y hxy hyx

/-- This permutation is for additive Hamiltonian sums only. It does not
claim that permutation preserves the noncommutative execution product. -/
theorem pairSeq_cutoff_perm {d L : ℕ} (R Q : ℕ) (hQR : Q ≤ R) :
    (pairSeq d L Q).Perm ((pairSeq d L R).filter (fun e => decide (latticeDist e.1 e.2 ≤ Q))) := by
  apply (List.perm_ext_iff_of_nodup (pairSeq_nodup d L Q)
    ((pairSeq_nodup d L R).filter _)).mpr
  rintro ⟨x,y⟩
  simp only [List.mem_filter,decide_eq_true_eq,mem_pairSeq]
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨⟨hp,hd.trans hQR⟩,hd⟩
  · rintro ⟨⟨hp,_⟩,hd⟩
    exact ⟨hp,hd⟩

def latticeSourceSeq (d L R : ℕ) :
    List (LatticeSite d L ⊕ (LatticeSite d L × LatticeSite d L)) :=
  (cubeSeq d L).map Sum.inl ++ (pairSeq d L R).map Sum.inr

theorem latticeSourceSeq_nodup (d L R : ℕ) : (latticeSourceSeq d L R).Nodup := by
  apply List.Nodup.append
  · exact (cubeSeq_nodup d L).map Sum.inl_injective
  · exact (pairSeq_nodup d L R).map Sum.inr_injective
  · intro z hz1 hz2
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hz1
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hz2
    exact Sum.inl_ne_inr (hx.trans hy.symm)

theorem latticeSourceSeq_length (d L R : ℕ) :
    (latticeSourceSeq d L R).length = L^d+(pairSeq d L R).length := by
  simp only [latticeSourceSeq,List.length_append,List.length_map,cubeSeq_length]

theorem latticeSourceSeq_onsite {d L : ℕ} (R : ℕ) (x : LatticeSite d L) :
    Sum.inl x ∈ latticeSourceSeq d L R := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨x,mem_cubeSeq _ _ x,rfl⟩)

theorem latticeSourceSeq_pair {d L : ℕ} (R : ℕ) (x y : LatticeSite d L) :
    Sum.inr (x,y) ∈ latticeSourceSeq d L R ↔
      FirstPositive (latticeDisplacement x y) ∧ latticeDist x y ≤ R := by
  simpa only [latticeSourceSeq,List.mem_append,List.mem_map,Sum.inl_ne_inr,
    exists_false,and_false,false_or,Sum.inr.injEq,exists_eq_right] using mem_pairSeq R x y

/-- The retained origins have precisely the original cube order. -/
theorem pairOffsetBlock_origins (d L : ℕ) (v : Fin d → ℤ) :
    (pairOffsetBlock d L v).map Prod.fst =
      (cubeSeq d L).filter (fun x => decide (∀ i,
        0 ≤ ((x i).val : ℤ)+v i ∧ ((x i).val : ℤ)+v i < L)) := by
  rw [pairOffsetBlock,List.map_filterMap]
  have hf : (fun x : LatticeSite d L => (pairAtOffset v x).map Prod.fst) =
      (Option.guard (fun x => decide (validShift x v))) := by
    funext x
    unfold pairAtOffset Option.guard
    split_ifs <;> simp_all
  rw [hf,List.filterMap_eq_filter]
  apply List.filter_congr
  intro x _
  exact decide_eq_decide.mpr Iff.rfl

/-- Coordinate bounds used by Python's range(max(0,-v), L-max(0,v)). -/
theorem lattice_origin_bounds {d L : ℕ} (x : LatticeSite d L) (v : Fin d → ℤ) :
    (∀ i, 0 ≤ ((x i).val : ℤ)+v i ∧ ((x i).val : ℤ)+v i < L) ↔
      ∀ i, max 0 (-v i) ≤ ((x i).val : ℤ) ∧
        ((x i).val : ℤ) < (L : ℤ)-max 0 (v i) := by
  apply forall_congr'
  intro i
  have hi := (x i).isLt
  omega

theorem cubeSeq_zero_side (d : ℕ) (hd : 0 < d) : cubeSeq d 0 = [] := by
  cases d with
  | zero => omega
  | succ d => simp [cubeSeq]

theorem pairSeq_zero_side (d R : ℕ) (hd : 0 < d) : pairSeq d 0 R = [] := by
  simp [pairSeq,pairOffsetBlock,cubeSeq_zero_side d hd]

theorem pairSeq_zero_cutoff (d L : ℕ) : pairSeq d L 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨x,y⟩ h
  have hd := ((mem_pairSeq 0 x y).mp h).2
  have heq := (latticeDist_eq_zero_iff x y).mp (Nat.eq_zero_of_le_zero hd)
  subst y
  exact pairSeq_no_self d L 0 x h

def pairSeqLedger (d L R : ℕ) : OrientedPairLedger (LatticeSite d L) where
  edges := pairSeq d L R
  nodup := pairSeq_nodup d L R
  noSelf := by
    rintro ⟨x,y⟩ h hxy
    change x=y at hxy
    subst y
    exact pairSeq_no_self d L R x h
  noReverse := by
    rintro ⟨x,y⟩ h
    exact pairSeq_no_reverse R x y h

theorem pairSeqLedger_edges (d L R : ℕ) : (pairSeqLedger d L R).edges = pairSeq d L R := rfl

def actualLatticeSources (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    List (LocalSource (LatticeSite d L)) :=
  combinedHamiltonianSources (cubeSeq d L) (pairSeqLedger d L R) A B

theorem actualLatticeSources_length (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (actualLatticeSources d L R A B).length = L^d+(pairSeq d L R).length := by
  simp only [actualLatticeSources,combinedHamiltonianSources,pairLedgerSources,
    List.length_append,List.length_map,cubeSeq_length,pairSeqLedger_edges]

theorem actualLatticeSources_spec (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L R, (B e).IsHermitian) :
    ∀ z ∈ actualLatticeSources d L R A B,
      TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 :=
  combinedSources_spec (cubeSeq d L) (pairSeqLedger d L R) A B hA hB

#print axioms cubeSeq
#print axioms mem_cubeSeq
#print axioms cubeSeq_nodup
#print axioms cubeSeq_length
#print axioms latticeDisplacement
#print axioms FirstPositive
#print axioms offsetSeq
#print axioms offsetSeq_nodup
#print axioms mem_offsetSeq
#print axioms pairOffsetBlock
#print axioms mem_pairOffsetBlock
#print axioms pairOffsetBlock_nodup
#print axioms pairSeq
#print axioms pairSeq_nodup
#print axioms mem_pairSeq
#print axioms pairSeq_no_self
#print axioms pairSeq_no_reverse
#print axioms pairSeq_unordered_complete
#print axioms pairSeq_cutoff_perm
#print axioms latticeSourceSeq
#print axioms latticeSourceSeq_nodup
#print axioms latticeSourceSeq_length
#print axioms latticeSourceSeq_onsite
#print axioms latticeSourceSeq_pair
#print axioms pairOffsetBlock_origins
#print axioms lattice_origin_bounds
#print axioms cubeSeq_zero_side
#print axioms pairSeq_zero_side
#print axioms pairSeq_zero_cutoff
#print axioms pairSeqLedger
#print axioms pairSeqLedger_edges
#print axioms actualLatticeSources
#print axioms actualLatticeSources_length
#print axioms actualLatticeSources_spec
end TrotterLongRangeResearch
