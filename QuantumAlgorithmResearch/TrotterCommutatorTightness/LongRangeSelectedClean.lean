import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedEmbedding
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePermutationClean
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeCleanAncillaBridge

/-! A helper-first local lift acting on the full zero-filled global input.
Spectator data remain arbitrary, and every auxiliary output row is retained. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def helperFirstEquiv (n : ℕ) :
    ((Fin n → Fin 2) ⊕ (Fin n → Fin 2)) ≃ (Fin (n+1) → Fin 2) where
  toFun := Sum.elim (fun x : Fin n → Fin 2 => Fin.cons (0 : Fin 2) x)
    (fun x : Fin n → Fin 2 => Fin.cons (1 : Fin 2) x)
  invFun x := if x 0=0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)
  left_inv x := by cases x <;> simp
  right_inv x := by
    by_cases hx : x 0=0
    · simpa [hx] using Fin.cons_self_tail x
    · have h : x 0=1 := by have hb := (x 0).isLt; omega
      simpa [hx,h] using Fin.cons_self_tail x

def helperFirstLift {n : ℕ}
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin (n+1) → Fin 2) (Fin (n+1) → Fin 2) ℂ :=
  relabelGate (helperFirstEquiv n) (cleanAncillaLift U)

theorem helperFirstLift_zero_column {n : ℕ}
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (p : Fin (n+1) → Fin 2) (x : Fin n → Fin 2) :
    helperFirstLift U p (Fin.cons 0 x)=
      if p 0=0 then U (Fin.tail p) x else 0 := by
  change cleanAncillaLift U
    (if p 0=0 then Sum.inl (Fin.tail p) else Sum.inr (Fin.tail p)) (Sum.inl x)=_
  split_ifs <;> rfl

theorem helperFirstLift_unitary {n : ℕ}
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    helperFirstLift U ∈ Matrix.unitaryGroup (Fin (n+1) → Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup (helperFirstEquiv n) _).2 (cleanAncillaLift_unitary U hU)

variable {D P : Type*}

def selectedCleanBits (ι : D → P) (x : D → Fin 2) : P → Fin 2 :=
  Function.extend ι x (fun _ => 0)

theorem selectedCleanBits_data (ι : D ↪ P) (x : D → Fin 2) (d : D) :
    selectedCleanBits ι x (ι d)=x d :=
  ι.injective.extend_apply x (fun _ => 0) d

theorem selectedCleanBits_aux (ι : D ↪ P) (x : D → Fin 2) (p : P)
    (hp : p ∉ Set.range ι) : selectedCleanBits ι x p=0 :=
  Function.extend_apply' x (fun _ => 0) p hp

def selectedCleanInputFin2 (ι : D ↪ P) : Matrix (P → Fin 2) (D → Fin 2) ℂ :=
  fun p x => if p=selectedCleanBits ι x then 1 else 0

def helperSelectedWires {n : ℕ} (s : Fin n ↪ D) (ι : D ↪ P) (h : P)
    (hh : h ∉ Set.range ι) : Fin (n+1) ↪ P where
  toFun := Fin.cons h (fun i => ι (s i))
  inj' := by
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · intro _; rfl
      · intro hij; exact False.elim (hh ⟨s b,hij.symm⟩)
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · intro hij; exact False.elim (hh ⟨s a,hij⟩)
      · intro hij; exact congrArg Fin.succ (s.injective (ι.injective hij))

theorem helperSelectedWires_zero {n : ℕ} (s : Fin n ↪ D) (ι : D ↪ P)
    (h : P) (hh : h ∉ Set.range ι) : helperSelectedWires s ι h hh 0=h := rfl

theorem helperSelectedWires_succ {n : ℕ} (s : Fin n ↪ D) (ι : D ↪ P)
    (h : P) (hh : h ∉ Set.range ι) (i : Fin n) :
    helperSelectedWires s ι h hh i.succ=ι (s i) := rfl

theorem selectedCleanBits_helper_restrict {n : ℕ} (s : Fin n ↪ D) (ι : D ↪ P)
    (h : P) (hh : h ∉ Set.range ι) (x : D → Fin 2) :
    selectedCleanBits ι x ∘ helperSelectedWires s ι h hh=Fin.cons 0 (x ∘ s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact selectedCleanBits_aux ι x h hh
  · exact selectedCleanBits_data ι x (s j)

theorem helperSelectedWires_range {n : ℕ} (s : Fin n ↪ D) (ι : D ↪ P)
    (h : P) (hh : h ∉ Set.range ι) (p : P) :
    p ∈ Set.range (helperSelectedWires s ι h hh) ↔
      p=h ∨ ∃ i : Fin n, ι (s i)=p := by
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi; exact Or.inl hi.symm
    · intro hi; exact Or.inr ⟨j,hi⟩
  · rintro (rfl | ⟨i,hi⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,hi⟩

theorem helperSelectedWires_conditions {n : ℕ} (s : Fin n ↪ D) (ι : D ↪ P)
    (h : P) (hh : h ∉ Set.range ι) (p : P → Fin 2) (x : D → Fin 2) :
    ((∀ q, q ∉ Set.range (helperSelectedWires s ι h hh) →
        p q=selectedCleanBits ι x q) ∧ p h=0) ↔
      ((∀ q, q ∉ Set.range ι → p q=0) ∧
        ∀ d, d ∉ Set.range s → p (ι d)=x d) := by
  constructor
  · rintro ⟨hout,hzero⟩
    constructor
    · intro q hq
      by_cases he : q=h
      · exact (congrArg p he).trans hzero
      · have hqw : q ∉ Set.range (helperSelectedWires s ι h hh) := by
          intro hw
          rcases (helperSelectedWires_range s ι h hh q).mp hw with hw | ⟨i,hi⟩
          · exact he hw
          · exact hq ⟨s i,hi⟩
        exact (hout q hqw).trans (selectedCleanBits_aux ι x q hq)
    · intro d hd
      have hqw : ι d ∉ Set.range (helperSelectedWires s ι h hh) := by
        intro hw
        rcases (helperSelectedWires_range s ι h hh (ι d)).mp hw with hw | ⟨i,hi⟩
        · exact hh ⟨d,hw⟩
        · exact hd ⟨i,ι.injective hi⟩
      exact (hout (ι d) hqw).trans (selectedCleanBits_data ι x d)
  · rintro ⟨haux,hdata⟩
    refine ⟨?_,haux h hh⟩
    intro q hq
    by_cases hqi : q ∈ Set.range ι
    · obtain ⟨d,rfl⟩ := hqi
      have hd : d ∉ Set.range s := by
        rintro ⟨i,hi⟩
        exact hq ⟨i.succ,by change ι (s i)=ι d; rw [hi]⟩
      exact (hdata d hd).trans (selectedCleanBits_data ι x d).symm
    · exact (haux q hqi).trans (selectedCleanBits_aux ι x q hqi).symm

theorem selectedCleanBits_eq_iff (ι : D ↪ P) (p : P → Fin 2) (x : D → Fin 2) :
    p=selectedCleanBits ι x ↔
      (∀ q, q ∉ Set.range ι → p q=0) ∧ p ∘ ι=x := by
  constructor
  · rintro rfl
    refine ⟨selectedCleanBits_aux ι x,?_⟩
    funext d
    exact selectedCleanBits_data ι x d
  · rintro ⟨ha,hx⟩
    funext q
    by_cases hq : q ∈ Set.range ι
    · obtain ⟨d,rfl⟩ := hq
      exact (congrFun hx d).trans (selectedCleanBits_data ι x d).symm
    · exact (ha q hq).trans (selectedCleanBits_aux ι x q hq).symm

variable [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]

theorem selectedCleanInputFin2_mul_entry (ι : D ↪ P)
    (B : Matrix (D → Fin 2) (D → Fin 2) ℂ) (p : P → Fin 2) (x : D → Fin 2) :
    (selectedCleanInputFin2 ι*B) p x=
      if (∀ q, q ∉ Set.range ι → p q=0) then B (p ∘ ι) x else 0 := by
  simp only [Matrix.mul_apply,selectedCleanInputFin2]
  by_cases hp : ∀ q, q ∉ Set.range ι → p q=0
  · rw [if_pos hp]
    calc
      _ = ∑ y, if y=p ∘ ι then B y x else 0 := by
        apply Finset.sum_congr rfl
        intro y _hy
        by_cases he : y=p ∘ ι
        · subst y
          have hc : p=selectedCleanBits ι (p ∘ ι) :=
            (selectedCleanBits_eq_iff ι p (p ∘ ι)).2 ⟨hp,rfl⟩
          rw [if_pos hc,if_pos rfl,one_mul]
        · have hc : p ≠ selectedCleanBits ι y := by
            intro hc
            exact he ((selectedCleanBits_eq_iff ι p y).1 hc).2.symm
          rw [if_neg hc,if_neg he,zero_mul]
      _ = _ := by simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro y _hy
    have hc : p ≠ selectedCleanBits ι y := by
      intro hc
      exact hp ((selectedCleanBits_eq_iff ι p y).1 hc).1
    rw [if_neg hc,zero_mul]

omit [Fintype D] [DecidableEq D] in
theorem mul_selectedCleanInputFin2_entry (ι : D ↪ P)
    (A : Matrix (P → Fin 2) (P → Fin 2) ℂ) (p : P → Fin 2) (x : D → Fin 2) :
    (A*selectedCleanInputFin2 ι) p x=A p (selectedCleanBits ι x) := by
  simp [Matrix.mul_apply,selectedCleanInputFin2]

omit [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] in
theorem selectedCleanBits_bool (ι : D ↪ P) (x : D → Fin 2) :
    latticeFin2BoolEquiv P (selectedCleanBits ι x)=
      globalCleanBits ι (latticeFin2BoolEquiv D x) := by
  funext q
  by_cases hq : q ∈ Set.range ι
  · obtain ⟨d,rfl⟩ := hq
    change boolEquivFin2.symm (selectedCleanBits ι x (ι d))=_
    rw [selectedCleanBits_data,globalCleanBits_data ι ι.injective]
    rfl
  · change boolEquivFin2.symm (selectedCleanBits ι x q)=_
    rw [selectedCleanBits_aux ι x q hq,globalCleanBits_aux ι _ q hq]
    rfl

omit [Fintype D] [DecidableEq D] [DecidableEq P] in
theorem cleanFin2Input_selected_entry (ι : D ↪ P) (p : P → Bool) (x : D → Fin 2) :
    cleanFin2Input ι p x=
      selectedCleanInputFin2 ι ((latticeFin2BoolEquiv P).symm p) x := by
  have he : p=globalCleanBits ι (latticeFin2BoolEquiv D x) ↔
      (latticeFin2BoolEquiv P).symm p=selectedCleanBits ι x := by
    rw [← selectedCleanBits_bool ι x]
    exact (Equiv.symm_apply_eq (latticeFin2BoolEquiv P)).symm
  simp only [cleanFin2Input,globalCleanInput,selectedCleanInputFin2,he]
  split_ifs <;> rfl

theorem selectedClean_bool_intertwining (ι : D ↪ P)
    (A : Matrix (P → Fin 2) (P → Fin 2) ℂ)
    (B : Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (hAB : A*selectedCleanInputFin2 ι=selectedCleanInputFin2 ι*B) :
    physicalFin2BoolRelabel A*cleanFin2Input ι=cleanFin2Input ι*B := by
  ext p x
  have hs := (latticeFin2BoolEquiv P).symm.sum_comp
    (fun q => A ((latticeFin2BoolEquiv P).symm p) q*selectedCleanInputFin2 ι q x)
  calc
    (physicalFin2BoolRelabel A*cleanFin2Input ι) p x=
        (A*selectedCleanInputFin2 ι) ((latticeFin2BoolEquiv P).symm p) x := by
      simpa only [Matrix.mul_apply,physicalFin2BoolRelabel,relabelGate,
        Matrix.reindex_apply,Matrix.submatrix_apply,cleanFin2Input_selected_entry] using hs
    _ = (selectedCleanInputFin2 ι*B) ((latticeFin2BoolEquiv P).symm p) x :=
      congrFun (congrFun hAB _) x
    _ = (cleanFin2Input ι*B) p x := by
      simp only [Matrix.mul_apply,cleanFin2Input_selected_entry]

theorem helperFirstLift_selected_intertwining_fin2 {n : ℕ}
    (s : Fin n ↪ D) (ι : D ↪ P) (h : P) (hh : h ∉ Set.range ι)
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    embedSelected (helperSelectedWires s ι h hh) (helperFirstLift U)*selectedCleanInputFin2 ι=
      selectedCleanInputFin2 ι*embedSelected s U := by
  ext p x
  rw [mul_selectedCleanInputFin2_entry,selectedCleanInputFin2_mul_entry]
  simp only [embedSelected_apply,selectedCleanBits_helper_restrict,helperFirstLift_zero_column]
  have htail : Fin.tail (p ∘ helperSelectedWires s ι h hh)=(p ∘ ι) ∘ s := rfl
  have hhead : (p ∘ helperSelectedWires s ι h hh) 0=p h := rfl
  rw [htail,hhead,← ite_and,← ite_and]
  simp only [helperSelectedWires_conditions,Function.comp_apply]

/-- Full global rectangular equality, with helper at local wire zero and all
unselected logical data arbitrary. No global clean error is a premise. -/
theorem helperFirstLift_selected_intertwining {n : ℕ}
    (s : Fin n ↪ D) (ι : D ↪ P) (h : P) (hh : h ∉ Set.range ι)
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    physicalFin2BoolRelabel
        (embedSelected (helperSelectedWires s ι h hh) (helperFirstLift U))*cleanFin2Input ι=
      cleanFin2Input ι*embedSelected s U :=
  selectedClean_bool_intertwining ι _ _
    (helperFirstLift_selected_intertwining_fin2 s ι h hh U)

omit [DecidableEq D] in
theorem cleanFin2Input_isometry (ι : D ↪ P) :
    (cleanFin2Input ι)ᴴ*cleanFin2Input ι=1 := by
  have hf : Function.Injective
      (fun x : D → Fin 2 => globalCleanBits ι (latticeFin2BoolEquiv D x)) :=
    (globalCleanBits_injective ι ι.injective).comp (latticeFin2BoolEquiv D).injective
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,cleanFin2Input,globalCleanInput]
  simp [Matrix.one_apply,hf.eq_iff,eq_comm]

theorem cleanFin2Input_norm (ι : D ↪ P) : ‖cleanFin2Input ι‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (cleanFin2Input ι)
  rw [cleanFin2Input_isometry,norm_one] at h
  nlinarith [norm_nonneg (cleanFin2Input ι)]

#print axioms helperFirstEquiv
#print axioms helperFirstLift
#print axioms helperFirstLift_zero_column
#print axioms helperFirstLift_unitary
#print axioms selectedCleanBits
#print axioms selectedCleanBits_data
#print axioms selectedCleanBits_aux
#print axioms selectedCleanInputFin2
#print axioms helperSelectedWires
#print axioms helperSelectedWires_zero
#print axioms helperSelectedWires_succ
#print axioms selectedCleanBits_helper_restrict
#print axioms helperSelectedWires_range
#print axioms helperSelectedWires_conditions
#print axioms selectedCleanBits_eq_iff
#print axioms selectedCleanInputFin2_mul_entry
#print axioms mul_selectedCleanInputFin2_entry
#print axioms selectedCleanBits_bool
#print axioms cleanFin2Input_selected_entry
#print axioms selectedClean_bool_intertwining
#print axioms helperFirstLift_selected_intertwining_fin2
#print axioms helperFirstLift_selected_intertwining
#print axioms cleanFin2Input_isometry
#print axioms cleanFin2Input_norm
end TrotterLongRangeResearch
