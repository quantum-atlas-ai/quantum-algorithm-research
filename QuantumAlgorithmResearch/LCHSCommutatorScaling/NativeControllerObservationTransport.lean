import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReferenceRate
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerPositive
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Pure finite-list transport from the frozen Observation-resolved operator
law. Observation is not assumed finite. Only the two lists' actual supports
are used; duplicates and zero-operator leaves are preserved. Classical price
is read from each actual receipt and is NOT a public Observation field.

The original-input consequence below is conditional on the observation law
and an actual pathwise price bound. These are internal composition hypotheses,
not a proof of G110 or new original-input caller promises.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ObservationTransport
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ComplexOrder

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps
  NativeWord.expectedOutput NativeInitialized.emittedSteps Matrix.trace

def fibreSum {α β V : Type} [AddCommMonoid V] [DecidableEq β]
    (xs : List α) (key : α → β) (value : α → V) (o : β) : V :=
  (xs.map fun x => if key x=o then value x else 0).sum

def predicateSum {α β V : Type} [AddCommMonoid V]
    (xs : List α) (key : α → β) (value : α → V) (E : β → Prop) : V :=
  (xs.map fun x => if E (key x) then value x else 0).sum

/-- A finite support partitions a list sum without removing duplicate entries.
The predicate is a proof-side observation test, never a runtime computation. -/
theorem sum_fibres_predicate {α β V : Type} [AddCommMonoid V] [DecidableEq β]
    (xs : List α) (key : α → β) (value : α → V) (support : Finset β)
    (hSupport : ∀ x∈xs,key x∈support) (E : β → Prop) :
    (∑ o∈support,if E o then fibreSum xs key value o else 0)=
      predicateSum xs key value E := by
  induction xs with
  | nil => simp only [fibreSum,predicateSum,List.map_nil,List.sum_nil,ite_self,Finset.sum_const_zero]
  | cons x xs ih =>
    have hx : key x∈support := hSupport x (List.mem_cons_self ..)
    have htail : ∀ y∈xs,key y∈support :=
      fun y hy => hSupport y (List.mem_cons_of_mem x hy)
    change (∑ o∈support,if E o then
      (if key x=o then value x else 0)+fibreSum xs key value o else 0)=
        (if E (key x) then value x else 0)+predicateSum xs key value E
    have hsplit (o : β) :
        (if E o then (if key x=o then value x else 0)+fibreSum xs key value o else 0)=
        (if key x=o then (if E (key x) then value x else 0) else 0)+
          (if E o then fibreSum xs key value o else 0) := by
      by_cases hxo : key x=o
      · subst o
        by_cases hE : E (key x) <;> simp [hE]
      · by_cases hE : E o <;> simp [hxo,hE]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hx,ih htail]

/-- Fibre equality transports every observation predicate using only the
finite union of actually occurring keys. No Fintype instance on β is needed. -/
theorem predicate_transport {α α' β V : Type} [AddCommMonoid V] [DecidableEq β]
    (xs : List α) (ys : List α') (key : α → β) (key' : α' → β)
    (value : α → V) (value' : α' → V)
    (h : ∀ o,fibreSum xs key value o=fibreSum ys key' value' o) (E : β → Prop) :
    predicateSum xs key value E=predicateSum ys key' value' E := by
  let support := (xs.map key++ys.map key').toFinset
  have hx : ∀ x∈xs,key x∈support := by
    intro x hx
    simp only [support,List.mem_toFinset,List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hy : ∀ y∈ys,key' y∈support := by
    intro y hy
    simp only [support,List.mem_toFinset,List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨y,hy,rfl⟩)
  calc
    _ = ∑ o∈support,if E o then fibreSum xs key value o else 0 :=
      (sum_fibres_predicate xs key value support hx E).symm
    _ = ∑ o∈support,if E o then fibreSum ys key' value' o else 0 := by
      apply Finset.sum_congr rfl
      intro o _
      rw [h o]
    _ = _ := sum_fibres_predicate ys key' value' support hy E

def aggregate {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (E : HybridController.Observation → Prop) : Operator (HybridController.Dimension n) :=
  predicateSum xs HybridController.observation (fun e => e.last.quantum) E

def referenceAggregate {n : ℕ} (ys : List (HybridController.ReferenceLeaf n))
    (E : HybridController.Observation → Prop) : Operator (HybridController.Dimension n) :=
  predicateSum ys HybridController.referenceObservation HybridController.ReferenceLeaf.quantum E

theorem aggregate_transport {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (ys : List (HybridController.ReferenceLeaf n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o)
    (E : HybridController.Observation → Prop) : aggregate xs E=referenceAggregate ys E := by
  apply predicate_transport xs ys HybridController.observation HybridController.referenceObservation
    (fun e => e.last.quantum) HybridController.ReferenceLeaf.quantum
  intro o
  exact (ReferenceLaw.outputOperator_eq_sum xs o).symm.trans
    ((h o).trans (ReferenceLaw.referenceOutput_eq_sum ys o))

theorem total_operator_transport {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (ys : List (HybridController.ReferenceLeaf n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o) :
    (xs.map fun e => e.last.quantum).sum=(ys.map HybridController.ReferenceLeaf.quantum).sum := by
  simpa only [aggregate,referenceAggregate,predicateSum,if_true] using
    aggregate_transport xs ys h (fun _ => True)

theorem total_trace_transport {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (ys : List (HybridController.ReferenceLeaf n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o) :
    (xs.map fun e => Matrix.trace e.last.quantum).sum=
      (ys.map fun e => Matrix.trace e.quantum).sum := by
  simpa only [Matrix.trace_list_sum,List.map_map,Function.comp_def] using
    congrArg Matrix.trace (total_operator_transport xs ys h)

private theorem predicate_real_trace {α β : Type} {D : ℕ}
    (xs : List α) (key : α → β) (value : α → Operator D) (E : β → Prop) :
    (Matrix.trace (predicateSum xs key value E)).re=
      (xs.map fun x => if E (key x) then (Matrix.trace (value x)).re else 0).sum := by
  induction xs with
  | nil => simp only [predicateSum,List.map_nil,List.sum_nil,Matrix.trace_zero,Complex.zero_re]
  | cons x xs ih =>
    change (Matrix.trace ((if E (key x) then value x else 0)+predicateSum xs key value E)).re=
      (if E (key x) then (Matrix.trace (value x)).re else 0)+
        (xs.map fun y => if E (key y) then (Matrix.trace (value y)).re else 0).sum
    rw [Matrix.trace_add,Complex.add_re,ih]
    by_cases hx : E (key x) <;> simp [hx]

theorem predicate_mass_transport {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (ys : List (HybridController.ReferenceLeaf n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o)
    (E : HybridController.Observation → Prop) :
    (xs.map fun e => if E (HybridController.observation e) then
      (Matrix.trace e.last.quantum).re else 0).sum=
    (ys.map fun e => if E (HybridController.referenceObservation e) then
      (Matrix.trace e.quantum).re else 0).sum := by
  simpa only [aggregate,referenceAggregate,predicate_real_trace] using
    congrArg (fun X => (Matrix.trace X).re) (aggregate_transport xs ys h E)

theorem total_mass_transport {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (ys : List (HybridController.ReferenceLeaf n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o) :
    (xs.map fun e => (Matrix.trace e.last.quantum).re).sum=
      (ys.map fun e => (Matrix.trace e.quantum).re).sum := by
  simpa only [if_true] using predicate_mass_transport xs ys h (fun _ => True)

theorem physical_mass_eq_aggregate {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n)) (s : HybridController.Stop) :
    HybridController.physicalMass xs s=
      (Matrix.trace (aggregate xs (fun o => o.stop=s))).re := by
  rw [aggregate,predicate_real_trace]
  unfold HybridController.physicalMass
  simp only [HybridController.observation]
  induction xs with
  | nil => rfl
  | cons e xs ih => by_cases hs : e.last.stop=s <;> simp [hs,ih]

/-- Every stop-labelled mass is transported, not just success probability. -/
theorem physical_mass_transport {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n))
    (ys : List (HybridController.ReferenceLeaf n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o)
    (s : HybridController.Stop) :
    HybridController.physicalMass xs s=
      (Matrix.trace (referenceAggregate ys (fun o => o.stop=s))).re := by
  rw [physical_mass_eq_aggregate,aggregate_transport xs ys h]

theorem success_trace_transport {pc bankCount : ℕ}
    (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) (cap : ℕ)
    (X : Operator (HybridController.Dimension n))
    (xs : List (HybridController.Execution pc bankCount n))
    (h : ∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput
      (HybridController.reference A Ω T E Z n p q i₀ B cap X) o) :
    HybridController.physicalMass xs .success=
      (ReferenceSuccess.successTrace A Ω T E Z n p q i₀ B cap X).re := by
  rw [physical_mass_transport xs _ h]
  congr 1
  simp only [referenceAggregate,predicateSum,Matrix.trace_list_sum,List.map_map,
    Function.comp_def,ReferenceSuccess.successTrace]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases he : e.accepted <;> simp [HybridController.referenceObservation,he]

private theorem weighted_sum_le {α : Type} (xs : List α) (mass price : α → ℝ) (C : ℝ)
    (hMass : ∀ x∈xs,0 ≤ mass x) (hPrice : ∀ x∈xs,price x ≤ C) :
    (xs.map fun x => mass x*price x).sum ≤ C*(xs.map mass).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,mul_zero,le_refl]
  | cons x xs ih =>
    have hx := mul_le_mul_of_nonneg_left (hPrice x (List.mem_cons_self ..))
      (hMass x (List.mem_cons_self ..))
    have ht := ih (fun y hy => hMass y (List.mem_cons_of_mem x hy))
      (fun y hy => hPrice y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons]
    calc
      _ ≤ mass x*C+C*(xs.map mass).sum := add_le_add hx ht
      _ = _ := by ring

/-- The classical price is each actual receipt's full charge. It is not an
Observation weight, and no equality of prices within a public fibre is needed. -/
theorem expected_classical_le {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n)) (C : ℝ)
    (hPositive : ∀ e∈xs,0≤(Matrix.trace e.last.quantum).re)
    (hMass : (xs.map fun e => (Matrix.trace e.last.quantum).re).sum=1)
    (hPrice : ∀ e∈xs,(e.charge.classical:ℝ)≤C) :
    HybridController.expectedClassical xs≤C := by
  have h := weighted_sum_le xs (fun e => (Matrix.trace e.last.quantum).re)
    (fun e => (e.charge.classical:ℝ)) C hPositive hPrice
  rw [hMass,mul_one] at h
  exact h

theorem expected_classical_le_nat {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n)) (K : ℕ)
    (hPositive : ∀ e∈xs,0≤(Matrix.trace e.last.quantum).re)
    (hMass : (xs.map fun e => (Matrix.trace e.last.quantum).re).sum=1)
    (hPrice : ∀ e∈xs,e.charge.classical≤K) :
    HybridController.expectedClassical xs≤(K:ℝ) := by
  apply expected_classical_le xs (K:ℝ) hPositive hMass
  intro e he
  exact_mod_cast hPrice e he

/-- All original quantifiers are retained. The operator law and path-price
bound are the two remaining internal proof inputs, to be produced from the
fixed controller; they are not added to its frozen original-input contract. -/
theorem original_density_consequences_of_observation_law
    (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (he : 0<E.value) (he1 : E.value≤1)
    (hZ : 0<Z.value) (hZ1 : Z.value<1) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B∈Matrix.unitaryGroup (Reg n) ℂ)
    (hPQ : regPauliString n p*regPauliString n q=-(regPauliString n q*regPauliString n p))
    (fuel K : ℕ) (ρ : NativeInitialized.Density n)
    (hLaw : ∀ o,HybridController.outputOperator
      (HybridController.run lowered B fuel
        (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n ρ.val)) o=
      HybridController.referenceOutput
        (HybridController.reference A Ω T E Z n p q i₀ B
          (computedRawSchedule A Ω T E Z).value.retryFuel ρ.val) o)
    (hPrice : ∀ e∈HybridController.run lowered B fuel
      (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n ρ.val),
      e.charge.classical≤K) :
    let xs := HybridController.run lowered B fuel
      (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n ρ.val)
    (∀ e∈xs,e.last.quantum.PosSemidef ∧ 0≤(Matrix.trace e.last.quantum).re) ∧
    (xs.map fun e => (Matrix.trace e.last.quantum).re).sum=1 ∧
    HybridController.physicalMass xs .success≥1-(Z.value:ℝ) ∧
    HybridController.expectedClassical xs≤(K:ℝ) := by
  dsimp only
  let xs := HybridController.run lowered B fuel
    (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n ρ.val)
  have hPositive : ∀ e∈xs,e.last.quantum.PosSemidef ∧ 0≤(Matrix.trace e.last.quantum).re := by
    intro e he
    have hp := HybridController.Positive.run_positive lowered B fuel _ ρ.property.1 e he
    exact ⟨hp,(RCLike.nonneg_iff.mp hp.trace_nonneg).1⟩
  have hMass : (xs.map fun e => (Matrix.trace e.last.quantum).re).sum=1 :=
    (total_mass_transport xs _ hLaw).trans
      (ReferenceMass.reference_density_mass A Ω T E Z ha haw n p q i₀ B hB _ ρ).2
  refine ⟨hPositive,hMass,?_,?_⟩
  · rw [success_trace_transport A Ω T E Z n p q i₀ B _ ρ.val xs hLaw]
    exact ReferenceRate.original_capped_success_ge A Ω T E Z ha haw he he1 hZ hZ1
      n p q i₀ B hB hPQ ρ
  · exact expected_classical_le_nat xs K (fun e he => (hPositive e he).2) hMass hPrice

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ObservationTransport
