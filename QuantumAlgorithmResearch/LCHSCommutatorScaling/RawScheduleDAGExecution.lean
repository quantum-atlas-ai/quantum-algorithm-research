import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleFractionExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePayloads
set_option backward.isDefEq.respectTransparency false
/-! Proof-only invariants for the fixed producer's successive fraction slots.
Every transition below invokes an actual framed macro execution theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

def CleanData (f : TapeFrame) : Prop := ∀ r : Register, 158 ≤ r.val → f r = []

def HasFractions (f : TapeFrame) (s : SchedulePayloads) (n : ℕ) : Prop :=
  ∀ i : FractionRegister,
    if i.val < n then StoresPair f (fraction i) (s.fractions i)
    else PairEmpty f (fraction i)

structure DAGInvariant (f : TapeFrame) (s : SchedulePayloads) (n : ℕ) : Prop where
  fractions : HasFractions f s n
  clean : CleanData f
  zero : f (reg 151) = signedEncoding 0

theorem fraction_num_val (i : FractionRegister) : (fraction i).num.val = 32+2*i.val := by
  change (32+2*i.val)%190=32+2*i.val
  exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

theorem fraction_den_val (i : FractionRegister) : (fraction i).den.val = 33+2*i.val := by
  change (33+2*i.val)%190=33+2*i.val
  exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

theorem fraction_safe (i : FractionRegister) : PairSafe (fraction i) := by
  have hi := i.isLt
  have hn := fraction_num_val i
  have hd := fraction_den_val i
  have hr : (reg 188).val=188 := rfl
  refine ⟨⟨Or.inl (by omega), ?_⟩, ⟨Or.inl (by omega), ?_⟩, ?_⟩
  all_goals intro he; have hv := congrArg Fin.val he; omega

theorem fraction_disjoint (i j : FractionRegister) (hij : i ≠ j) :
    PairDisjoint (fraction i) (fraction j) := by
  have hni := fraction_num_val i
  have hdi := fraction_den_val i
  have hnj := fraction_num_val j
  have hdj := fraction_den_val j
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro he; have hh := congrArg Fin.val he; omega

theorem fraction_away (i : FractionRegister) (rs : List Register)
    (hrs : ∀ r ∈ rs, 158 ≤ r.val) : PairAway (fraction i) rs := by
  have hi := i.isLt
  constructor
  · intro h
    have hh := hrs _ h
    rw [fraction_num_val] at hh
    omega
  · intro h
    have hh := hrs _ h
    rw [fraction_den_val] at hh
    omega

theorem clean_data_work (f : TapeFrame) (hf : CleanData f) : WorkClean f := by
  constructor
  · intro i
    apply hf
    have hi := i.isLt
    change 158 ≤ (158+i.val)%190
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact hf (reg 188) (by decide)

theorem clean_data_write_pair (f : TapeFrame) (hf : CleanData f)
    (i : FractionRegister) (x : RawScheduleFraction) : CleanData (writePair f (fraction i) x) := by
  intro r hr
  have hi := i.isLt
  have hn := fraction_num_val i
  have hd := fraction_den_val i
  have hne₁ : r ≠ (fraction i).num := by
    intro he; have hv := congrArg Fin.val he; omega
  have hne₂ : r ≠ (fraction i).den := by
    intro he; have hv := congrArg Fin.val he; omega
  simp only [writePair, Function.update_of_ne hne₂, Function.update_of_ne hne₁]
  exact hf r hr

theorem write_pair_outside (f : TapeFrame) (i : FractionRegister)
    (x : RawScheduleFraction) (r : Register) (hr : 138 ≤ r.val) :
    writePair f (fraction i) x r=f r := by
  have hi := i.isLt
  have hn := fraction_num_val i
  have hd := fraction_den_val i
  have hne₁ : r ≠ (fraction i).num := by
    intro he; have hv := congrArg Fin.val he; omega
  have hne₂ : r ≠ (fraction i).den := by
    intro he; have hv := congrArg Fin.val he; omega
  simp only [writePair, Function.update_of_ne hne₂, Function.update_of_ne hne₁]

theorem has_fractions_write_next (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : HasFractions f s n) :
    HasFractions (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) s (n+1) := by
  intro i
  by_cases he : i=(⟨n,hn⟩ : FractionRegister)
  · subst i
    simp only [Nat.lt_succ_self,if_true]
    exact stores_pair_written f _ _ (fraction_safe _).2.2
  · have hd := fraction_disjoint i ⟨n,hn⟩ he
    have hv : i.val ≠ n := fun h => he (Fin.ext h)
    have hh := hf i
    by_cases hi : i.val<n
    · simp only [hi,if_pos,show i.val<n+1 from by omega] at hh ⊢
      exact stores_pair_update _ _ _ _ _
        (stores_pair_update _ _ _ _ _ hh hd.1 hd.2.2.1) hd.2.1 hd.2.2.2
    · have hi' : ¬i.val<n+1 := by omega
      simp only [hi,hi',if_false] at hh ⊢
      exact pair_empty_update _ _ _ _
        (pair_empty_update _ _ _ _ hh hd.1 hd.2.2.1) hd.2.1 hd.2.2.2

theorem dag_write_next (f : TapeFrame) (s : SchedulePayloads) (n : ℕ) (hn : n<53)
    (hf : DAGInvariant f s n) :
    DAGInvariant (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) s (n+1) := by
  refine ⟨has_fractions_write_next f s n hn hf.fractions,
    clean_data_write_pair f hf.clean _ _, ?_⟩
  rw [write_pair_outside f _ _ (reg 151) (by decide)]
  exact hf.zero

theorem dag_stores (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hf : DAGInvariant f s n) (i : FractionRegister) (hi : i.val<n) :
    StoresPair f (fraction i) (s.fractions i) := by
  simpa only [hi,if_pos] using hf.fractions i

theorem dag_empty (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hf : DAGInvariant f s n) (hn : n<53) : PairEmpty f (fraction ⟨n,hn⟩) := by
  simpa only [lt_self_iff_false,if_false] using hf.fractions ⟨n,hn⟩

theorem next_fraction_ne (n : ℕ) (hn : n<53) (i : FractionRegister) (hi : i.val<n) :
    (⟨n,hn⟩ : FractionRegister) ≠ i := by
  intro he
  have hv : n=i.val := congrArg Fin.val he
  omega

theorem dag_mul_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (i j : FractionRegister)
    (hi : i.val<n) (hj : j.val<n)
    (heq : (rawScheduleMul (s.fractions i) (s.fractions j)).value=s.fractions ⟨n,hn⟩) :
    ∃ m ≤ fmulBudget (s.fractions i) (s.fractions j),
      Executes (fmul (fraction i) (fraction j) (fraction ⟨n,hn⟩)) f
        (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) m := by
  have hni := next_fraction_ne n hn i hi
  have hnj := next_fraction_ne n hn j hj
  simpa only [heq] using fmul_executes f (fraction i) (fraction j) (fraction ⟨n,hn⟩)
    (s.fractions i) (s.fractions j) (clean_data_work f hf.clean)
    (fraction_safe i) (fraction_safe j) (fraction_safe ⟨n,hn⟩)
    (fraction_disjoint _ _ hni) (fraction_disjoint _ _ hnj)
    (dag_stores f s n hf i hi) (dag_stores f s n hf j hj) (dag_empty f s n hf hn)


theorem fraction_temps_ge (r : Register) (hr : r∈fractionTemps) : 158≤r.val := by
  simp only [fractionTemps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem inverse_temps_ge (r : Register) (hr : r∈inverseTemps) : 158≤r.val := by
  simp only [inverseTemps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem abs_temps_ge (r : Register) (hr : r∈absTemps) : 158≤r.val := by
  simp only [absTemps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem division_temps_ge (r : Register) (hr : r∈divisionTemps) : 158≤r.val := by
  simp only [divisionTemps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem dag_add_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (i j : FractionRegister)
    (hi : i.val<n) (hj : j.val<n)
    (heq : (rawScheduleAdd (s.fractions i) (s.fractions j)).value=s.fractions ⟨n,hn⟩) :
    ∃ m ≤ faddSubBudget false (s.fractions i) (s.fractions j),
      Executes (fadd (fraction i) (fraction j) (fraction ⟨n,hn⟩)) f
        (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) m := by
  have hni := next_fraction_ne n hn i hi
  have hnj := next_fraction_ne n hn j hj
  simpa only [heq] using fadd_executes f (fraction i) (fraction j) (fraction ⟨n,hn⟩) (s.fractions i) (s.fractions j)
    (clean_data_work f hf.clean) (fraction_safe i) (fraction_safe j) (fraction_safe ⟨n,hn⟩)
    (fraction_disjoint _ _ hni) (fraction_disjoint _ _ hnj)
    (fraction_away i fractionTemps fraction_temps_ge) (fraction_away j fractionTemps fraction_temps_ge) (fraction_away ⟨n,hn⟩ fractionTemps fraction_temps_ge)
    (dag_stores f s n hf i hi) (dag_stores f s n hf j hj) (dag_empty f s n hf hn)
    (hf.clean (reg 180) (by decide)) (hf.clean (reg 181) (by decide))

theorem dag_sub_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (i j : FractionRegister)
    (hi : i.val<n) (hj : j.val<n)
    (heq : (rawScheduleSub (s.fractions i) (s.fractions j)).value=s.fractions ⟨n,hn⟩) :
    ∃ m ≤ faddSubBudget true (s.fractions i) (s.fractions j),
      Executes (fsub (fraction i) (fraction j) (fraction ⟨n,hn⟩)) f
        (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) m := by
  have hni := next_fraction_ne n hn i hi
  have hnj := next_fraction_ne n hn j hj
  simpa only [heq] using fsub_executes f (fraction i) (fraction j) (fraction ⟨n,hn⟩) (s.fractions i) (s.fractions j)
    (clean_data_work f hf.clean) (fraction_safe i) (fraction_safe j) (fraction_safe ⟨n,hn⟩)
    (fraction_disjoint _ _ hni) (fraction_disjoint _ _ hnj)
    (fraction_away i fractionTemps fraction_temps_ge) (fraction_away j fractionTemps fraction_temps_ge) (fraction_away ⟨n,hn⟩ fractionTemps fraction_temps_ge)
    (dag_stores f s n hf i hi) (dag_stores f s n hf j hj) (dag_empty f s n hf hn)
    (hf.clean (reg 180) (by decide)) (hf.clean (reg 181) (by decide))

theorem dag_div_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (i j : FractionRegister)
    (hi : i.val<n) (hj : j.val<n)
    (heq : (rawScheduleDiv (s.fractions i) (s.fractions j)).value=s.fractions ⟨n,hn⟩) :
    ∃ m ≤ fdivBudget (s.fractions i) (s.fractions j),
      Executes (fdiv (fraction i) (fraction j) (fraction ⟨n,hn⟩)) f
        (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) m := by
  have hni := next_fraction_ne n hn i hi
  have hnj := next_fraction_ne n hn j hj
  simpa only [heq] using fdiv_executes f (fraction i) (fraction j) (fraction ⟨n,hn⟩) (s.fractions i) (s.fractions j)
    (clean_data_work f hf.clean) (fraction_safe i) (fraction_safe j) (fraction_safe ⟨n,hn⟩)
    (fraction_disjoint _ _ hni)
    (fraction_away i divisionTemps division_temps_ge)
    (fraction_away j divisionTemps division_temps_ge)
    (fraction_away ⟨n,hn⟩ divisionTemps division_temps_ge)
    (fraction_away j inverseTemps inverse_temps_ge)
    (dag_stores f s n hf i hi) (dag_stores f s n hf j hj) (dag_empty f s n hf hn)
    hf.zero (fun r hr => hf.clean r (inverse_temps_ge r hr))
    ⟨hf.clean (reg 186) (by decide), hf.clean (reg 187) (by decide)⟩

theorem dag_abs_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (i : FractionRegister)
    (hi : i.val<n)
    (heq : (rawScheduleAbs (s.fractions i)).value=s.fractions ⟨n,hn⟩) :
    ∃ m ≤ fabsBudget (s.fractions i),
      Executes (fabs (fraction i) (fraction ⟨n,hn⟩)) f
        (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) m := by
  have hni := next_fraction_ne n hn i hi
  simpa only [heq] using fabs_executes f (fraction i) (fraction ⟨n,hn⟩) (s.fractions i)
    (clean_data_work f hf.clean) (fraction_safe i) (fraction_safe ⟨n,hn⟩)
    (fraction_disjoint _ _ hni)
    (fraction_away i absTemps abs_temps_ge) (fraction_away ⟨n,hn⟩ absTemps abs_temps_ge)
    (dag_stores f s n hf i hi) (dag_empty f s n hf hn)
    hf.zero (hf.clean (reg 180) (by decide)) (hf.clean (reg 182) (by decide))

theorem dag_inv_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (i : FractionRegister)
    (hi : i.val<n)
    (heq : (rawScheduleInv (s.fractions i)).value=s.fractions ⟨n,hn⟩) :
    ∃ m ≤ finvBudget (s.fractions i),
      Executes (finv (fraction i) (fraction ⟨n,hn⟩)) f
        (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) m := by
  have hni := next_fraction_ne n hn i hi
  simpa only [heq] using finv_executes f (fraction i) (fraction ⟨n,hn⟩) (s.fractions i)
    (clean_data_work f hf.clean) (fraction_safe i) (fraction_safe ⟨n,hn⟩)
    (fraction_disjoint _ _ hni)
    (fraction_away i inverseTemps inverse_temps_ge) (fraction_away ⟨n,hn⟩ inverseTemps inverse_temps_ge)
    (dag_stores f s n hf i hi) (dag_empty f s n hf hn)
    hf.zero (fun r hr => hf.clean r (inverse_temps_ge r hr))

def Within (c : Command) (f g : TapeFrame) (B : ℕ) : Prop :=
  ∃ n ≤ B, Executes c f g n

theorem within_seq (c d : Command) (f g h : TapeFrame) (B C : ℕ)
    (hc : Within c f g B) (hd : Within d g h C) : Within (.seq c d) f h (B+C) := by
  obtain ⟨n,hn,he⟩ := hc
  obtain ⟨m,hm,hf⟩ := hd
  exact ⟨n+m, Nat.add_le_add hn hm, Executes.seq he hf⟩


/- A chain is a proof object assembled only from actual primitive macro
executions. Its final skip is charged exactly once when closing the chain. -/
inductive ExecutionChain : List Command → TapeFrame → TapeFrame → ℕ → Prop
  | nil (f : TapeFrame) : ExecutionChain [] f f 0
  | cons {cs : List Command} {c : Command} {f g h : TapeFrame} {n m : ℕ}
      (head : Executes c f g n) (tail : ExecutionChain cs g h m) :
      ExecutionChain (c::cs) f h (n+m)

theorem execution_chain_executes (cs : List Command) (f g : TapeFrame) (n : ℕ)
    (h : ExecutionChain cs f g n) : Executes (seqs cs) f g (n+1) := by
  induction h with
  | nil f => exact Executes.skip f
  | cons head tail ih =>
    simpa only [seqs,List.foldr_cons,Nat.add_assoc] using Executes.seq head ih

theorem execution_chain_append (cs ds : List Command) (f g h : TapeFrame) (n m : ℕ)
    (hc : ExecutionChain cs f g n) (hd : ExecutionChain ds g h m) :
    ExecutionChain (cs++ds) f h (n+m) := by
  induction hc with
  | nil f => simpa only [List.nil_append,Nat.zero_add] using hd
  | cons head tail ih =>
    simpa only [List.cons_append,Nat.add_assoc] using ExecutionChain.cons head (ih hd)

inductive FractionCode where
  | add | sub | mul | div | abs | inv

structure FractionRecipe where
  code : FractionCode
  left : FractionRegister
  right : FractionRegister

def fractionRecipeValue (r : FractionRecipe) (s : SchedulePayloads) : RawScheduleFraction :=
  match r.code with
  | .add => (rawScheduleAdd (s.fractions r.left) (s.fractions r.right)).value
  | .sub => (rawScheduleSub (s.fractions r.left) (s.fractions r.right)).value
  | .mul => (rawScheduleMul (s.fractions r.left) (s.fractions r.right)).value
  | .div => (rawScheduleDiv (s.fractions r.left) (s.fractions r.right)).value
  | .abs => (rawScheduleAbs (s.fractions r.left)).value
  | .inv => (rawScheduleInv (s.fractions r.left)).value

def fractionRecipeCommand (r : FractionRecipe) (dst : FractionRegister) : Command :=
  match r.code with
  | .add => fadd (fraction r.left) (fraction r.right) (fraction dst)
  | .sub => fsub (fraction r.left) (fraction r.right) (fraction dst)
  | .mul => fmul (fraction r.left) (fraction r.right) (fraction dst)
  | .div => fdiv (fraction r.left) (fraction r.right) (fraction dst)
  | .abs => fabs (fraction r.left) (fraction dst)
  | .inv => finv (fraction r.left) (fraction dst)

def fractionRecipeBudget (r : FractionRecipe) (s : SchedulePayloads) : ℕ :=
  match r.code with
  | .add => faddSubBudget false (s.fractions r.left) (s.fractions r.right)
  | .sub => faddSubBudget true (s.fractions r.left) (s.fractions r.right)
  | .mul => fmulBudget (s.fractions r.left) (s.fractions r.right)
  | .div => fdivBudget (s.fractions r.left) (s.fractions r.right)
  | .abs => fabsBudget (s.fractions r.left)
  | .inv => finvBudget (s.fractions r.left)

def fractionRecipeAt : ℕ → FractionRecipe
  | 10 => ⟨.abs,0,0⟩
  | 11 => ⟨.abs,1,1⟩
  | 12 => ⟨.abs,2,2⟩
  | 13 => ⟨.add,11,10⟩
  | 14 => ⟨.mul,1,1⟩
  | 15 => ⟨.mul,0,0⟩
  | 16 => ⟨.sub,14,15⟩
  | 17 => ⟨.div,16,1⟩
  | 18 => ⟨.div,13,17⟩
  | 19 => ⟨.add,5,18⟩
  | 20 => ⟨.div,12,17⟩
  | 21 => ⟨.mul,17,17⟩
  | 22 => ⟨.inv,21,21⟩
  | 23 => ⟨.add,20,22⟩
  | 24 => ⟨.mul,13,23⟩
  | 25 => ⟨.add,12,24⟩
  | 26 => ⟨.div,0,1⟩
  | 27 => ⟨.mul,26,26⟩
  | 28 => ⟨.sub,5,27⟩
  | 29 => ⟨.mul,6,1⟩
  | 30 => ⟨.mul,29,19⟩
  | 31 => ⟨.mul,30,25⟩
  | 32 => ⟨.div,31,3⟩
  | 34 => ⟨.mul,1,33⟩
  | 35 => ⟨.mul,34,2⟩
  | 36 => ⟨.abs,35,35⟩
  | 37 => ⟨.mul,7,36⟩
  | 38 => ⟨.mul,19,19⟩
  | 39 => ⟨.mul,6,38⟩
  | 40 => ⟨.div,39,3⟩
  | 41 => ⟨.add,19,5⟩
  | 42 => ⟨.mul,8,19⟩
  | 43 => ⟨.mul,42,41⟩
  | 44 => ⟨.div,43,3⟩
  | 46 => ⟨.mul,1,45⟩
  | 47 => ⟨.add,1,0⟩
  | 48 => ⟨.div,47,46⟩
  | 49 => ⟨.add,5,48⟩
  | 50 => ⟨.mul,49,49⟩
  | 51 => ⟨.mul,9,50⟩
  | 52 => ⟨.inv,4,4⟩
  | _ => ⟨.abs,0,0⟩

def OrdinaryNode (n : ℕ) : Prop := 10≤n ∧ n<53 ∧ n≠33 ∧ n≠45

theorem fraction_recipe_prior (n : ℕ) (hn : OrdinaryNode n) :
    (fractionRecipeAt n).left.val<n ∧ (fractionRecipeAt n).right.val<n := by
  obtain ⟨hlo,hhi,h₃₃,h₄₅⟩ := hn
  interval_cases n <;> decide

theorem fraction_recipe_correct (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (hn : OrdinaryNode n) :
    fractionRecipeValue (fractionRecipeAt n) (schedulePayloads A Ω T E Z) =
      (schedulePayloads A Ω T E Z).fractions ⟨n,hn.2.1⟩ := by
  obtain ⟨hlo,hhi,h₃₃,h₄₅⟩ := hn
  interval_cases n
  · exact schedule_payloads_node_10 A Ω T E Z
  · exact schedule_payloads_node_11 A Ω T E Z
  · exact schedule_payloads_node_12 A Ω T E Z
  · exact schedule_payloads_node_13 A Ω T E Z
  · exact schedule_payloads_node_14 A Ω T E Z
  · exact schedule_payloads_node_15 A Ω T E Z
  · exact schedule_payloads_node_16 A Ω T E Z
  · exact schedule_payloads_node_17 A Ω T E Z
  · exact schedule_payloads_node_18 A Ω T E Z
  · exact schedule_payloads_node_19 A Ω T E Z
  · exact schedule_payloads_node_20 A Ω T E Z
  · exact schedule_payloads_node_21 A Ω T E Z
  · exact schedule_payloads_node_22 A Ω T E Z
  · exact schedule_payloads_node_23 A Ω T E Z
  · exact schedule_payloads_node_24 A Ω T E Z
  · exact schedule_payloads_node_25 A Ω T E Z
  · exact schedule_payloads_node_26 A Ω T E Z
  · exact schedule_payloads_node_27 A Ω T E Z
  · exact schedule_payloads_node_28 A Ω T E Z
  · exact schedule_payloads_node_29 A Ω T E Z
  · exact schedule_payloads_node_30 A Ω T E Z
  · exact schedule_payloads_node_31 A Ω T E Z
  · exact schedule_payloads_node_32 A Ω T E Z
  · contradiction
  · exact schedule_payloads_node_34 A Ω T E Z
  · exact schedule_payloads_node_35 A Ω T E Z
  · exact schedule_payloads_node_36 A Ω T E Z
  · exact schedule_payloads_node_37 A Ω T E Z
  · exact schedule_payloads_node_38 A Ω T E Z
  · exact schedule_payloads_node_39 A Ω T E Z
  · exact schedule_payloads_node_40 A Ω T E Z
  · exact schedule_payloads_node_41 A Ω T E Z
  · exact schedule_payloads_node_42 A Ω T E Z
  · exact schedule_payloads_node_43 A Ω T E Z
  · exact schedule_payloads_node_44 A Ω T E Z
  · contradiction
  · exact schedule_payloads_node_46 A Ω T E Z
  · exact schedule_payloads_node_47 A Ω T E Z
  · exact schedule_payloads_node_48 A Ω T E Z
  · exact schedule_payloads_node_49 A Ω T E Z
  · exact schedule_payloads_node_50 A Ω T E Z
  · exact schedule_payloads_node_51 A Ω T E Z
  · exact schedule_payloads_node_52 A Ω T E Z

theorem dag_recipe_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (r : FractionRecipe)
    (hl : r.left.val<n) (hr : r.right.val<n)
    (heq : fractionRecipeValue r s=s.fractions ⟨n,hn⟩) :
    Within (fractionRecipeCommand r ⟨n,hn⟩) f
      (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) (fractionRecipeBudget r s) := by
  cases r with
  | mk op i j =>
    cases op with
    | add => exact dag_add_step f s n hn hf i j hl hr heq
    | sub => exact dag_sub_step f s n hn hf i j hl hr heq
    | mul => exact dag_mul_step f s n hn hf i j hl hr heq
    | div => exact dag_div_step f s n hn hf i j hl hr heq
    | abs => exact dag_abs_step f s n hn hf i hl heq
    | inv => exact dag_inv_step f s n hn hf i hl heq

def OutsideFractions (r : Register) : Prop := r.val<32 ∨ 138≤r.val

theorem write_pair_off (f : TapeFrame) (i : FractionRegister)
    (x : RawScheduleFraction) (r : Register) (hr : OutsideFractions r) :
    writePair f (fraction i) x r=f r := by
  have hi := i.isLt
  have hn := fraction_num_val i
  have hd := fraction_den_val i
  have hne₁ : r ≠ (fraction i).num := by
    intro he; have hv := congrArg Fin.val he; rcases hr with hr | hr <;> omega
  have hne₂ : r ≠ (fraction i).den := by
    intro he; have hv := congrArg Fin.val he; rcases hr with hr | hr <;> omega
  simp only [writePair,Function.update_of_ne hne₂,Function.update_of_ne hne₁]

def fractionSlot (n : ℕ) : FractionRegister := ⟨n%53,Nat.mod_lt _ (by decide)⟩

def ordinaryNodeCommand (n : ℕ) : Command :=
  fractionRecipeCommand (fractionRecipeAt n) (fractionSlot n)

def ordinarySegmentCommands (start count : ℕ) : List Command :=
  (List.range' start count).map ordinaryNodeCommand

def ordinarySegmentBudget (s : SchedulePayloads) (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun n => fractionRecipeBudget (fractionRecipeAt n) s)).sum

/-- A contiguous ordinary fraction segment runs by paid source macros. The
outside frame is preserved, including all parser fields and precision ports. -/
theorem ordinary_segment_executes (A Ω T E Z : BinaryRationalInput)
    (start count : ℕ) (f : TapeFrame)
    (hend : start+count≤53)
    (hord : ∀ n∈List.range' start count, OrdinaryNode n)
    (hf : DAGInvariant f (schedulePayloads A Ω T E Z) start) :
    ∃ g n, n≤ordinarySegmentBudget (schedulePayloads A Ω T E Z) start count ∧
      ExecutionChain (ordinarySegmentCommands start count) f g n ∧
      DAGInvariant g (schedulePayloads A Ω T E Z) (start+count) ∧
      (∀ r,OutsideFractions r → g r=f r) := by
  induction count generalizing start f with
  | zero =>
    refine ⟨f,0,?_,?_,?_,?_⟩
    · simp [ordinarySegmentBudget]
    · exact ExecutionChain.nil f
    · simpa only [Nat.add_zero] using hf
    · intro r _; rfl
  | succ count ih =>
    have ho : OrdinaryNode start := hord start (by simp)
    have hs : start<53 := ho.2.1
    have hm : start%53=start := Nat.mod_eq_of_lt hs
    have hslot : fractionSlot start=(⟨start,hs⟩ : FractionRegister) := Fin.ext hm
    let s := schedulePayloads A Ω T E Z
    let f₁ := writePair f (fraction ⟨start,hs⟩) (s.fractions ⟨start,hs⟩)
    obtain ⟨n,hn,he⟩ := dag_recipe_step f s start hs hf (fractionRecipeAt start)
      (fraction_recipe_prior start ho).1 (fraction_recipe_prior start ho).2
      (fraction_recipe_correct A Ω T E Z start ho)
    have he' : Executes (ordinaryNodeCommand start) f f₁ n := by
      simpa only [ordinaryNodeCommand,hslot] using he
    have hf₁ : DAGInvariant f₁ s (start+1) := dag_write_next f s start hs hf
    have hord' : ∀ d∈List.range' (start+1) count, OrdinaryNode d := by
      intro d hd
      apply hord d
      simpa only [List.range'_succ,List.mem_cons] using Or.inr hd
    obtain ⟨g,m,hm',hc,hg,hpres⟩ := ih (start+1) f₁ (by omega) hord' hf₁
    refine ⟨g,n+m,?_,?_,?_,?_⟩
    · simpa only [ordinarySegmentBudget,List.range'_succ,List.map_cons,List.sum_cons]
        using Nat.add_le_add hn hm'
    · simpa only [ordinarySegmentCommands,List.range'_succ,List.map_cons]
        using ExecutionChain.cons he' hc
    · convert hg using 1; omega
    · intro r hr
      rw [hpres r hr]
      exact write_pair_off f ⟨start,hs⟩ _ r hr

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
