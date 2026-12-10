import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacroModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
/-! Actual execution of finite macros through one globally assembled control table. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacro
open BitStackAssembly BitStackComposition
open scoped BigOperators Classical

private def transfer {K S : ℕ} {N : Type} (target : N → Fin S) (final : Fin S) :
    Flow K N → BitStackInstruction S (K+1)
  | .ret => paidJump final
  | .jump n => paidJump (target n)
  | .branch i e z o => .pop i.castSucc (target e) (target z) (target o)

/-- A proof-only assembly relation, with a witness for every actual local control embedding. -/
private inductive Realizes {K S : ℕ} (R : Fin S → BitStackInstruction S (K+1)) :
    Macro K → Fin S → Fin S → Prop where
  | skip (entry final : Fin S) (h : R entry = paidJump final) :
      Realizes R .skip entry final
  | atom (a : Atom K) (pc : Fin a.states ↪ Fin S) (final : Fin S)
      (h : FragmentSpec a.body R pc a.ports (fun _ => paidJump final)) :
      Realizes R (.atom a) (pc a.entry) final
  | seq {p q : Macro K} {entry middle final : Fin S}
      (hp : Realizes R p entry middle) (hq : Realizes R q middle final) :
      Realizes R (.seq p q) entry final
  | branch {i : Fin K} {e z o : Macro K} {entry ee ez eo final : Fin S}
      (h : R entry = .pop i.castSucc ee ez eo)
      (he : Realizes R e ee final) (hz : Realizes R z ez final)
      (ho : Realizes R o eo final) : Realizes R (.ifFlag i e z o) entry final

private theorem realizes_execution {K S : ℕ} (R : Fin S → BitStackInstruction S (K+1))
    {c : Macro K} {f h : Fin K → List Bool} {budget : ℕ}
    (he : Executes c f h budget) :
    ∀ {entry final : Fin S}, Realizes R c entry final →
      ∃ steps ≤ budget, bitStackRun R steps ⟨entry,Fin.snoc f []⟩ =
        ⟨final,Fin.snoc h []⟩ := by
  induction he with
  | skip f =>
    intro entry final hr
    cases hr with
    | skip _ _ hR =>
      refine ⟨1,le_rfl,?_⟩
      simp [bitStackRun,bitStackStep,hR,paidJump]
  | atom a f fuel hhalt =>
    intro entry final hr
    cases hr with
    | atom _ pc _ hR =>
      obtain ⟨steps,_,hb,hrun⟩ := paid_fragment_jump a.states S a.arity K
        a.body R pc a.ports (fun _ => paidJump final) hR
        ⟨a.entry,fun i => f (a.ports i)⟩ f fuel final hhalt rfl
      refine ⟨steps,hb,?_⟩
      simpa only [embed_restrict] using hrun
  | seq hp hq ihp ihq =>
    intro entry final hr
    cases hr with
    | seq rp rq =>
      obtain ⟨m,hm,hem⟩ := ihp rp
      obtain ⟨n,hn,hen⟩ := ihq rq
      refine ⟨n+m,by omega,?_⟩
      rw [run_add,hem,hen]
  | @empty i e z o f h fuel hf he ih =>
    intro entry final hr
    cases hr with
    | branch hR re _ _ =>
      obtain ⟨n,hn,hen⟩ := ih re
      have hstep := actual_branch_step S K R entry _ _ _ i f hR
      simp only [hf] at hstep
      refine ⟨n+1,by omega,?_⟩
      rw [run_add,hstep,hen]
  | @zero i e z o f h tail fuel hf he ih =>
    intro entry final hr
    cases hr with
    | branch hR _ rz _ =>
      obtain ⟨n,hn,hen⟩ := ih rz
      have hstep := actual_branch_step S K R entry _ _ _ i f hR
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep
      refine ⟨n+1,by omega,?_⟩
      rw [run_add,hstep,hen]
  | @one i e z o f h tail fuel hf he ih =>
    intro entry final hr
    cases hr with
    | branch hR _ _ ro =>
      obtain ⟨n,hn,hen⟩ := ih ro
      have hstep := actual_branch_step S K R entry _ _ _ i f hR
      simp only [hf, ↓reduceIte] at hstep
      refine ⟨n+1,by omega,?_⟩
      rw [run_add,hstep,hen]

private def HasLayout {K S : ℕ} (g : CFG K)
    (R : Fin S → BitStackInstruction S (K+1)) (target : g.Node → Fin S) (final : Fin S) : Prop :=
  ∀ n, ∃ pc : Fin (g.block n).states ↪ Fin S,
    pc (g.block n).entry = target n ∧
    FragmentSpec (g.block n).body R pc (g.block n).ports
      (fun _ => transfer target final (g.flow n))

private theorem layout_realizes {K S : ℕ} (c : Macro K)
    (R : Fin S → BitStackInstruction S (K+1)) :
    ∀ (target : (lower c).Node → Fin S) (final : Fin S),
      HasLayout (lower c) R target final →
      Realizes R c (target (lower c).entry) final := by
  induction c with
  | skip =>
    intro target final h
    obtain ⟨pc,hpc,hfrag⟩ := h ()
    apply Realizes.skip
    have hh := hfrag (0 : Fin 1)
    change pc (0 : Fin 1) = target () at hpc
    change R (target ()) = paidJump final
    rw [← hpc]
    simpa [FragmentSpec,lower,single,haltAtom,transfer] using hh
  | atom a =>
    intro target final h
    obtain ⟨pc,hpc,hfrag⟩ := h ()
    change Realizes R (.atom a) (target ()) final
    change pc a.entry = target () at hpc
    rw [← hpc]
    exact Realizes.atom a pc final hfrag
  | seq p q ihp ihq =>
    intro target final h
    let tp : (lower p).Node → Fin S := fun n => target (Sum.inl n)
    let tq : (lower q).Node → Fin S := fun n => target (Sum.inr n)
    have hp : HasLayout (lower p) R tp (tq (lower q).entry) := by
      intro n
      obtain ⟨pc,hpc,hfrag⟩ := h (Sum.inl n)
      refine ⟨pc,hpc,?_⟩
      intro i
      have hh := hfrag i
      cases hflow : (lower p).flow n <;>
        simpa [lower,sequence,Flow.rewire,transfer,tp,tq,hflow] using hh
    have hq : HasLayout (lower q) R tq final := by
      intro n
      obtain ⟨pc,hpc,hfrag⟩ := h (Sum.inr n)
      refine ⟨pc,hpc,?_⟩
      intro i
      have hh := hfrag i
      cases hflow : (lower q).flow n <;>
        simpa [lower,sequence,Flow.rewire,transfer,tq,hflow] using hh
    exact Realizes.seq (ihp tp _ hp) (ihq tq final hq)
  | ifFlag flag e z o ihe ihz iho =>
    intro target final h
    let te : (lower e).Node → Fin S := fun n => target (Sum.inr (Sum.inl n))
    let tz : (lower z).Node → Fin S := fun n => target (Sum.inr (Sum.inr (Sum.inl n)))
    let tone : (lower o).Node → Fin S := fun n => target (Sum.inr (Sum.inr (Sum.inr n)))
    have he : HasLayout (lower e) R te final := by
      intro n
      obtain ⟨pc,hpc,hfrag⟩ := h (Sum.inr (Sum.inl n))
      refine ⟨pc,hpc,?_⟩
      intro i
      have hh := hfrag i
      cases hflow : (lower e).flow n <;>
        simpa [lower,conditional,Flow.rewire,transfer,te,hflow] using hh
    have hz : HasLayout (lower z) R tz final := by
      intro n
      obtain ⟨pc,hpc,hfrag⟩ := h (Sum.inr (Sum.inr (Sum.inl n)))
      refine ⟨pc,hpc,?_⟩
      intro i
      have hh := hfrag i
      cases hflow : (lower z).flow n <;>
        simpa [lower,conditional,Flow.rewire,transfer,tz,hflow] using hh
    have ho : HasLayout (lower o) R tone final := by
      intro n
      obtain ⟨pc,hpc,hfrag⟩ := h (Sum.inr (Sum.inr (Sum.inr n)))
      refine ⟨pc,hpc,?_⟩
      intro i
      have hh := hfrag i
      cases hflow : (lower o).flow n <;>
        simpa [lower,conditional,Flow.rewire,transfer,tone,hflow] using hh
    obtain ⟨pc,hpc,hfrag⟩ := h (Sum.inl ())
    have hbranch : R (target (lower (.ifFlag flag e z o)).entry) =
        .pop flag.castSucc (te (lower e).entry) (tz (lower z).entry)
          (tone (lower o).entry) := by
      have hh := hfrag (0 : Fin 1)
      change pc (0 : Fin 1) = target (Sum.inl ()) at hpc
      change R (target (Sum.inl ())) = _
      rw [← hpc]
      simpa [lower,conditional,haltAtom,transfer,te,tz,tone] using hh
    exact Realizes.branch hbranch (ihe te final he) (ihz tz final hz) (iho tone final ho)

private def codeIndex {K : ℕ} (g : CFG K) : Option g.Node ≃ Fin (g.count+1) :=
  (Equiv.optionCongr g.index).trans (finSuccEquiv g.count).symm

private def nodeAtom {K : ℕ} (g : CFG K) : Option g.Node → Atom K
  | none => haltAtom K
  | some n => g.block n

private def codeAtom {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) : Atom K :=
  nodeAtom g ((codeIndex g).symm b)

private def codeSizes {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) : ℕ := (codeAtom g b).states
private def codeArities {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) : ℕ := (codeAtom g b).arity

private def codePC {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) :
    Fin (codeSizes g b) ↪ Fin (compileCFG g).states := blockEmbedding (codeSizes g) b

private def codeEntry {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) :
    Fin (compileCFG g).states := codePC g b (codeAtom g b).entry

private def codeTarget {K : ℕ} (g : CFG K) (n : g.Node) : Fin (compileCFG g).states :=
  codeEntry g (codeIndex g (some n))

private def codeControl {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) :
    BitStackInstruction (compileCFG g).states (K+1) :=
  match (codeIndex g).symm b with
  | none => .halt
  | some n => transfer (codeTarget g) (compileCFG g).exit (g.flow n)

private theorem code_program_eq {K : ℕ} (g : CFG K) :
    (compileCFG g).program =
      assemble (codeSizes g) (codeArities g) (fun b => (codeAtom g b).body)
        (fun b => (codeAtom g b).ports) (fun b _ => codeControl g b) := by
  dsimp only [compileCFG,codeSizes,codeArities,codeAtom,nodeAtom,codeIndex,
    codeControl,codeTarget,codeEntry,codePC,transfer]
  congr 1
  funext b i
  cases hn : (g.index.optionCongr.trans (finSuccEquiv g.count).symm).symm b with
  | none => rfl
  | some n =>
    cases hf : g.flow n <;> simp only [hf]
    all_goals rfl

private theorem code_fragment {K : ℕ} (g : CFG K) (b : Fin (g.count+1)) :
    FragmentSpec (codeAtom g b).body (compileCFG g).program (codePC g b)
      (codeAtom g b).ports (fun _ => codeControl g b) := by
  rw [code_program_eq]
  exact compiler_fragments (g.count+1) K (codeSizes g) (codeArities g)
    (fun b => (codeAtom g b).body) (fun b => (codeAtom g b).ports)
    (fun b _ => codeControl g b) b

private theorem node_fragment {K : ℕ} (g : CFG K) (n : Option g.Node) :
    ∃ pc : Fin (nodeAtom g n).states ↪ Fin (compileCFG g).states,
      pc (nodeAtom g n).entry = codeEntry g (codeIndex g n) ∧
      FragmentSpec (nodeAtom g n).body (compileCFG g).program pc (nodeAtom g n).ports
        (fun _ => match n with
          | none => .halt
          | some x => transfer (codeTarget g) (compileCFG g).exit (g.flow x)) := by
  have h : ∃ pc : Fin (codeAtom g (codeIndex g n)).states ↪ Fin (compileCFG g).states,
      pc (codeAtom g (codeIndex g n)).entry = codeEntry g (codeIndex g n) ∧
      FragmentSpec (codeAtom g (codeIndex g n)).body (compileCFG g).program pc
        (codeAtom g (codeIndex g n)).ports (fun _ => codeControl g (codeIndex g n)) :=
    ⟨codePC g _,rfl,code_fragment g _⟩
  have ha : codeAtom g (codeIndex g n) = nodeAtom g n := by
    simp only [codeAtom,Equiv.symm_apply_apply]
  rw [ha] at h
  cases n <;> simpa only [codeControl,Equiv.symm_apply_apply] using h

private theorem compiled_layout {K : ℕ} (g : CFG K) :
    HasLayout g (compileCFG g).program (codeTarget g) (compileCFG g).exit := by
  intro n
  exact node_fragment g (some n)

private theorem compiled_final_halt {K : ℕ} (g : CFG K) :
    (compileCFG g).program (compileCFG g).exit = .halt := by
  obtain ⟨pc,hpc,hfrag⟩ := node_fragment g none
  have hh := hfrag (0 : Fin 1)
  change pc (0 : Fin 1) = (compileCFG g).exit at hpc
  rw [← hpc]
  simpa [nodeAtom,haltAtom] using hh

/-- An actual compiled macro reaches its unique return address within its
source execution budget, even when an atom's local halt budget has surplus. -/
theorem compiled_macro_reaches {K : ℕ} {c : Macro K} {f h : Fin K → List Bool}
    {budget : ℕ} (he : Executes c f h budget) :
    ∃ steps ≤ budget, bitStackRun (compile c).program steps
      ⟨(compile c).entry,Fin.snoc f []⟩ = ⟨(compile c).exit,Fin.snoc h []⟩ := by
  exact realizes_execution (compile c).program he
    (layout_realizes c (compile c).program _ _ (compiled_layout (lower c)))

private def blockMass {K : ℕ} (g : CFG K) : ℕ :=
  letI := g.finite
  ∑ n, (g.block n).states

private theorem compiled_size {K : ℕ} (g : CFG K) :
    (compileCFG g).states = 1 + blockMass g := by
  letI := g.finite
  have h : (∑ n : Option g.Node, (nodeAtom g n).states) = (compileCFG g).states := by
    calc
      _ = ∑ n : Option g.Node, codeSizes g ((codeIndex g) n) := by
        simp only [codeSizes,codeAtom,Equiv.symm_apply_apply]
      _ = ∑ b : Fin (g.count+1), codeSizes g b := (codeIndex g).sum_comp _
      _ = _ := rfl
  simpa only [Fintype.sum_option,nodeAtom,haltAtom,blockMass] using h.symm

private theorem lower_mass {K : ℕ} (c : Macro K) : blockMass (lower c) = stateSize c := by
  induction c with
  | skip => simp [blockMass,lower,single,haltAtom,stateSize]
  | atom a => simp [blockMass,lower,single,stateSize]
  | seq p q ihp ihq =>
    letI := (lower p).finite
    letI := (lower q).finite
    change (∑ x : (lower p).Node ⊕ (lower q).Node,
      (Sum.elim (lower p).block (lower q).block x).states) = _
    rw [Fintype.sum_sum_type]
    change blockMass (lower p) + blockMass (lower q) = stateSize p + stateSize q
    rw [ihp,ihq]
  | ifFlag flag e z o ihe ihz iho =>
    letI := (lower e).finite
    letI := (lower z).finite
    letI := (lower o).finite
    change (∑ x : Unit ⊕ ((lower e).Node ⊕ ((lower z).Node ⊕ (lower o).Node)),
      (Sum.elim (fun _ => haltAtom K)
        (Sum.elim (lower e).block (Sum.elim (lower z).block (lower o).block)) x).states) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,haltAtom]
    change 1 + (blockMass (lower e) + (blockMass (lower z) + blockMass (lower o))) = _
    rw [ihe,ihz,iho]
    simp only [stateSize]
    omega

private theorem code_instruction {K : ℕ} (g : CFG K) (b : Fin (g.count+1))
    (i : Fin (codeSizes g b)) :
    (compileCFG g).program (codePC g b i) =
      if (codeAtom g b).body i = .halt then codeControl g b else
        mapInstruction (codePC g b) (reservedPorts (codeAtom g b).ports)
          ((codeAtom g b).body i) := code_fragment g b i

private theorem code_address_surjective {K : ℕ} (g : CFG K)
    (pc : Fin (compileCFG g).states) :
    ∃ (b : Fin (g.count+1)) (i : Fin (codeSizes g b)), codePC g b i = pc := by
  obtain ⟨⟨b,i⟩,hi⟩ := (addressCode (codeSizes g)).surjective pc
  exact ⟨b,i,hi⟩

private theorem compiled_unique_halt {K : ℕ} (g : CFG K)
    (pc : Fin (compileCFG g).states) (hh : (compileCFG g).program pc = .halt) :
    pc = (compileCFG g).exit := by
  obtain ⟨b,i,rfl⟩ := code_address_surjective g pc
  rw [code_instruction] at hh
  split_ifs at hh with hi
  · cases hn : (codeIndex g).symm b with
    | none =>
      have hb : b = codeIndex g none := by
        simpa only [Equiv.apply_symm_apply] using congrArg (codeIndex g) hn
      subst b
      have hs : Subsingleton (Fin (codeSizes g (codeIndex g none))) := by
        simpa only [codeSizes,codeAtom,Equiv.symm_apply_apply,nodeAtom,haltAtom] using
          (inferInstance : Subsingleton (Fin 1))
      have he : i = (codeAtom g (codeIndex g none)).entry := hs.elim _ _
      rw [he]
      rfl
    | some n =>
      cases hf : g.flow n <;> simp [codeControl,hn,hf,transfer,paidJump] at hh
  · cases hx : (codeAtom g b).body i <;> simp [hx,mapInstruction] at hh hi

private theorem compiled_no_push {K : ℕ} (g : CFG K) :
    NoPushFresh (compileCFG g).program := by
  intro pc stack bit next hh
  obtain ⟨b,i,rfl⟩ := code_address_surjective g pc
  rw [code_instruction] at hh
  split_ifs at hh with hi
  · cases hn : (codeIndex g).symm b with
    | none => simp [codeControl,hn] at hh
    | some n =>
      cases hf : g.flow n <;> simp [codeControl,hn,hf,transfer,paidJump] at hh
  · cases hx : (codeAtom g b).body i with
    | halt => exact (hi hx).elim
    | push j val target =>
      simp only [mapInstruction,hx,BitStackInstruction.push.injEq] at hh
      obtain ⟨rfl,_,_⟩ := hh
      exact Fin.castSucc_ne_last _
    | pop j empty zero one => simp [hx,mapInstruction] at hh

private def atomAvoids {K : ℕ} (a : Atom K) (i : Fin K) : Prop :=
  ∀ j, a.ports j ≠ i

private def flowAvoids {K : ℕ} {N : Type} (i : Fin K) : Flow K N → Prop
  | .ret => True
  | .jump _ => True
  | .branch flag _ _ _ => flag ≠ i

private def layoutAvoids {K : ℕ} (g : CFG K) (i : Fin K) : Prop :=
  ∀ n, atomAvoids (g.block n) i ∧ flowAvoids i (g.flow n)

private theorem lower_avoids {K : ℕ} (c : Macro K) (i : Fin K) :
    ¬ UsesPort c i → layoutAvoids (lower c) i := by
  induction c with
  | skip =>
    intro h n
    constructor
    · intro j
      exact Fin.elim0 j
    · trivial
  | atom a =>
    intro h n
    constructor
    · intro j hj
      exact h ⟨j,hj⟩
    · trivial
  | seq p q ihp ihq =>
    intro h
    have hp := ihp (fun hp => h (Or.inl hp))
    have hq := ihq (fun hq => h (Or.inr hq))
    intro n
    cases n with
    | inl n =>
      obtain ⟨ha,hf⟩ := hp n
      refine ⟨ha,?_⟩
      cases hx : (lower p).flow n <;>
        simp_all [lower,sequence,Flow.rewire,flowAvoids]
    | inr n =>
      obtain ⟨ha,hf⟩ := hq n
      refine ⟨ha,?_⟩
      cases hx : (lower q).flow n <;>
        simp_all [lower,sequence,Flow.rewire,flowAvoids]
  | ifFlag flag e z o ihe ihz iho =>
    intro h
    have hflag : flag ≠ i := fun heq => h (Or.inl heq.symm)
    have he := ihe (fun he => h (Or.inr (Or.inl he)))
    have hz := ihz (fun hz => h (Or.inr (Or.inr (Or.inl hz))))
    have ho := iho (fun ho => h (Or.inr (Or.inr (Or.inr ho))))
    intro n
    cases n with
    | inl u =>
      constructor
      · intro j
        exact Fin.elim0 j
      · exact hflag
    | inr n =>
      cases n with
      | inl n =>
        obtain ⟨ha,hf⟩ := he n
        refine ⟨ha,?_⟩
        cases hx : (lower e).flow n <;>
          simp_all [lower,conditional,Flow.rewire,flowAvoids]
      | inr n =>
        cases n with
        | inl n =>
          obtain ⟨ha,hf⟩ := hz n
          refine ⟨ha,?_⟩
          cases hx : (lower z).flow n <;>
            simp_all [lower,conditional,Flow.rewire,flowAvoids]
        | inr n =>
          obtain ⟨ha,hf⟩ := ho n
          refine ⟨ha,?_⟩
          cases hx : (lower o).flow n <;>
            simp_all [lower,conditional,Flow.rewire,flowAvoids]

private def instructionAvoids {S K : ℕ} (i : Fin K) : BitStackInstruction S K → Prop
  | .halt => True
  | .push j _ _ => j ≠ i
  | .pop j _ _ _ => j ≠ i

private theorem compiled_avoids {K : ℕ} (g : CFG K) (i : Fin K)
    (hsafe : layoutAvoids g i) (pc : Fin (compileCFG g).states) :
    instructionAvoids i.castSucc ((compileCFG g).program pc) := by
  have hports : ∀ n : Option g.Node, atomAvoids (nodeAtom g n) i := by
    intro n
    cases n with
    | none => intro j; exact Fin.elim0 j
    | some n => exact (hsafe n).1
  obtain ⟨b,j,rfl⟩ := code_address_surjective g pc
  rw [code_instruction]
  split_ifs with hhalt
  · cases hn : (codeIndex g).symm b with
    | none => simp [codeControl,hn,instructionAvoids]
    | some n =>
      have hflow := (hsafe n).2
      cases hf : g.flow n with
      | ret =>
        simpa only [codeControl,hn,hf,transfer,paidJump,instructionAvoids] using
          (Fin.castSucc_ne_last i).symm
      | jump n =>
        simpa only [codeControl,hn,hf,transfer,paidJump,instructionAvoids] using
          (Fin.castSucc_ne_last i).symm
      | branch flag e z o =>
        have hne : flag ≠ i := by simpa only [flowAvoids,hf] using hflow
        simpa only [codeControl,hn,hf,transfer,instructionAvoids] using
          (fun heq => hne ((Fin.castSucc_injective K) heq))
  · have hp := hports ((codeIndex g).symm b)
    cases hx : (codeAtom g b).body j with
    | halt => exact (hhalt hx).elim
    | push port bit next =>
      change instructionAvoids i.castSucc
        (mapInstruction (codePC g b) (reservedPorts (codeAtom g b).ports)
          (.push port bit next))
      exact fun heq => hp port ((Fin.castSucc_injective K) heq)
    | pop port empty zero one =>
      change instructionAvoids i.castSucc
        (mapInstruction (codePC g b) (reservedPorts (codeAtom g b).ports)
          (.pop port empty zero one))
      exact fun heq => hp port ((Fin.castSucc_injective K) heq)

private theorem step_avoids {S K : ℕ} (R : Fin S → BitStackInstruction S K)
    (i : Fin K) (hR : ∀ pc, instructionAvoids i (R pc)) (x : BitStackConfig S K) :
    (bitStackStep R x).tapes i = x.tapes i := by
  have hs := hR x.pc
  cases hx : R x.pc with
  | halt => simp [bitStackStep,hx]
  | push j b next =>
    have hne : i ≠ j := by simpa only [hx,instructionAvoids,ne_eq,eq_comm] using hs
    simp [bitStackStep,hx,Function.update_of_ne hne]
  | pop j empty zero one =>
    have hne : i ≠ j := by simpa only [hx,instructionAvoids,ne_eq,eq_comm] using hs
    cases ht : x.tapes j <;> simp [bitStackStep,hx,ht,Function.update_of_ne hne]

/-- Unmentioned physical data stacks retain their exact bit strings at every
actual prefix, without assuming that the macro terminates. -/
theorem compiled_macro_unused_port {K : ℕ} (c : Macro K) (f : Fin K → List Bool)
    (i : Fin K) (hi : ¬ UsesPort c i) (steps : ℕ) :
    (bitStackRun (compile c).program steps
      ⟨(compile c).entry,Fin.snoc f []⟩).tapes i.castSucc = f i := by
  induction steps with
  | zero => simp [bitStackRun]
  | succ steps ih =>
    rw [run_succ']
    exact (step_avoids (compile c).program i.castSucc
      (compiled_avoids (lower c) i (lower_avoids c i hi)) _).trans ih

/-- Complete compilation to the original push/pop/halt machine, including
exact port framing, paid control transfers and all prefix resource invariants. -/
theorem binary_stack_macro_execution : MacroCompilerSpecification := by
  intro K c
  have hhalt := compiled_final_halt (lower c)
  have hfresh := compiled_no_push (lower c)
  refine ⟨?_,hhalt,compiled_unique_halt (lower c),hfresh,?_,?_⟩
  · change (compileCFG (lower c)).states = stateSize c + 1
    rw [compiled_size,lower_mass]
    omega
  · intro f i hi steps
    exact compiled_macro_unused_port c f i hi steps
  · intro f h budget he
    obtain ⟨steps,hsteps,hrun⟩ := compiled_macro_reaches he
    let input : BitStackConfig (compile c).states (K+1) :=
      ⟨(compile c).entry,Fin.snoc f []⟩
    let output : BitStackConfig (compile c).states (K+1) :=
      ⟨(compile c).exit,Fin.snoc h []⟩
    have hbudget : bitStackRun (compile c).program budget input = output := by
      have hb : budget = (budget-steps)+steps := by omega
      rw [hb,run_add,hrun]
      exact run_halt _ output hhalt _
    refine ⟨⟨steps,hsteps,hrun⟩,hbudget,?_,?_,?_⟩
    · intro extra
      rw [Nat.add_comm budget extra,run_add,hbudget]
      exact run_halt _ output hhalt extra
    · intro j
      exact (fresh_and_space (compile c).states K (compile c).program hfresh input
        (by simp [input]) j).1
    · intro j _
      exact run_stored (compile c).program input j

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacro
