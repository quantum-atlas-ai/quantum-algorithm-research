import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleDAGExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleSearchExecution
set_option backward.isDefEq.respectTransparency false
/-! Actual search-port updates and promotion inside the original fraction DAG. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

theorem aux_reg_ne (r : Register) (c : ℕ) (hc : c<190) (h : r.val≠c) :
    r≠reg c := by
  intro he
  have hv := congrArg Fin.val he
  have hh : (reg c).val=c := Nat.mod_eq_of_lt hc
  rw [hh] at hv
  exact h hv

theorem dag_invariant_of_frame (f g : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hf : DAGInvariant f s n)
    (hp : ∀ r : Register,32≤r.val → r.val<138 → g r=f r)
    (hc : CleanData g) (hz : g (reg 151)=f (reg 151)) : DAGInvariant g s n := by
  refine ⟨?_,hc,hz.trans hf.zero⟩
  intro i
  have hi := i.isLt
  have hn := fraction_num_val i
  have hd := fraction_den_val i
  have hpn := hp (fraction i).num (by omega) (by omega)
  have hpd := hp (fraction i).den (by omega) (by omega)
  simpa only [StoresPair,PairEmpty,hpn,hpd] using hf.fractions i

theorem dag_update_aux (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (r : Register) (xs : List Bool) (hf : DAGInvariant f s n)
    (hlo : 138≤r.val) (hhi : r.val<158) (hz : r≠reg 151) :
    DAGInvariant (Function.update f r xs) s n := by
  apply dag_invariant_of_frame f _ s n hf
  · intro j _ hj
    apply Function.update_of_ne
    intro he
    have hv := congrArg Fin.val he
    omega
  · intro j hj
    rw [Function.update_of_ne (show j≠r from by
      intro he; have hv := congrArg Fin.val he; omega)]
    exact hf.clean j hj
  · exact Function.update_of_ne (Ne.symm hz) _ _

theorem bracket_output_off (f : TapeFrame) (N D k : ℕ) (r : Register)
    (h144 : r≠reg 144) (h145 : r≠reg 145) (h146 : r≠reg 146) :
    bracketOutputFrame f N D k r=f r := by
  simp only [bracketOutputFrame,Function.update_of_ne h146,
    Function.update_of_ne h145,Function.update_of_ne h144]

theorem bracket_output_dag (f : TapeFrame) (s : SchedulePayloads) (n N D k : ℕ)
    (hf : DAGInvariant f s n) : DAGInvariant (bracketOutputFrame f N D k) s n := by
  apply dag_update_aux _ s n (reg 146) _
    (dag_update_aux _ s n (reg 145) _
      (dag_update_aux f s n (reg 144) _ hf (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

theorem phase_precision_output_off (f : TapeFrame) (s h : ℕ) (r : Register)
    (h147 : r≠reg 147) (h148 : r≠reg 148) (h149 : r≠reg 149)
    (h180 : r≠reg 180) (h181 : r≠reg 181) :
    phasePrecisionOutput f s h r=f r := by
  simp only [phasePrecisionOutput,Function.update_of_ne h181,Function.update_of_ne h180,
    Function.update_of_ne h149,Function.update_of_ne h148,Function.update_of_ne h147]

theorem phase_precision_output_dag (f : TapeFrame) (s : SchedulePayloads) (n a b : ℕ)
    (hf : DAGInvariant f s n) : DAGInvariant (phasePrecisionOutput f a b) s n := by
  apply dag_invariant_of_frame f _ s n hf
  · intro r _ hr
    apply phase_precision_output_off
    all_goals apply aux_reg_ne _ _ (by decide); omega
  · intro r hr
    by_cases h180 : r=reg 180
    · subst r
      simp only [phasePrecisionOutput,Function.update_of_ne
        (by decide : reg 180≠reg 181),Function.update_self]
    · by_cases h181 : r=reg 181
      · subst r
        simp only [phasePrecisionOutput,Function.update_self]
      · rw [phase_precision_output_off f a b r
          (aux_reg_ne r 147 (by decide) (by omega))
          (aux_reg_ne r 148 (by decide) (by omega))
          (aux_reg_ne r 149 (by decide) (by omega)) h180 h181]
        exact hf.clean r hr
  · exact phase_precision_output_off f a b (reg 151)
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem retry_fuel_output_off (f : TapeFrame) (j : ℕ) (r : Register)
    (h150 : r≠reg 150) (h180 : r≠reg 180) : retryFuelOutput f j r=f r := by
  simp only [retryFuelOutput,Function.update_of_ne h180,Function.update_of_ne h150]

theorem retry_fuel_output_dag (f : TapeFrame) (s : SchedulePayloads) (n j : ℕ)
    (hf : DAGInvariant f s n) : DAGInvariant (retryFuelOutput f j) s n := by
  apply dag_invariant_of_frame f _ s n hf
  · intro r _ hr
    apply retry_fuel_output_off
    all_goals apply aux_reg_ne _ _ (by decide); omega
  · intro r hr
    by_cases h180 : r=reg 180
    · subst r
      simp only [retryFuelOutput,Function.update_self]
    · rw [retry_fuel_output_off f j r (aux_reg_ne r 150 (by decide) (by omega)) h180]
      exact hf.clean r hr
  · exact retry_fuel_output_off f j (reg 151) (by decide) (by decide)

def promoteBracketMacroBound (N D : ℕ) : ℕ := 5*N.bits.length+5*D.bits.length+13

theorem promote_bracket_executes (f : TapeFrame) (low : Bool) (dst : FractionRegister)
    (N D : ℕ) (hc : WorkClean f)
    (hn : f (if low then reg 144 else reg 145)=N.bits) (hd : f (reg 146)=D.bits)
    (hempty : PairEmpty f (fraction dst)) :
    ∃ m ≤ promoteBracketMacroBound N D,
      Executes (promoteBracket low dst) f
        (writePair f (fraction dst) ⟨(N : ℤ),(D : ℤ)⟩) m := by
  let src : Register := if low then reg 144 else reg 145
  let p := fraction dst
  let f₁ := Function.update f p.num (signedEncoding (N : ℤ))
  let f₂ := Function.update f₁ p.den (signedEncoding (D : ℤ))
  have hsrcval : 138 ≤ src.val := by dsimp only [src]; cases low <;> decide
  have hsrc188 : src≠reg 188 := by dsimp only [src]; cases low <;> decide
  have hnv := fraction_num_val dst
  have hsn : src≠p.num := by
    intro he
    have hv := congrArg Fin.val he
    change src.val=(fraction dst).num.val at hv
    have hi := dst.isLt
    omega
  have hsource : f src=N.bits := hn
  have he₁ : Executes (signedView src p.num) f f₁ (5*N.bits.length+6) := by
    simpa only [hsource,←nat_signed_encoding] using
      signed_view_executes f src p.num hsn hsrc188 (fraction_safe dst).1.2 hempty.1 hc.2
  have hc₁ : WorkClean f₁ := fraction_work_clean_update f p.num _ hc (fraction_safe dst).1
  have h146n : reg 146≠p.num := by
    intro he
    have hv := congrArg Fin.val he
    change 146=(fraction dst).num.val at hv
    have hi := dst.isLt
    omega
  have hd₁ : f₁ (reg 146)=D.bits := by
    dsimp only [f₁]
    rw [Function.update_of_ne h146n]
    exact hd
  have hempty₁ : f₁ p.den=[] := by
    dsimp only [f₁]
    rw [Function.update_of_ne (Ne.symm (fraction_safe dst).2.2)]
    exact hempty.2
  have h146d : reg 146≠p.den := by
    have hdv := fraction_den_val dst
    intro he
    have hv := congrArg Fin.val he
    change 146=(fraction dst).den.val at hv
    have hi := dst.isLt
    omega
  have he₂ : Executes (signedView (reg 146) p.den) f₁ f₂ (5*D.bits.length+6) := by
    simpa only [hd₁,←nat_signed_encoding] using
      signed_view_executes f₁ (reg 146) p.den h146d (by decide)
        (fraction_safe dst).2.1.2 hempty₁ hc₁.2
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.skip f₂))
  refine ⟨_,?_,he⟩
  dsimp only [promoteBracketMacroBound]
  omega

theorem promote_bracket_dag_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hn : n<53) (hf : DAGInvariant f s n) (low : Bool) (N D : ℕ)
    (hnum : f (if low then reg 144 else reg 145)=N.bits)
    (hden : f (reg 146)=D.bits)
    (heq : (⟨(N : ℤ),(D : ℤ)⟩ : RawScheduleFraction)=s.fractions ⟨n,hn⟩) :
    Within (promoteBracket low ⟨n,hn⟩) f
      (writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)) (promoteBracketMacroBound N D) := by
  simpa only [Within,heq] using promote_bracket_executes f low ⟨n,hn⟩ N D
    (clean_data_work f hf.clean) hnum hden (dag_empty f s n hf hn)

theorem precision_dag_step (f : TapeFrame) (s : SchedulePayloads) (n : ℕ)
    (hf : DAGInvariant f s n) (i : FractionRegister) (hi : i.val<n)
    (dst : Register) (k : ℕ)
    (hlo : 138≤dst.val) (hhi : dst.val<158) (hz : dst≠reg 151)
    (hv : (s.fractions i).Valid) (hempty : f dst=[])
    (heq : (rawSchedulePrecision (s.fractions i)).value=k) :
    Within (precision (fraction i) dst) f (Function.update f dst k.bits)
      (precisionMacroBound (s.fractions i).num (s.fractions i).den.toNat) ∧
    DAGInvariant (Function.update f dst k.bits) s n := by
  let x := s.fractions i
  have hpos : 0<x.den := hv
  have hcast : (x.den.toNat : ℤ)=x.den := Int.toNat_of_nonneg (le_of_lt hpos)
  have hD : 0<x.den.toNat := by omega
  have hcastQ : (x.den.toNat : ℚ)=(x.den : ℚ) := by exact_mod_cast hcast
  have hk : precisionValue x.num x.den.toNat=k := by
    dsimp only [precisionValue]
    rw [hcastQ]
    change rationalPrecisionBits x.value=k
    rw [←raw_schedule_precision_value x hv]
    exact heq
  have hstores := dag_stores f s n hf i hi
  have hden : f (fraction i).den=signedEncoding (x.den.toNat : ℤ) := by
    rw [hcast]
    exact hstores.2
  have hsafe : SafeRegister dst := by
    refine ⟨Or.inl hhi,?_⟩
    apply aux_reg_ne dst 188 (by decide)
    omega
  have he := precision_executes f (fraction i) dst x.num x.den.toNat hD
    (clean_data_work f hf.clean) (fraction_safe i).1 (fraction_safe i).2.1 hsafe
    hstores.1 hden hempty
  constructor
  · simpa only [Within,hk,x] using he
  · exact dag_update_aux f s n dst k.bits hf hlo hhi hz

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
