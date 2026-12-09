import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerWidth
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPhaseCost
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPreparedWord
set_option backward.isDefEq.respectTransparency false
/-! Uniform original-input costs of the producer, physical loader and G96
kernel. All high-degree algebra is proved on abstract natural-number bounds;
the actual scheduled data are substituted only after those estimates. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
open RawScheduleProducer
open scoped BigOperators
attribute [local irreducible] computedRawSchedule schedulePayloads

private theorem small_power (B i j : ℕ) (hB : 0<B) (hij : i≤j) : B^i≤B^j :=
  Nat.pow_le_pow_right hB hij

/-- A source-only bound for the actual Taylor/round/square budget, including
zero precision. The parameters are ordinary abstract naturals. -/
theorem raw_phase_source_budget_uniform (n d l e p s B : ℕ) (hB : 0<B)
    (hn : n≤B) (hd : d≤B) (hl : l≤B) (he : e≤B) (hp : p≤B) (hs : s≤B) :
    rawPhaseSourceBudget n d l e p s≤16777216*B^5 := by
  let m := p-1
  let V := n+(d+s)+m.size+(m+1)*(d+s+(m+1).size)+3
  let U := p*(d+s+p.size)+2
  let shift := 5*d+5*e+8*(s+1)*(e+1)+2*s+16
  let taylor := 12*l+5*max l 1+34+5*m.size+
    8*(m+1)*(m.size+1)+m*(1024*(6*V+1)^2+2)
  let phase := 2048*(U+p+2)^2+8*(p+1)*(l+1)+5*l+3*p+
    8*(s+1)*(e+1)+5*e+s*(rawPhaseSquareStepBudget p l+2)+37
  have h1 : 1≤B := by omega
  have h12 := small_power B 1 2 hB (by decide)
  have h25 := small_power B 2 5 hB (by decide)
  have h35 := small_power B 3 5 hB (by decide)
  have h45 := small_power B 4 5 hB (by decide)
  have h15 := small_power B 1 5 hB (by decide)
  have h5 : 1≤B^5 := Nat.succ_le_of_lt (pow_pos hB 5)
  simp only [pow_one] at h12 h15
  have hm : m≤B := by dsimp only [m]; omega
  have hm1 : m+1≤2*B := by omega
  have hms : m.size≤B := (search_nat_size_le_self m).trans hm
  have hms1 : m.size+1≤2*B := by omega
  have hmp : (m+1).size≤2*B := (search_nat_size_le_self (m+1)).trans hm1
  have hps : p.size≤B := (search_nat_size_le_self p).trans hp
  have hvprod : (m+1)*(d+s+(m+1).size)≤(2*B)*(4*B) :=
    Nat.mul_le_mul hm1 (by omega)
  have hV : V≤15*B^2 := by dsimp only [V]; nlinarith only [hn,hd,hs,hms,hvprod,h12,h1]
  have huprod : p*(d+s+p.size)≤B*(3*B) := Nat.mul_le_mul hp (by omega)
  have hU : U≤5*B^2 := by dsimp only [U]; nlinarith only [huprod,h12,h1]
  have hse : 8*(s+1)*(e+1)≤8*(2*B)*(2*B) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
  have hpl : 8*(p+1)*(l+1)≤8*(2*B)*(2*B) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
  have hshift : shift≤60*B^2 := by
    dsimp only [shift]
    nlinarith only [hd,he,hs,hse,h12,h1]
  have hv91 : 6*V+1≤91*B^2 := by nlinarith only [hV,h12,h1]
  have htbig : m*(1024*(6*V+1)^2+2)≤B*(1024*(91*B^2)^2+2) :=
    Nat.mul_le_mul hm (Nat.add_le_add_right
      (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hv91 2)) 2)
  have htsmall : 8*(m+1)*(m.size+1)≤8*(2*B)*(2*B) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 hm1) hms1
  have hmax : max l 1≤B := max_le hl h1
  have htaylor : taylor≤8479834*B^5 := by
    dsimp only [taylor]
    nlinarith only [hl,hmax,hms,htbig,htsmall,h25,h15,h5]
  have hseven : 2*p+5≤7*B := by omega
  have hsqarg := Nat.pow_le_pow_left hseven 2
  have hsquare : rawPhaseSquareStepBudget p l≤50849*B^2 := by
    dsimp only [rawPhaseSquareStepBudget]
    nlinarith only [hsqarg,hpl,hl,hp,h12,h1]
  have hloop : s*(rawPhaseSquareStepBudget p l+2)≤B*(50849*B^2+2) :=
    Nat.mul_le_mul hs (Nat.add_le_add_right hsquare 2)
  have hu8 : U+p+2≤8*B^2 := by nlinarith only [hU,hp,h12,h1]
  have hupow := Nat.pow_le_pow_left hu8 2
  have hphase : phase≤182037*B^4 := by
    have h24 := small_power B 2 4 hB (by decide)
    have h34 := small_power B 3 4 hB (by decide)
    have h14 := small_power B 1 4 hB (by decide)
    have h4 : 1≤B^4 := Nat.succ_le_of_lt (pow_pos hB 4)
    simp only [pow_one] at h14
    dsimp only [phase]
    nlinarith only [hupow,hpl,hl,hp,hse,he,hloop,h24,h34,h14,h4]
  change shift+1+taylor+1+phase≤16777216*B^5
  have hshift5 := hshift.trans (Nat.mul_le_mul_left 60 h25)
  have hphase5 := hphase.trans (Nat.mul_le_mul_left 182037 h45)
  nlinarith only [hshift5,htaylor,hphase5,h5]

private theorem prepare_envelope_uniform (n d l e p s k q L B : ℕ) (hB : 0<B)
    (hn : n≤B) (hd : d≤B) (hl : l≤B) (he : e≤B) (hp : p≤B) (hs : s≤B)
    (hk : k≤B) (hq : q≤B) (hL : L≤B) :
    rawPhaseSourceBudget n d l e p s+8192*(2*p+L+5)^2+
      134217728*(k+1)*(3*(p+L+2)+q+k+3)^2+17≤137438953472*B^5 := by
  have h1 : 1≤B := by omega
  have hr := raw_phase_source_budget_uniform n d l e p s B hB hn hd hl he hp hs
  have hcarg : 2*p+L+5≤8*B := by omega
  have hcpow := Nat.pow_le_pow_left hcarg 2
  have hc : 8192*(2*p+L+5)^2≤524288*B^2 := by nlinarith only [hcpow]
  have hpArg : 3*(p+L+2)+q+k+3≤17*B := by omega
  have hpPow := Nat.pow_le_pow_left hpArg 2
  have hk1 : k+1≤2*B := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 134217728 hk1) hpPow
  have hprep : 134217728*(k+1)*(3*(p+L+2)+q+k+3)^2≤77577846784*B^3 := by
    nlinarith only [hm]
  have h25 := small_power B 2 5 hB (by decide)
  have h35 := small_power B 3 5 hB (by decide)
  have hc5 := hc.trans (Nat.mul_le_mul_left 524288 h25)
  have hp5 := hprep.trans (Nat.mul_le_mul_left 77577846784 h35)
  have h5 : 1≤B^5 := Nat.succ_le_of_lt (pow_pos hB 5)
  nlinarith only [hr,hc5,hp5,h5]

/-- The original computed schedule discharges all guards of G96's source
cost theorem. No sign, scale or precision certificate is supplied by a caller. -/
theorem original_phase_guards (A Ω T E Z : BinaryRationalInput) :
    let p := parameters A Ω T E Z
    ∃ h : ℕ,0<binaryLSBValue p.denominator ∧
      |(binarySignedValue p.negative p.numerator : ℚ)/(binaryLSBValue p.denominator : ℚ)|≤
        (2 : ℚ)^(binaryLSBValue p.scale)/2 ∧
      binaryLSBValue p.precision=2*binaryLSBValue p.scale+2+h := by
  dsimp only [parameters]
  generalize hr : (computedRawSchedule A Ω T E Z).value=r
  let θ := rationalCoefficientFrequency A.value Ω.value T.value E.value*T.value
  let h := rationalPrecisionBits (16*(rationalFamilyRadius A.value Ω.value)^2/E.value)
  have hsem := raw_generated_schedule_semantics A Ω T E Z
  dsimp only at hsem
  rw [hr] at hsem
  obtain ⟨hvalid,_,_,_,_,_,_,harg,hs,hp,_⟩ := hsem
  have hd : 0<r.phaseArgument.den :=
    hvalid r.phaseArgument (by simp [RawGeneratedSchedule.fractions])
  have hD : 0<r.phaseArgument.den.natAbs := Int.natAbs_pos.mpr hd.ne'
  have hDq : (r.phaseArgument.den.natAbs : ℚ)=(r.phaseArgument.den : ℚ) := by
    have hh := congrArg (fun z : ℤ => (z : ℚ))
      (show (r.phaseArgument.den.natAbs : ℤ)=r.phaseArgument.den by
        rw [Int.natCast_natAbs,abs_of_pos hd])
    simpa only [Int.cast_natCast] using hh
  have harg' : (r.phaseArgument.num : ℚ)/(r.phaseArgument.den.natAbs : ℚ)=θ := by
    rw [hDq]
    exact harg
  have hscale : |(r.phaseArgument.num : ℚ)/(r.phaseArgument.den.natAbs : ℚ)|≤
      (2 : ℚ)^r.phaseScale/2 := by
    rw [harg',hs]
    have hh := rational_precision_bits_bound (2*|θ|)
    change |θ|≤(2 : ℚ)^(rationalPrecisionBits (2*|θ|))/2
    linarith
  have hshape : r.phasePrecision=2*r.phaseScale+2+h := by
    rw [hp,hs]
    rfl
  refine ⟨h,?_,?_,?_⟩
  · simpa only [binary_lsb_value_bits] using hD
  · simpa only [binary_lsb_value_bits,raw_schedule_signed_value] using hscale
  · simpa only [binary_lsb_value_bits] using hshape

/-- G96's actual budget is bounded by its source-only envelope at the original
input boundary, including its two internal transfers and SELECT computation. -/
theorem backend_budget_le_envelope (A Ω T E Z : BinaryRationalInput) :
    backendBudget A Ω T E Z≤backendEnvelope A Ω T E Z := by
  obtain ⟨h,hD,hscale,hshape⟩ := original_phase_guards A Ω T E Z
  let p := parameters A Ω T E Z
  exact (prepared_word_machine_source_cost p.negative p.numerator p.denominator p.precision
    p.scale p.prepare p.signs p.magnitudes h hD hscale hshape).1

private theorem input_field_widths (x : BinaryRationalInput) :
    (x.numerator : ℤ).natAbs.size≤x.bits ∧ (x.denominator : ℤ).natAbs.size≤x.bits := by
  have h := binary_input_fraction_width_le x
  exact ⟨(Nat.le_max_left _ _).trans h,(Nat.le_max_right _ _).trans h⟩

/-- Uniform bounds on every physical length and decoded numerical precision
used in the G96 source envelope. -/
theorem original_parameter_bounds :
    ∃ H : ℕ,0<H ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      let p := parameters A Ω T E Z
      let r := (computedRawSchedule A Ω T E Z).value
      let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
      let B := H*W
      p.numerator.length≤B ∧ p.denominator.length≤B ∧
      p.precision.length≤B ∧ p.scale.length≤B ∧ p.prepare.length≤B ∧
      binaryLSBValue p.precision≤B ∧ binaryLSBValue p.scale≤B ∧
      binaryLSBValue p.prepare≤B ∧ phaseCoefficientFieldWidth p.magnitudes≤B := by
  obtain ⟨K,hK,hwidth⟩ := schedule_payloads_widths
  refine ⟨8*K+16,by omega,?_⟩
  intro A Ω T E Z
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  have hW : 1≤W := by dsimp only [W]; omega
  have hL : A.bits+Ω.bits+T.bits+E.bits+Z.bits≤W := by dsimp only [W]; omega
  obtain ⟨hf,hp⟩ := hwidth A Ω T E Z
  obtain ⟨_,_,_,_,hfreq,harg,_,_,_,hscale,hprepare,_⟩ :=
    schedule_payloads_output_fields A Ω T E Z
  have hF := hf (34 : Fin 53)
  have hA := hf (35 : Fin 53)
  have hS := hp (1 : Fin 6)
  have hQ := hp (3 : Fin 6)
  rw [←hfreq,schedule_payloads_output] at hF
  rw [←harg,schedule_payloads_output] at hA
  rw [←hscale,schedule_payloads_output] at hS
  rw [←hprepare,schedule_payloads_output] at hQ
  change r.frequency.width+1≤K*W at hF
  change r.phaseArgument.width+1≤K*W at hA
  change r.phaseScale≤K*W at hS
  change r.prepareBits≤K*W at hQ
  have hN : r.phaseArgument.num.natAbs.size≤K*W := by
    have hh : r.phaseArgument.num.natAbs.size≤r.phaseArgument.width := Nat.le_max_left _ _
    omega
  have hD : r.phaseArgument.den.natAbs.size≤K*W := by
    have hh : r.phaseArgument.den.natAbs.size≤r.phaseArgument.width := Nat.le_max_right _ _
    omega
  have hFN : r.frequency.num.natAbs.size≤K*W := by
    have hh : r.frequency.num.natAbs.size≤r.frequency.width := Nat.le_max_left _ _
    omega
  have hFD : r.frequency.den.natAbs.size≤K*W := by
    have hh : r.frequency.den.natAbs.size≤r.frequency.width := Nat.le_max_right _ _
    omega
  have hcast := (schedule_payloads_phase_output_cast A Ω T E Z).trans
    (schedule_payloads_phase A Ω T E Z)
  rw [schedule_payloads_output] at hcast
  have hPshape : r.phasePrecision=2*(schedulePayloads A Ω T E Z).precisions 1+2+
      (schedulePayloads A Ω T E Z).precisions 2 := by exact_mod_cast hcast
  have hP : r.phasePrecision≤3*(K*W)+2 := by
    rw [hPshape]
    have hh1 := hp (1 : Fin 6)
    have hh2 := hp (2 : Fin 6)
    rw [schedule_payloads_output] at hh1 hh2
    change (schedulePayloads A Ω T E Z).precisions 1≤K*W at hh1
    change (schedulePayloads A Ω T E Z).precisions 2≤K*W at hh2
    omega
  have hps := search_nat_size_le_self r.phasePrecision
  have hss := search_nat_size_le_self r.phaseScale
  have hqs := search_nat_size_le_self r.prepareBits
  obtain ⟨hAn,hAd⟩ := input_field_widths A
  obtain ⟨hOn,hOd⟩ := input_field_widths Ω
  have hmag : ∀ i : Fin 6,((parameters A Ω T E Z).magnitudes i).length≤(K+1)*W := by
    intro i
    fin_cases i
    · change (A.numerator : ℤ).natAbs.bits.length≤(K+1)*W
      rw [Nat.size_eq_bits_len]
      nlinarith only [hAn,hL,hW,hK]
    · change (A.denominator : ℤ).natAbs.bits.length≤(K+1)*W
      rw [Nat.size_eq_bits_len]
      nlinarith only [hAd,hL,hW,hK]
    · change (Ω.numerator : ℤ).natAbs.bits.length≤(K+1)*W
      rw [Nat.size_eq_bits_len]
      nlinarith only [hOn,hL,hW,hK]
    · change (Ω.denominator : ℤ).natAbs.bits.length≤(K+1)*W
      rw [Nat.size_eq_bits_len]
      nlinarith only [hOd,hL,hW,hK]
    · change r.frequency.num.natAbs.bits.length≤(K+1)*W
      rw [Nat.size_eq_bits_len]
      nlinarith only [hFN,hW]
    · change r.frequency.den.natAbs.bits.length≤(K+1)*W
      rw [Nat.size_eq_bits_len]
      nlinarith only [hFD,hW]
  have hcoef : phaseCoefficientFieldWidth (parameters A Ω T E Z).magnitudes≤(8*K+16)*W := by
    calc
      _ ≤ ∑ _ : Fin 6,(K+1)*W := Finset.sum_le_sum (fun i _ => hmag i)
      _ = 6*((K+1)*W) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      _ ≤ (8*K+16)*W := by nlinarith only [hW,hK]
  dsimp only [parameters]
  change r.phaseArgument.num.natAbs.bits.length≤(8*K+16)*W ∧
    r.phaseArgument.den.natAbs.bits.length≤(8*K+16)*W ∧
    r.phasePrecision.bits.length≤(8*K+16)*W ∧
    r.phaseScale.bits.length≤(8*K+16)*W ∧
    r.prepareBits.bits.length≤(8*K+16)*W ∧
    binaryLSBValue r.phasePrecision.bits≤(8*K+16)*W ∧
    binaryLSBValue r.phaseScale.bits≤(8*K+16)*W ∧
    binaryLSBValue r.prepareBits.bits≤(8*K+16)*W ∧
    phaseCoefficientFieldWidth (parameters A Ω T E Z).magnitudes≤(8*K+16)*W
  simp only [Nat.size_eq_bits_len,binary_lsb_value_bits]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hcoef⟩
  all_goals nlinarith only [hN,hD,hP,hS,hQ,hps,hss,hqs,hW,hK]

private theorem scaled_fifth (H W : ℕ) : (H*W)^5=H^5*W^5 := mul_pow H W 5

/-- All backend input lengths and decoded precisions come from the original
physical data; the actual numerical producer has one uniform fifth-degree bound. -/
theorem backend_budget_uniform :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      let r := (computedRawSchedule A Ω T E Z).value
      let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
      backendBudget A Ω T E Z≤C*W^5 := by
  obtain ⟨H,hH,hbounds⟩ := original_parameter_bounds
  refine ⟨137438953472*H^5,by positivity,?_⟩
  intro A Ω T E Z
  let p := parameters A Ω T E Z
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+
    (computedRawSchedule A Ω T E Z).value.frequencyBits+1
  have hW : 0<W := by dsimp only [W]; omega
  obtain ⟨hn,hd,hl,he,hq,hp,hs,hk,hL⟩ := hbounds A Ω T E Z
  have hu := prepare_envelope_uniform p.numerator.length p.denominator.length
    p.precision.length p.scale.length (binaryLSBValue p.precision)
    (binaryLSBValue p.scale) (binaryLSBValue p.prepare) p.prepare.length
    (phaseCoefficientFieldWidth p.magnitudes) (H*W) (Nat.mul_pos hH hW)
    hn hd hl he hp hs hk hq hL
  have henv : backendEnvelope A Ω T E Z≤137438953472*(H*W)^5 := by
    dsimp only [backendEnvelope,phaseWeightPrepareSourceBudget]
    dsimp only [p] at hu
    omega
  calc
    backendBudget A Ω T E Z≤backendEnvelope A Ω T E Z := backend_budget_le_envelope A Ω T E Z
    _ ≤ 137438953472*(H*W)^5 := henv
    _ = (137438953472*H^5)*W^5 := by rw [scaled_fifth,Nat.mul_assoc]

/-- Every COPY, DROP, false sign-header PUSH and the closing skip is paid by
the fixed loader's original-input linear budget. -/
theorem loader_budget_uniform :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0<A.value → A.value<Ω.value →
      let r := (computedRawSchedule A Ω T E Z).value
      let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
      loaderBudget (primaryFrame A Ω T E Z r)≤C*W := by
  obtain ⟨K,hK,hwidth⟩ := final_stage_uniform_tape_lengths
  refine ⟨55*K+101,by omega,?_⟩
  intro A Ω T E Z ha haw
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  have hW : 1≤W := by dsimp only [W]; omega
  obtain ⟨f,_,_,_,hstage⟩ := complete_dag_execution A Ω T E Z ha haw
  have hb : ∀ port : Register,(f port).length≤K*W := by
    simpa only [W,r,schedule_payloads_output] using hwidth A Ω T E Z f hstage
  have hdata := data_output_frame_length_le A Ω T E Z f hstage (K*W) hb
  rw [schedule_payloads_output] at hdata
  change ∀ port : Register,(primaryFrame A Ω T E Z r port).length≤K*W+1 at hdata
  have h10 := hdata (reg 10)
  have h11 := hdata (reg 11)
  have h18 := hdata (reg 18)
  have h17 := hdata (reg 17)
  have h22 := hdata (reg 22)
  have h23 := hdata (reg 23)
  have h24 := hdata (reg 24)
  have h25 := hdata (reg 25)
  have h8 := hdata (reg 8)
  have h9 := hdata (reg 9)
  have h19 := hdata (reg 19)
  change loaderBudget (primaryFrame A Ω T E Z r)≤(55*K+101)*W
  dsimp only [loaderBudget]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  nlinarith only [h10,h11,h18,h17,h22,h23,h24,h25,h8,h9,h19,hW]

private theorem combined_factors (D L K W n a b : ℕ)
    (hn : n≤D*W^3) (ha : a≤L*W) (hb : b≤K*W^5) (hW : 0<W) :
    n+(a+(b+1))≤(D+L+K+1)*W^5 := by
  have h35 := small_power W 3 5 hW (by decide)
  have h15 := small_power W 1 5 hW (by decide)
  simp only [pow_one] at h15
  have hn5 := hn.trans (Nat.mul_le_mul_left D h35)
  have ha5 := ha.trans (Nat.mul_le_mul_left L h15)
  have h5 : 1≤W^5 := Nat.succ_le_of_lt (pow_pos hW 5)
  nlinarith only [hn5,ha5,hb,h5]

/-- A producer's actual cubic budget, the full physical loader and G96's
actual kernel budget including its exit share one uniform original-input bound. -/
theorem combined_budget_uniform (D : ℕ) :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
      0<Z.value → Z.value<1 →
      let r := (computedRawSchedule A Ω T E Z).value
      let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
      ∀ n : ℕ,n≤D*W^3 → sourceBudget n A Ω T E Z≤C*W^5 := by
  obtain ⟨L,hL,hloader⟩ := loader_budget_uniform
  obtain ⟨K,hK,hbackend⟩ := backend_budget_uniform
  refine ⟨D+L+K+1,by omega,?_⟩
  intro A Ω T E Z ha haw _ _ _ _
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  change ∀ n : ℕ,n≤D*W^3 → sourceBudget n A Ω T E Z≤(D+L+K+1)*W^5
  intro n hn
  have hl := hloader A Ω T E Z ha haw
  have hb := hbackend A Ω T E Z
  change loaderBudget (primaryFrame A Ω T E Z r)≤L*W at hl
  change backendBudget A Ω T E Z≤K*W^5 at hb
  have hW : 0<W := by dsimp only [W]; omega
  exact combined_factors D L K W n _ _ hn hl hb hW

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
