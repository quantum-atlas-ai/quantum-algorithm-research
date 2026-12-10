import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPhaseCostModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhaseConsumers
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerCoefficients
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackGeneratedPhaseConsumers
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Frequency
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The original scheduled widths feed actual instruction budgets. Raw and
canonical fraction encodings are compared only in the proof, using injectivity
of their fixed dyadic decoder; no normalization or GCD is executed for free. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 300000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

private theorem dyadic_injective (p : ℕ) : Function.Injective (integerDyadicValue p) := by
  intro a b he
  apply Prod.ext
  · have h := congrArg Prod.fst he
    change (a.1 : ℚ)/(2 : ℚ)^p = (b.1 : ℚ)/(2 : ℚ)^p at h
    have hc : (a.1 : ℚ) = (b.1 : ℚ) := (div_left_inj' (by positivity)).mp h
    exact_mod_cast hc
  · have h := congrArg Prod.snd he
    change (a.2 : ℚ)/(2 : ℚ)^p = (b.2 : ℚ)/(2 : ℚ)^p at h
    have hc : (a.2 : ℚ) = (b.2 : ℚ) := (div_left_inj' (by positivity)).mp h
    exact_mod_cast hc

/-- Semantic normalization is a proof bridge, not a runtime operation. -/
theorem raw_phase_prefix_value (N : ℤ) (D s p j : ℕ) (hD : 0 < D) :
    integerDyadicValue p (integerDyadicSquares (2^p)
      (integerHornerRound (2^p) (integerTaylorRecord N (D*2^s) p)) j) =
      dyadicPhaseSquares p (rationalPhaseTaylor (((N : ℚ)/(D : ℚ))/(2 : ℚ)^s) p) j := by
  rw [integer_dyadic_squares_eq,integer_taylor_record_eq,
    integer_taylor_eq N (D*2^s) p (Nat.mul_pos hD (by positivity))]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_div_div]

/-- G28's scheduled phase bounds also hold for the unreduced raw record,
because both already-rounded integer orbits have the same fixed decoder. -/
theorem raw_phase_scheduled_prefix_width (N : ℤ) (D s h j : ℕ) (hD : 0 < D)
    (hscale : |(N : ℚ)/(D : ℚ)| ≤ (2 : ℚ)^s/2) (hj : j ≤ s) :
    let p := 2*s+2+h
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p) (integerTaylorRecord N (D*2^s) p)) j
    z.1.natAbs.size ≤ p+2 ∧ z.2.natAbs.size ≤ p+2 := by
  let θ : ℚ := (N : ℚ)/(D : ℚ)
  let p := 2*s+2+h
  have he : integerDyadicSquares (2^p)
      (integerHornerRound (2^p) (integerTaylorRecord N (D*2^s) p)) j =
      integerDyadicSquares (2^p)
        (integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^s) p)) j := by
    apply dyadic_injective p
    rw [raw_phase_prefix_value N D s p j hD,integer_phase_prefix_eq]
  obtain ⟨_,_,_,_,_,_,hw⟩ := rational_integer_phase_data_widths.1 θ s h hscale
  change (integerDyadicSquares (2^p)
    (integerHornerRound (2^p) (integerTaylorRecord N (D*2^s) p)) j).1.natAbs.size ≤ p+2 ∧
    (integerDyadicSquares (2^p)
    (integerHornerRound (2^p) (integerTaylorRecord N (D*2^s) p)) j).2.natAbs.size ≤ p+2
  rw [he]
  exact ⟨(hw j hj).1,(hw j hj).2.1⟩

private theorem scaled_integer_bound (N : ℤ) (D s : ℕ) (hD : 0 < D)
    (hscale : |(N : ℚ)/(D : ℚ)| ≤ (2 : ℚ)^s/2) : 2*N.natAbs ≤ D*2^s := by
  have hden : (0 : ℚ) < D := by exact_mod_cast hD
  have habsnum : (N.natAbs : ℚ) = |(N : ℚ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs N)
  rw [abs_div,abs_of_pos hden,← habsnum] at hscale
  have hh := (div_le_iff₀ hden).mp hscale
  have hh' : (2 : ℚ)*N.natAbs ≤ (D : ℚ)*2^s := by linarith
  exact_mod_cast hh'

private theorem raw_square_budget (z : ℤ × ℤ) (ps : List Bool)
    (ha : z.1.natAbs.size ≤ binaryLSBValue ps+2)
    (hb : z.2.natAbs.size ≤ binaryLSBValue ps+2) :
    binarySquareWritebackBudget z.1.natAbs.bits z.2.natAbs.bits ps ≤
      rawPhaseSquareStepBudget (binaryLSBValue ps) ps.length := by
  simp only [binarySquareWritebackBudget,binaryRoundedSquareBudget,binaryClockBudget,
    Nat.size_eq_bits_len,rawPhaseSquareStepBudget]
  have hs : z.1.natAbs.size+z.2.natAbs.size+1 ≤ 2*binaryLSBValue ps+5 := by omega
  have hs2 : (z.1.natAbs.size+z.2.natAbs.size+1)^2 ≤ (2*binaryLSBValue ps+5)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hs hs
  nlinarith

private theorem record_decode (x : ℤ) :
    binarySignedValue (decide (x<0)) x.natAbs.bits = x := by
  by_cases hx : x < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hx,abs_of_neg hx]
  · simp [binarySignedValue,binary_lsb_value_bits,hx,abs_of_nonneg (le_of_not_gt hx)]

private theorem raw_record_budget (z : IntegerHornerRecord) (ps ks : List Bool)
    (hwidth : ∀ j, j < binaryLSBValue ks →
      let v := integerDyadicSquares (2^(binaryLSBValue ps))
        (integerHornerRound (2^(binaryLSBValue ps)) z) j
      v.1.natAbs.size ≤ binaryLSBValue ps+2 ∧ v.2.natAbs.size ≤ binaryLSBValue ps+2) :
    let p := binaryLSBValue ps
    let s := binaryLSBValue ks
    let B := recordPhaseWidth z
    binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks ≤
      2048*(B+p+2)^2+8*(p+1)*(ps.length+1)+5*ps.length+3*p+
        8*(s+1)*(ks.length+1)+5*ks.length+s*(rawPhaseSquareStepBudget p ps.length+2)+37 := by
  let p := binaryLSBValue ps
  let s := binaryLSBValue ks
  let B := recordPhaseWidth z
  have hx : z.re.natAbs.bits.length ≤ B := by
    simp only [Nat.size_eq_bits_len]; exact Nat.le_max_left _ _
  have hy : z.im.natAbs.bits.length ≤ B := by
    simp only [Nat.size_eq_bits_len]; exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hd : z.den.bits.length ≤ B := by
    simp only [Nat.size_eq_bits_len]; exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hf : (recordPhaseScaleTape p).length ≤ B+p+1 := by
    simp only [recordPhaseScaleTape,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]; omega
  have hb0 := binary_horner_round_budget_of_width z.re.natAbs.bits z.im.natAbs.bits
    z.den.bits (recordPhaseScaleTape p) (B+p+1) (by omega) (by omega) (by omega) hf
  have hb : binaryHornerRoundBudget z.re.natAbs.bits z.im.natAbs.bits
      z.den.bits (recordPhaseScaleTape p) ≤ 2048*(B+p+2)^2 := by
    simpa only [Nat.add_assoc] using hb0
  have hseed : recordPhaseSeed (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps = integerHornerRound (2^p) z := by
    simp only [recordPhaseSeed,record_decode,integerHornerRound,p,binary_lsb_value_bits]
  have hw := square_loop_work_le ps (squareLoopEncode (integerHornerRound (2^p) z)) s
    (rawPhaseSquareStepBudget p ps.length) (by
      intro j hj
      rw [square_loop_tapes_encode]
      simp only [squareLoopEncode,List.tail_cons]
      exact raw_square_budget _ ps (hwidth j hj).1 (hwidth j hj).2)
  change binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
    z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks ≤ _
  simp only [binaryRecordPhaseBudget,hseed,binaryClockBudget,binarySquareLoopBudget]
  change 8*(p+1)*(ps.length+1)+8+5*ps.length+3*p+16+
    binaryHornerRoundBudget z.re.natAbs.bits z.im.natAbs.bits z.den.bits (recordPhaseScaleTape p)+
    (5*ks.length+(8*(s+1)*(ks.length+1)+8)+4+
      squareLoopWork ps (squareLoopEncode (integerHornerRound (2^p) z)) s) ≤ _
  dsimp only [p,s,B] at *
  omega


private theorem raw_phase_budget_checked (nn : Bool) (ns ds ps ks : List Bool) (h : ℕ)
    (hD : 0 < binaryLSBValue ds)
    (hscale : |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)| ≤
      (2 : ℚ)^(binaryLSBValue ks)/2)
    (hp : binaryLSBValue ps = 2*binaryLSBValue ks+2+h) :
    binaryRawGeneratedPhaseBudget nn ns ds ps ks ≤
      rawPhaseSourceBudget ns.length ds.length ps.length ks.length
        (binaryLSBValue ps) (binaryLSBValue ks) := by
  let p := binaryLSBValue ps
  let s := binaryLSBValue ks
  let N := binarySignedValue nn ns
  let D := binaryLSBValue ds
  let scaled := denominatorScaleTape ds ks
  let m := p-1
  let W := ns.length+(ds.length+s)+m.size+(m+1)*(ds.length+s+(m+1).size)+3
  let B := p*(ds.length+s+p.size)+2
  let z := integerTaylorRecord N (D*2^s) p
  have hscaled : binaryLSBValue scaled = D*2^s := denominator_scale_value ds ks
  have hlen : scaled.length = ds.length+s := denominator_scale_length ds ks
  have hd : 0 < binaryLSBValue scaled := by
    rw [hscaled]; exact Nat.mul_pos hD (by positivity)
  have hs : 2*N.natAbs ≤ binaryLSBValue scaled := by
    rw [hscaled]; exact scaled_integer_bound N D s hD hscale
  have hsize : (binaryLSBValue scaled).size ≤ ds.length+s := by
    rw [← hlen]; exact Nat.size_le.mpr (binary_lsb_value_lt_pow_length scaled)
  have hW : hornerLoopWidth ns scaled m.bits ≤ W := by
    have hmul := Nat.mul_le_mul_left (m+1) (Nat.add_le_add_right hsize (m+1).size)
    simp only [hornerLoopWidth,binary_lsb_value_bits,Nat.size_eq_bits_len,hlen]
    change ns.length+(ds.length+s)+m.size+
      (m+1)*((binaryLSBValue scaled).size+(m+1).size)+3 ≤ W
    dsimp only [W]; omega
  have ht0 := taylor_record_scaled_budget nn ns scaled ps hd hs
  have hW2 : (6*hornerLoopWidth ns scaled m.bits+1)^2 ≤ (6*W+1)^2 := by
    have hh : 6*hornerLoopWidth ns scaled m.bits+1 ≤ 6*W+1 := by omega
    simpa only [pow_two] using Nat.mul_le_mul hh hh
  have ht : binaryTaylorRecordBudget nn ns scaled ps ≤
      12*ps.length+5*max ps.length 1+34+5*m.size+
        8*(m+1)*(m.size+1)+m*(1024*(6*W+1)^2+2) := by
    have hm := Nat.mul_le_mul_left m (Nat.add_le_add_right (Nat.mul_le_mul_left 1024 hW2) 2)
    dsimp only at ht0
    change binaryTaylorRecordBudget nn ns scaled ps ≤ _ at ht0
    dsimp only [m,p] at *
    omega
  have hz : recordPhaseWidth z ≤ B := by
    have hh := taylor_record_width_scaled N (binaryLSBValue scaled) p hd hs
    have hm := Nat.mul_le_mul_left p (Nat.add_le_add_right hsize p.size)
    rw [hscaled] at hh hm
    change recordPhaseWidth z ≤ B
    dsimp only [B,z] at *
    omega
  have hr0 := raw_record_budget z ps ks (by
    intro j hj
    have hw := raw_phase_scheduled_prefix_width N D s h j hD hscale (by omega)
    dsimp only at hw
    have hprec : p = 2*s+2+h := hp
    simpa only [← hprec] using hw)
  have hB2 : (recordPhaseWidth z+p+2)^2 ≤ (B+p+2)^2 := by
    have hh : recordPhaseWidth z+p+2 ≤ B+p+2 := by omega
    simpa only [pow_two] using Nat.mul_le_mul hh hh
  have hr : binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks ≤
      2048*(B+p+2)^2+8*(p+1)*(ps.length+1)+5*ps.length+3*p+
        8*(s+1)*(ks.length+1)+5*ks.length+s*(rawPhaseSquareStepBudget p ps.length+2)+37 := by
    have hm := Nat.mul_le_mul_left 2048 hB2
    dsimp only at hr0
    dsimp only [p,s] at *
    omega
  have hzEq : generatedPhaseRecord nn ns scaled ps = z := by
    unfold generatedPhaseRecord
    rw [hscaled]
  simp only [binaryRawGeneratedPhaseBudget,binaryGeneratedPhaseBudget]
  change binaryDenominatorScaleBudget ds ks+1+
    (binaryTaylorRecordBudget nn ns scaled ps+1+
      binaryRecordPhaseBudget (decide ((generatedPhaseRecord nn ns scaled ps).re<0))
        (decide ((generatedPhaseRecord nn ns scaled ps).im<0))
        (generatedPhaseRecord nn ns scaled ps).re.natAbs.bits
        (generatedPhaseRecord nn ns scaled ps).im.natAbs.bits
        (generatedPhaseRecord nn ns scaled ps).den.bits ps ks) ≤ _
  rw [hzEq]
  simp only [rawPhaseSourceBudget,binaryDenominatorScaleBudget,binaryClockBudget]
  change (5*ds.length+5*ks.length+(8*(s+1)*(ks.length+1)+8)+2*s+8)+1+
    (binaryTaylorRecordBudget nn ns scaled ps+1+
      binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
        z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks) ≤
    (5*ds.length+5*ks.length+8*(s+1)*(ks.length+1)+2*s+16)+1+
    (12*ps.length+5*max ps.length 1+34+5*m.size+
      8*(m+1)*(m.size+1)+m*(1024*(6*W+1)^2+2))+1+
    (2048*(B+p+2)^2+8*(p+1)*(ps.length+1)+5*ps.length+3*p+
      8*(s+1)*(ks.length+1)+5*ks.length+s*(rawPhaseSquareStepBudget p ps.length+2)+37)
  dsimp only [p,s,m,W,B] at *
  omega

/-- Complete source-only primitive instruction bound and certified phase error,
with no supplied record or orbit width and with all source padding charged. -/
theorem binary_raw_phase_source_cost : RawPhaseSourceCostContract := by
  intro nn ns ds ps ks h hD hscale hp
  dsimp only
  refine ⟨raw_phase_budget_checked nn ns ds ps ks h hD hscale hp,?_⟩
  have ho := binary_stack_raw_generated_phase_execution nn ns ds ps ks hD
  rw [ho.2.2.2.2.2.2.2.1]
  unfold rawPhaseValue rawPhaseRecord
  rw [raw_phase_prefix_value _ _ _ _ _ hD]
  change ‖gaussianRatComplex (rationalPhaseApprox
    ((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ))
    (binaryLSBValue ks) (binaryLSBValue ps)) - _‖ ≤ _
  rw [hp]
  simpa only [Rat.cast_div] using rational_phase_scheduled_error _ _ h hscale


/-- Canonical signed/natural source encodings, with the same raw source cost
and original-schedule error. Forming upstream parameter fields is not free. -/
theorem raw_phase_source_cost_all_int (N : ℤ) (D p s h : ℕ) (hD : 0 < D)
    (hscale : |(N : ℚ)/(D : ℚ)| ≤ (2 : ℚ)^s/2) (hp : p = 2*s+2+h) :
    let nn := decide (N<0)
    let fuel := binaryRawGeneratedPhaseBudget nn N.natAbs.bits D.bits p.bits s.bits
    let run := rawGeneratedPhaseMachineRun N D p s
    fuel ≤ rawPhaseSourceBudget N.natAbs.size D.size p.size s.size p s ∧
    ‖gaussianRatComplex (integerDyadicValue p
        (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))) -
      Complex.exp (Complex.I*((N : ℚ)/(D : ℚ) : ℂ))‖ ≤ 1/(2 : ℝ)^h := by
  have hc := binary_raw_phase_source_cost (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits h
    (by simpa only [binary_lsb_value_bits] using hD)
    (by simpa only [binary_lsb_value_bits,record_decode] using hscale)
    (by simpa only [binary_lsb_value_bits] using hp)
  simpa only [binary_lsb_value_bits,record_decode,Nat.size_eq_bits_len,
    rawGeneratedPhaseMachineRun] using hc

/-- The original schedule itself satisfies every generic phase guard.
No accuracy/scale/width promise is added to the original inputs. -/
theorem raw_lchs_phase_source_cost : RawLCHSPhaseCostContract := by
  intro A Ω T E Z
  dsimp only
  generalize hr : (computedRawSchedule A Ω T E Z).value = r
  let θ := rationalCoefficientFrequency A.value Ω.value T.value E.value*T.value
  let h := rationalPrecisionBits (16*(rationalFamilyRadius A.value Ω.value)^2/E.value)
  have hsem := raw_generated_schedule_semantics A Ω T E Z
  dsimp only at hsem
  rw [hr] at hsem
  obtain ⟨hvalid,_,_,_,_,_,_,harg,hs,hp,_⟩ := hsem
  change ∀ x ∈ r.fractions, x.Valid at hvalid
  change r.phaseArgument.value = θ at harg
  change r.phaseScale = rationalCoefficientPhaseScale A.value Ω.value T.value E.value at hs
  change r.phasePrecision = rationalCoefficientPhasePrecision A.value Ω.value T.value E.value at hp
  have hd : 0 < r.phaseArgument.den :=
    hvalid r.phaseArgument (by simp [RawGeneratedSchedule.fractions])
  have hD : 0 < r.phaseArgument.den.natAbs := Int.natAbs_pos.mpr hd.ne'
  have hDq : (r.phaseArgument.den.natAbs : ℚ) = (r.phaseArgument.den : ℚ) := by
    have hh := congrArg (fun z : ℤ => (z : ℚ))
      (show (r.phaseArgument.den.natAbs : ℤ) = r.phaseArgument.den by
        rw [Int.natCast_natAbs,abs_of_pos hd])
    simpa only [Int.cast_natCast] using hh
  have harg' : (r.phaseArgument.num : ℚ)/(r.phaseArgument.den.natAbs : ℚ) = θ := by
    rw [hDq]; exact harg
  have hscale : |(r.phaseArgument.num : ℚ)/(r.phaseArgument.den.natAbs : ℚ)| ≤
      (2 : ℚ)^r.phaseScale/2 := by
    rw [harg',hs]
    have hh := rational_precision_bits_bound (2*|θ|)
    change |θ| ≤ (2 : ℚ)^(rationalPrecisionBits (2*|θ|))/2
    linarith
  have hshape : r.phasePrecision = 2*r.phaseScale+2+h := by
    rw [hp,hs]
    rfl
  have hc := raw_phase_source_cost_all_int r.phaseArgument.num r.phaseArgument.den.natAbs
    r.phasePrecision r.phaseScale h hD hscale hshape
  dsimp only at hc
  have hargC : ((r.phaseArgument.num : ℚ) : ℂ)/((r.phaseArgument.den.natAbs : ℚ) : ℂ) =
      (θ : ℂ) := by
    simpa only [Rat.cast_div] using congrArg (fun q : ℚ => (q : ℂ)) harg'
  rw [hargC] at hc
  unfold rawGeneratedPhaseMachineRun at hc
  exact hc

/-- G85: the generic real raw backend and its original LCHS instantiation. -/
theorem binary_raw_phase_source_cost_complete : RawPhaseSourceCostPackage :=
  ⟨binary_raw_phase_source_cost,raw_lchs_phase_source_cost⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
