import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackGeneratedPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTaylorRecord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhase
set_option backward.isDefEq.respectTransparency false
/-! Paid physical composition from raw numerator/denominator and binary
precision/count to the actual integer phase result. No record is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

private theorem signed_decode (z : ℤ) : binarySignedValue (decide (z<0)) z.natAbs.bits = z := by
  by_cases hz : z < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_nonneg (le_of_not_gt hz)]
private theorem tape_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := signed_decode z
private theorem record_den_pos (N : ℤ) (D p : ℕ) (hD : 0 < D) :
    0 < (integerTaylorRecord N D p).den := by
  cases p with
  | zero => exact Nat.zero_lt_one
  | succ p => exact integer_horner_den_pos N D 1 p hD (by decide)

private def middle (nn : Bool) (ns ds ps ks : List Bool) (z : IntegerHornerRecord) :
    Fin 33 → List Bool :=
  ![nn::ns,ds,ps,ks,[],[],[],[],decide (z.re<0)::z.re.natAbs.bits,
    decide (z.im<0)::z.im.natAbs.bits,z.den.bits,
    [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private theorem frame_taylor (v : Fin 26 → List Bool) (f : Fin 33 → List Bool) :
    framedTapes generatedPhaseTaylorPorts v f = ![v 0,v 1,v 2,f 3,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,f 27,f 28,f 29,f 30,f 31,f 32] := by
  funext i; fin_cases i
  · exact framed_at generatedPhaseTaylorPorts v f 0
  · exact framed_at generatedPhaseTaylorPorts v f 1
  · exact framed_at generatedPhaseTaylorPorts v f 2
  · apply framed_off; decide
  · exact framed_at generatedPhaseTaylorPorts v f 3
  · exact framed_at generatedPhaseTaylorPorts v f 4
  · exact framed_at generatedPhaseTaylorPorts v f 5
  · exact framed_at generatedPhaseTaylorPorts v f 6
  · exact framed_at generatedPhaseTaylorPorts v f 7
  · exact framed_at generatedPhaseTaylorPorts v f 8
  · exact framed_at generatedPhaseTaylorPorts v f 9
  · exact framed_at generatedPhaseTaylorPorts v f 10
  · exact framed_at generatedPhaseTaylorPorts v f 11
  · exact framed_at generatedPhaseTaylorPorts v f 12
  · exact framed_at generatedPhaseTaylorPorts v f 13
  · exact framed_at generatedPhaseTaylorPorts v f 14
  · exact framed_at generatedPhaseTaylorPorts v f 15
  · exact framed_at generatedPhaseTaylorPorts v f 16
  · exact framed_at generatedPhaseTaylorPorts v f 17
  · exact framed_at generatedPhaseTaylorPorts v f 18
  · exact framed_at generatedPhaseTaylorPorts v f 19
  · exact framed_at generatedPhaseTaylorPorts v f 20
  · exact framed_at generatedPhaseTaylorPorts v f 21
  · exact framed_at generatedPhaseTaylorPorts v f 22
  · exact framed_at generatedPhaseTaylorPorts v f 23
  · exact framed_at generatedPhaseTaylorPorts v f 24
  · exact framed_at generatedPhaseTaylorPorts v f 25
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide

private theorem frame_round (v : Fin 31 → List Bool) (f : Fin 33 → List Bool) :
    framedTapes generatedPhaseRoundPorts v f = ![f 0,f 1,v 3,v 4,v 5,v 6,v 7,v 8,v 0,v 1,v 2,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at generatedPhaseRoundPorts v f 3
  · exact framed_at generatedPhaseRoundPorts v f 4
  · exact framed_at generatedPhaseRoundPorts v f 5
  · exact framed_at generatedPhaseRoundPorts v f 6
  · exact framed_at generatedPhaseRoundPorts v f 7
  · exact framed_at generatedPhaseRoundPorts v f 8
  · exact framed_at generatedPhaseRoundPorts v f 0
  · exact framed_at generatedPhaseRoundPorts v f 1
  · exact framed_at generatedPhaseRoundPorts v f 2
  · exact framed_at generatedPhaseRoundPorts v f 9
  · exact framed_at generatedPhaseRoundPorts v f 10
  · exact framed_at generatedPhaseRoundPorts v f 11
  · exact framed_at generatedPhaseRoundPorts v f 12
  · exact framed_at generatedPhaseRoundPorts v f 13
  · exact framed_at generatedPhaseRoundPorts v f 14
  · exact framed_at generatedPhaseRoundPorts v f 15
  · exact framed_at generatedPhaseRoundPorts v f 16
  · exact framed_at generatedPhaseRoundPorts v f 17
  · exact framed_at generatedPhaseRoundPorts v f 18
  · exact framed_at generatedPhaseRoundPorts v f 19
  · exact framed_at generatedPhaseRoundPorts v f 20
  · exact framed_at generatedPhaseRoundPorts v f 21
  · exact framed_at generatedPhaseRoundPorts v f 22
  · exact framed_at generatedPhaseRoundPorts v f 23
  · exact framed_at generatedPhaseRoundPorts v f 24
  · exact framed_at generatedPhaseRoundPorts v f 25
  · exact framed_at generatedPhaseRoundPorts v f 26
  · exact framed_at generatedPhaseRoundPorts v f 27
  · exact framed_at generatedPhaseRoundPorts v f 28
  · exact framed_at generatedPhaseRoundPorts v f 29
  · exact framed_at generatedPhaseRoundPorts v f 30

private theorem snoc_vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 : List Bool) :
    Fin.snoc (![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32] : Fin 33 → List Bool) [] = ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,[]] := by
  funext i; fin_cases i <;> rfl

private theorem combined (nn : Bool) (ns ds ps ks : List Bool) (hD : 0 < binaryLSBValue ds) :
    let z := generatedPhaseRecord nn ns ds ps
    let y := generatedPhaseValue nn ns ds ps ks
    let fuel := binaryGeneratedPhaseBudget nn ns ds ps ks
    let input := binaryGeneratedPhaseInput nn ns ds ps ks
    let final := binaryGeneratedPhaseOutput nn ns ds ps ks z y
    bitStackRun binaryGeneratedPhaseProgram fuel input = final ∧
    binaryGeneratedPhaseProgram final.pc = .halt ∧
    (∀ extra, bitStackRun binaryGeneratedPhaseProgram (fuel+extra) input = final) ∧
    (∀ j, (bitStackRun binaryGeneratedPhaseProgram j input).tapes 33 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryGeneratedPhaseProgram j input) ≤
      bitStackStoredBits input+j) := by
  dsimp only
  let z := generatedPhaseRecord nn ns ds ps
  let y := generatedPhaseValue nn ns ds ps ks
  let f := generatedPhaseFrame nn ns ds ps ks
  let m := binaryTaylorRecordBudget nn ns ds ps
  let n := binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
    z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks
  let xL : BitStackConfig 1033 26 := ⟨0,fun i => f (generatedPhaseTaylorPorts i)⟩
  have hLI : xL = binaryTaylorRecordInput nn ns ds ps := by
    unfold xL f generatedPhaseFrame binaryTaylorRecordInput
    congr 1
    funext i; fin_cases i <;> rfl
  have hL : bitStackRun binaryTaylorRecordProgram m xL = binaryTaylorRecordOutput nn ns ds ps z := by
    rw [hLI]
    exact (binary_stack_taylor_record_execution nn ns ds ps).1
  let mid := framedTapes generatedPhaseTaylorPorts
    (bitStackRun binaryTaylorRecordProgram m xL).tapes f
  have hM : mid = middle nn ns ds ps ks z := by
    dsimp only [mid]
    rw [hL,frame_taylor]
    rfl
  let xR : BitStackConfig 1876 31 := ⟨0,fun i => mid (generatedPhaseRoundPorts i)⟩
  have hRI : xR = binaryRecordPhaseInput (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks := by
    dsimp only [xR]
    rw [hM]
    congr 1
    funext i; fin_cases i <;> rfl
  have hz : 0 < binaryLSBValue z.den.bits := by
    rw [binary_lsb_value_bits]
    exact record_den_pos (binarySignedValue nn ns) (binaryLSBValue ds) (binaryLSBValue ps) hD
  have h78 := binary_stack_record_phase_execution.1 (decide (z.re<0)) (decide (z.im<0))
    z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks hz
  dsimp only at h78
  have hy : integerDyadicSquares (2^(binaryLSBValue ps))
      (recordPhaseSeed (decide (z.re<0)) (decide (z.im<0))
        z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps) (binaryLSBValue ks) = y := by
    simp only [recordPhaseSeed,signed_decode,binary_lsb_value_bits]
    rfl
  rw [hy] at h78
  have hR : bitStackRun binaryRecordPhaseProgram n xR =
      binaryRecordPhaseOutput (decide (z.re<0)) (decide (z.im<0))
        z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks y := by
    rw [hRI]
    exact h78.1
  have hs := sequential_execution 1033 1876 26 31 33 binaryTaylorRecordProgram
    binaryRecordPhaseProgram generatedPhaseTaylorPorts generatedPhaseRoundPorts 0 0 f m n
    (by change binaryTaylorRecordProgram (bitStackRun binaryTaylorRecordProgram m xL).pc = .halt
        rw [hL]; rfl)
    (by change binaryRecordPhaseProgram (bitStackRun binaryRecordPhaseProgram n xR).pc = .halt
        rw [hR]; rfl)
  dsimp only at hs
  let final : BitStackConfig 2909 34 :=
    ⟨Fin.natAdd 1033 (bitStackRun binaryRecordPhaseProgram n xR).pc,
      Fin.snoc (framedTapes generatedPhaseRoundPorts
        (bitStackRun binaryRecordPhaseProgram n xR).tapes mid) []⟩
  have hf : final = binaryGeneratedPhaseOutput nn ns ds ps ks z y := by
    dsimp only [final]
    rw [hR,hM,frame_round,snoc_vec]
    rfl
  change bitStackRun binaryGeneratedPhaseProgram (m+1+n) (binaryGeneratedPhaseInput nn ns ds ps ks) = final ∧
    binaryGeneratedPhaseProgram final.pc = .halt ∧
    (∀ extra, bitStackRun binaryGeneratedPhaseProgram (m+1+n+extra)
      (binaryGeneratedPhaseInput nn ns ds ps ks) = final) ∧
    (∀ j, (bitStackRun binaryGeneratedPhaseProgram j (binaryGeneratedPhaseInput nn ns ds ps ks)).tapes 33 = []) ∧
    (∀ j, j ≤ m+1+n → bitStackStoredBits
      (bitStackRun binaryGeneratedPhaseProgram j (binaryGeneratedPhaseInput nn ns ds ps ks)) ≤
      bitStackStoredBits (binaryGeneratedPhaseInput nn ns ds ps ks)+j) at hs
  rw [hf] at hs
  exact hs

/-- Complete real composition; every Taylor record is produced by the first
program and passed through fixed ports into actual rounding and squaring. -/
theorem binary_stack_generated_phase_execution : BinaryGeneratedPhaseContract := by
  intro nn ns ds ps ks hD
  dsimp only
  have h := combined nn ns ds ps ks hD
  dsimp only at h
  refine ⟨h.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,(by rw [h.1]; exact h.2.1),h.2.2.1,h.2.2.2.1,?_⟩
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]
    exact Prod.ext (tape_decode _) (tape_decode _)
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · intro i h0 h1 h2 h3 h5 h6 h8 h9 h10
    rw [h.1]
    fin_cases i <;> simp_all [binaryGeneratedPhaseOutput]
  · intro j hj
    have hs := h.2.2.2.2 j hj
    have hi : bitStackStoredBits (binaryGeneratedPhaseInput nn ns ds ps ks) =
        ns.length+ds.length+ps.length+ks.length+1 := by
      simp [bitStackStoredBits,binaryGeneratedPhaseInput,seqInput,generatedPhaseFrame,
        Fin.sum_univ_succ]
      omega
    rw [hi] at hs
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
