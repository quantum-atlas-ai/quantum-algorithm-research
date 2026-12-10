module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.NativeWord
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PaidRotation

/-!

Instantiate the preparation compiler used by the flattened detector
word with the counted exact rational search.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PaidNativeWord

open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.FixedGateSynthesis
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (ctEval)
open scoped Matrix.Norms.L2Operator

/-- The actual emission uses the returned Clifford–T word at each
    nontrivial preparation instruction. -/
def emit (S : ScalarPhaseSynthesizer) (b n L p depth : ℕ) (x y : ℚ) :
    List (NativeWord.Gate (LCUWalk.seedWidth n L)) :=
  NativeWord.emit (transportSynth S) (PaidRotation.toRotationWords p depth) b n L p x y

/-- A uniform depth profile connects the same classical compiler to
    the total emitted word and to its query extraction. -/
theorem paid_circuit_counts :
    ∃ C : ℕ, ∀ p depth, C*(p+1)^4 ≤ depth →
      (∀ q rev, 0 ≤ q → q ≤ 1 →
        ‖RotationNative.matrix q rev-ctEval (PaidRotation.toRotationWords p depth q rev)‖ ≤
          3*(1/(2 : ℝ)^p)) ∧
      ∀ (S : ScalarPhaseSynthesizer) b n L (x y : ℚ), |(x : ℝ)|+|(y : ℝ)| ≤ 3 →
        let w := LCUWalk.seedWidth n L
        let clock := ((ClockNative.segments S b p).map (fun a => a.word.length)).sum
        let units := 2*depth+12
        let word := emit S b n L p depth x y
        let q := word.filterMap NativeWord.Gate.query
        q.length = 4*(2^b-1) ∧
        NativeWord.basicGateCount word + q.length = word.length ∧
        2*word.length ≤ w*(w+1)*(2*w+max 1 units)+10+
          2*(clock+NativeWord.reflectionBudget w L units*(2^b-1)) := by
  obtain ⟨C,hC⟩ := PaidRotation.uniform_paid_words
  refine ⟨C,fun p depth hd => ⟨fun q v h₀ h₁ => (hC p depth hd q v h₀ h₁).2,?_⟩⟩
  intro S b n L x y hs
  let r := PaidRotation.toRotationWords p depth
  have ⟨hq,hg⟩ := NativeWord.emit_paid_counts (transportSynth S) r b n L p x y
  have hl := NativeWord.emit_length S r b n L p _ x y hs
    (fun q v h₀ h₁ => (hC p depth hd q v h₀ h₁).1)
  dsimp only
  refine ⟨hq,?_,hl⟩
  exact congrArg (NativeWord.basicGateCount _ + ·) hq |>.trans hg

/-- Public preparation and clock profiles bound the emitted detector
    before a grid, frequency or defect oracle is chosen. -/
theorem uniform_paid_detector :
    ∃ (S : ScalarPhaseSynthesizer) (K C : ℕ),
      ∀ b n L (x y : ℚ), 0 < n → |(x : ℝ)|+|(y : ℝ)| ≤ 3 →
        let w := LCUWalk.seedWidth n L
        let p := NativeWord.precision b w L
        let d := C*(p+1)^4
        let U := 2*d+12
        let word := emit S b n L p d x y
        (∀ g ∈ word, NativeWord.Gate.fixedClock g) ∧
        (word.filterMap NativeWord.Gate.query).length = 4*(2^b-1) ∧
        NativeWord.basicGateCount word+4*(2^b-1) = word.length ∧
        2*word.length ≤ w*(w+1)*(2*w+max 1 U)+10+
          b*(b+3)*(22+K*(2*(p+1))^4)+2*NativeWord.reflectionBudget w L U*(2^b-1) ∧
        NativeWord.spaceBudget b w L ≤ b+20*w^2+12*w+11 := by
  obtain ⟨S,K,hK⟩ := ClockNative.uniform_clock_synthesis
  obtain ⟨C,hC⟩ := PaidRotation.uniform_paid_words
  refine ⟨S,K,C,?_⟩
  intro b n L x y hn hs
  dsimp only
  let w := LCUWalk.seedWidth n L
  let p := NativeWord.precision b w L
  let d := C*(p+1)^4
  let r := PaidRotation.toRotationWords p d
  have hp : 1 ≤ p := by
    unfold p NativeWord.precision ClockNative.precision
    omega
  have hr q v h₀ h₁ := (hC p d (le_refl _) q v h₀ h₁).1
  let word := emit S b n L p d x y
  have ⟨hq,hg⟩ := NativeWord.emit_paid_counts (transportSynth S) r b n L p x y
  have hl := NativeWord.emit_length S r b n L p (2*d+12) x y hs hr
  have hc := (hK b p hp).2
  change (∀ g ∈ word, NativeWord.Gate.fixedClock g) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨fun g hg => NativeWord.fixed_clock_word S r b n L p hp x y g hg,
    hq,hg,?_,NativeWord.seed_space b n L hn⟩
  let B := NativeWord.reflectionBudget w L (2*d+12)
  let clk := ((ClockNative.segments S b p).map (fun a => a.word.length)).sum
  change 2*clk ≤ b*(b+3)*(22+K*(2*(p+1))^4) at hc
  change 2*word.length ≤ w*(w+1)*(2*w+max 1 (2*d+12))+10+
    b*(b+3)*(22+K*(2*(p+1))^4)+2*B*(2^b-1)
  calc
    _ ≤ w*(w+1)*(2*w+max 1 (2*d+12))+10+2*(clk+B*(2^b-1)) := hl
    _ ≤ _ := by
      rw [Nat.mul_add 2 clk (B*(2^b-1)),Nat.mul_assoc 2 B (2^b-1)]
      omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PaidNativeWord
