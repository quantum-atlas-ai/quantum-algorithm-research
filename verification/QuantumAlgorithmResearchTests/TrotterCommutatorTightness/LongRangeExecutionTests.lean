import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeExecution
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeHamiltonianSources
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal end-to-end consumers: physical Hermitian input, original paid
positions, phase-sensitive norm, zero/empty boundaries and raw factorials. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeExecutionTests
open Matrix TrotterLongRangeResearch
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The literal original word contract has only base-source hypotheses. -/
theorem actual_family_contract
    (base : List (LocalSource V)) (k r : ℕ) (t localStrength : ℝ)
    (hlocal : 0 ≤ localStrength)
    (hsupport : ∀ z ∈ base, TensorSupported z.1 z.2)
    (hcard : ∀ z ∈ base, z.1.card ≤ 2)
    (hinc : ∀ v, (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum ≤ localStrength)
    (hskew : ∀ z ∈ base, z.2ᴴ = -z.2) (hr : 0 < r) :
    let p := 2*(k+1)
    let w := recursiveSuzukiWord (base.map Prod.snd) k t r
    w.prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      w.length = r*(2*base.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (base.map Prod.snd).sum)‖ ≤
        2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(base.map (fun z => ‖z.2‖)).sum*
          localStrength^p*|t|^(p+1)/(r : ℝ)^p :=
  local_source_suzuki_execution_coarse base k r t localStrength hlocal hsupport hcard hinc hskew hr

/-- Degree-three raw tuples retain 2^2*3!=24, not a second divided factorial. -/
theorem raw_degree_three
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ))
    (support : Fin xs.length → Finset V)
    (hH : ∀ i, TensorSupported (support i) (xs.get i))
    (hcard : ∀ i, (support i).card ≤ 2)
    (localStrength : ℝ) (hlocal : 0 ≤ localStrength)
    (hinc : ∀ v, (∑ i : Fin xs.length,
      if v ∈ support i then ‖xs.get i‖ else 0) ≤ localStrength) :
    pfCommAlphaSelf xs 3 ≤ 24*suzukiMass xs*localStrength^2 := by
  have h := raw_commutator_locality_bound xs support hH hcard localStrength hlocal hinc 2
  norm_num at h
  exact h

/-- Exactly two physical sites have a one-dimensional spectator, not an empty one. -/
theorem two_site_full_error (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖embedTwoQubit (V := Fin 2) 0 1 A-embedTwoQubit 0 1 B‖ = ‖A-B‖ :=
  embedTwoQubit_norm_error 0 1 (by decide) A B

/-- Full phase is visible: a phase-quotiented metric could not satisfy this test. -/
theorem full_phase_negative_control (u v : V) (huv : u ≠ v) :
    ‖embedTwoQubit u v (-(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))-
      embedTwoQubit u v 1‖ = 2 := by
  rw [embedTwoQubit_norm_error u v huv]
  have h : -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)-1 = (-2 : ℂ) • 1 := by
    module
  rw [h,norm_smul,norm_one,mul_one]
  norm_num

/-- Local Hermitian data, without an external global support/skew/norm premise. -/
theorem physical_pair_input (u v : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : A.IsHermitian) :
    let z := pairHamiltonianSource u v A
    TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 ∧ ‖z.2‖ = ‖A‖ :=
  pairHamiltonianSource_spec u v huv A hA

/-- Two arbitrary Hermitian pair matrices consume the original execution word.
No global skew/support/norm premises, tracelessness or nonzero strength are assumed. -/
theorem physical_pair_execution (u v : V) (huv : u ≠ v)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    let base := [pairHamiltonianSource u v A, pairHamiltonianSource u v B]
    let p := 2*(k+1)
    let w := recursiveSuzukiWord (base.map Prod.snd) k t r
    w.prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧ w.length = r*(4*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (base.map Prod.snd).sum)‖ ≤
        2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(‖A‖+‖B‖)^(p+1)*
          |t|^(p+1)/(r : ℝ)^p := by
  let zA := pairHamiltonianSource u v A
  let zB := pairHamiltonianSource u v B
  let base := [zA,zB]
  have hsa := pairHamiltonianSource_spec u v huv A hA
  have hsb := pairHamiltonianSource_spec u v huv B hB
  have hna : ‖zA.2‖ = ‖A‖ := hsa.2.2.2
  have hnb : ‖zB.2‖ = ‖B‖ := hsb.2.2.2
  have hwf : ∀ z ∈ base, TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 := by
    intro z hz
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨hsa.1,hsa.2.1,hsa.2.2.1⟩
    · exact ⟨hsb.1,hsb.2.1,hsb.2.2.1⟩
  have hi : ∀ x, (base.map (fun z => if x ∈ z.1 then ‖z.2‖ else 0)).sum ≤ ‖A‖+‖B‖ := by
    intro x
    have ha : zA.1 = {u,v} := rfl
    have hb : zB.1 = {u,v} := rfl
    simp only [base,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,hb,hna,hnb]
    split_ifs <;> nlinarith [norm_nonneg A,norm_nonneg B]
  have h := local_source_suzuki_execution_coarse base k r t (‖A‖+‖B‖) (by positivity)
    (fun z hz => (hwf z hz).1) (fun z hz => (hwf z hz).2.1) hi
    (fun z hz => (hwf z hz).2.2) hr
  change _ ∧ _ ∧ _
  refine ⟨h.1,?_,?_⟩
  · simpa only [base,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceMul] using! h.2.1
  · have hm : (base.map (fun z => ‖z.2‖)).sum = ‖A‖+‖B‖ := by
      simp only [base,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hna,hnb,add_zero]
    have he := h.2.2
    rw [hm] at he
    convert he using 1
    ring

/-- Empty source families consume the same execution theorem at every real time. -/
theorem empty_source_exact (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    let w := recursiveSuzukiWord ([] : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) k t r
    w.length = 0 ∧ ‖w.prod-NormedSpace.exp (t • (0 : Matrix (V → Fin 2) (V → Fin 2) ℂ))‖ = 0 := by
  have h := local_source_suzuki_execution_coarse ([] : List (LocalSource V)) k r t 0
    (by norm_num) (by simp) (by simp) (by intro v; simp) (by simp) hr
  refine ⟨?_,le_antisymm ?_ (norm_nonneg _)⟩
  · simpa using! h.2.1
  · simpa using! h.2.2

/-- Two identical Hermitian sources and a zero source still pay three positions. -/
theorem duplicate_and_zero_positions (w : V) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    let base := [onsiteHamiltonianSource w A, onsiteHamiltonianSource w A,
      onsiteHamiltonianSource w (0 : Matrix (Fin 2) (Fin 2) ℂ)]
    (recursiveSuzukiWord (base.map Prod.snd) k t r).length = r*(6*5^k) := by
  let zA := onsiteHamiltonianSource w A
  let z0 := onsiteHamiltonianSource w (0 : Matrix (Fin 2) (Fin 2) ℂ)
  let base := [zA,zA,z0]
  have hzero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    change (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 0
    simp
  have hsa := onsiteHamiltonianSource_spec w A hA
  have hsz := onsiteHamiltonianSource_spec w (0 : Matrix (Fin 2) (Fin 2) ℂ) hzero
  have hwf : ∀ z ∈ base, TensorSupported z.1 z.2 ∧ z.1.card ≤ 2 ∧ z.2ᴴ = -z.2 := by
    intro z hz
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hsa.1,hsa.2.1,hsa.2.2.1⟩
    · exact ⟨hsa.1,hsa.2.1,hsa.2.2.1⟩
    · exact ⟨hsz.1,hsz.2.1,hsz.2.2.1⟩
  have hi : ∀ v, (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum ≤ 2*‖A‖ := by
    intro v
    have ha : zA.1 = {w} := rfl
    have hz : z0.1 = {w} := rfl
    have hna : ‖zA.2‖ = ‖A‖ := hsa.2.2.2
    have hnz : ‖z0.2‖ = 0 := by simpa using! hsz.2.2.2
    simp only [base,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ha,hz,hna,hnz,Finset.mem_singleton]
    split_ifs <;> nlinarith [norm_nonneg A]
  have h := local_source_suzuki_execution_coarse base k r t (2*‖A‖) (by positivity)
    (fun z hz => (hwf z hz).1) (fun z hz => (hwf z hz).2.1) hi
    (fun z hz => (hwf z hz).2.2) hr
  change (recursiveSuzukiWord (base.map Prod.snd) k t r).length = r*(6*5^k)
  simpa only [base,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceMul] using! h.2.1

#print axioms actual_family_contract
#print axioms raw_degree_three
#print axioms two_site_full_error
#print axioms full_phase_negative_control
#print axioms physical_pair_input
#print axioms physical_pair_execution
#print axioms empty_source_exact
#print axioms duplicate_and_zero_positions
end TrotterLongRangeExecutionTests
