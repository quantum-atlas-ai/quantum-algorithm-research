import QuantumAlgorithmResearch.CouplingWarmStart.CoherentWarmCertificate
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.CouplingWarmStartCoherentWarmCertificateRegression
private abbrev graph : SimpleGraph (Fin 1) := ⊥
private def encoding : Fin 2 ≃ HCConfig graph where
  toFun i := ⟨fun _ => boolEquivFin2.symm i, by simp [hcLegal]⟩
  invFun x := boolEquivFin2 (x.val 0)
  left_inv i := by simp
  right_inv x := by
    apply Subtype.ext
    funext v
    fin_cases v
    simp
private theorem partition_value : hcPartition graph (1/4) = 5/4 := by
  change (∑ x : HCConfig graph, hcRawWeight (1/4) x.val) = _
  rw [← encoding.sum_comp]
  norm_num [encoding,hcRawWeight,Fin.sum_univ_two,Fin.prod_univ_one]
theorem literal_gibbs_zero : hcGibbsCode graph encoding (1/4) 0 = 4/5 := by
  change hcRawWeight (1/4) _ / hcPartition graph (1/4) = _
  rw [partition_value]
  norm_num [encoding,hcRawWeight,Fin.prod_univ_one]
theorem literal_gibbs_one : hcGibbsCode graph encoding (1/4) 1 = 1/5 := by
  change hcRawWeight (1/4) _ / hcPartition graph (1/4) = _
  rw [partition_value]
  norm_num [encoding,hcRawWeight,Fin.prod_univ_one]
noncomputable def imaginaryUnitary : Operator 2 :=
  !![3/5,4*Complex.I/5; 4*Complex.I/5,3/5]
theorem imaginary_unitary : imaginaryUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [imaginaryUnitary,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]
theorem imaginary_gibbs_rotation :
    imaginaryUnitary * stationaryDiagonal (hcGibbsCode graph encoding (1/4)) *
      imaginaryUnitaryᴴ = !![52/125,-36*Complex.I/125;36*Complex.I/125,73/125] := by
  have hD : stationaryDiagonal (hcGibbsCode graph encoding (1/4)) =
      (!![4/5,0;0,1/5] : Operator 2) := by
    have hw : hcGibbsCode graph encoding (1/4) = (![4/5,1/5] : Fin 2 → ℝ) := by
      funext i
      fin_cases i
      · exact literal_gibbs_zero
      · exact literal_gibbs_one
    rw [show stationaryDiagonal (hcGibbsCode graph encoding (1/4)) =
      Matrix.diagonal (fun i => (hcGibbsCode graph encoding (1/4) i : ℂ)) from rfl,hw]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [imaginaryUnitary,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem raw_operator_certificate {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (S : Finset (Fin n)) (U : Operator N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hlocal : ∀ i j, U i j ≠ 0 → ∀ w ∉ S, (e i).val w = (e j).val w) :
    (((((max lam lam⁻¹) ^ S.card : ℝ) : ℂ) • stationaryDiagonal (hcGibbsCode G e lam)) -
      U * stationaryDiagonal (hcGibbsCode G e lam) * Uᴴ).PosSemidef :=
  hcCoherentSupport_operator_warm G e lam hlam S U hU hlocal

theorem actual_source_trace {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (hn : 0 < n) (S : Finset (Fin n)) (U : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hlocal : ∀ i j, U i j ≠ 0 → ∀ w ∉ S, (e i).val w = (e j).val w)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (htail : ∀ i j, survival (hcCoupling G e (hcFugacityProbability lam)) m i j ≤ s) :
    Matrix.traceNorm (couplingIterate (hcGibbsCode G e lam)
      (hcCoupling G e (hcFugacityProbability lam)) m
      (U * stationaryDiagonal (hcGibbsCode G e lam) * Uᴴ) -
        qsampleMatrix (hcGibbsCode G e lam)) / 2 ≤ Real.sqrt ((max lam lam⁻¹)^S.card*s) :=
  hcCoherentSupport_trace_bound G e lam hlam hn S U hU hlocal m s hs htail

theorem rational_factor_values : hcCoherentWarmFactor 1 4 1=4 ∧
    hcCoherentWarmFactor 4 1 1=4 ∧ hcCoherentWarmFactor 1 1 7=1 ∧
    hcCoherentWarmFactor 1 4 0=1 := by
  norm_num [hcCoherentWarmFactor]

theorem imaginary_actual_warm :
    ((4 : ℂ) • stationaryDiagonal (hcGibbsCode graph encoding (1/4)) -
      imaginaryUnitary * stationaryDiagonal (hcGibbsCode graph encoding (1/4)) *
        imaginaryUnitaryᴴ).PosSemidef := by
  have he := hcCoherentSupport_operator_warm graph encoding (1/4) (by norm_num)
    Finset.univ imaginaryUnitary imaginary_unitary (by simp)
  norm_num at he
  exact he

theorem empty_support_identity {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) :
    ((1 : ℂ) • stationaryDiagonal (hcGibbsCode G e lam) -
      (1 : Operator N) * stationaryDiagonal (hcGibbsCode G e lam) * (1 : Operator N)ᴴ).PosSemidef := by
  simpa using hcCoherentSupport_operator_warm G e lam hlam ∅ 1 (by simp)
    (by
      intro i j hij w _
      by_cases he : i=j
      · subst j; rfl
      · exact False.elim (hij (by simp [he])))

theorem unit_fugacity_full_support {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (U : Operator N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (stationaryDiagonal (hcGibbsCode G e 1) - U * stationaryDiagonal (hcGibbsCode G e 1) * Uᴴ).PosSemidef := by
  simpa using hcCoherentSupport_operator_warm G e 1 (by norm_num) Finset.univ U hU (by simp)

theorem repeated_target_single_support :
    ((4 : ℂ) • stationaryDiagonal (hcGibbsCode graph encoding (1/4)) -
      (imaginaryUnitary * imaginaryUnitary) * stationaryDiagonal (hcGibbsCode graph encoding (1/4)) *
        (imaginaryUnitary * imaginaryUnitary)ᴴ).PosSemidef := by
  have hS : ([0,0] : List (Fin 1)).toFinset = Finset.univ := by decide
  have he := hcCoherentSupport_operator_warm graph encoding (1/4) (by norm_num)
    ([0,0] : List (Fin 1)).toFinset (imaginaryUnitary * imaginaryUnitary)
      (mul_mem imaginary_unitary imaginary_unitary) (by rw [hS]; simp)
  norm_num [hS] at he
  simpa only [Matrix.conjTranspose_mul] using he

theorem imaginary_one_actual_step :
    Matrix.traceNorm (couplingIterate (hcGibbsCode graph encoding (1/4))
      (hcCoupling graph encoding (hcFugacityProbability (1/4))) 1
      (imaginaryUnitary * stationaryDiagonal (hcGibbsCode graph encoding (1/4)) * imaginaryUnitaryᴴ) -
        qsampleMatrix (hcGibbsCode graph encoding (1/4))) / 2 ≤ 0 := by
  have he := hcCoherentRationalSupport_trace_bound graph encoding 1 4 (by decide) (by decide)
    (by decide) Finset.univ imaginaryUnitary imaginary_unitary (by simp) 1 0 (by norm_num)
    (by
      intro i j
      simpa using hc_survival_power graph encoding 0 (by simp)
        (hcFugacityProbability (1/4)) (by norm_num [hcFugacityProbability])
        (by norm_num [hcFugacityProbability]) (by decide) 1 i j)
  simpa using he

theorem imaginary_needs_nonempty_support :
    ¬ (∀ i j, imaginaryUnitary i j ≠ 0 → ∀ w ∉ (∅ : Finset (Fin 1)),
      (encoding i).val w = (encoding j).val w) := by
  intro hh
  have hf := hh 0 1 (by norm_num [imaginaryUnitary]) 0 (by simp)
  simp [encoding] at hf

end QuantumAlgorithmResearchTests.CouplingWarmStartCoherentWarmCertificateRegression
