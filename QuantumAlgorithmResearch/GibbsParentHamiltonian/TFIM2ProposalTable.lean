module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2OddSector

@[expose] public section

/-! # Complete actual TFIM proposal table in one phase convention

The normalized basis is the existing `tfim2FullBasis`. Its even columns
are identified using their proved orthogonality, their norms, and their
positive phases. The resulting six-proposal table therefore describes
the actual `U^H P U`, without a freely chosen rotation or proposal family.
The physical parameter region for this table is `J > 0`, `h > 0`.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm

noncomputable def tfim2FullRadius (J h : ℝ) : ℝ := Real.sqrt (J ^ 2 + 4 * h ^ 2)
noncomputable def tfim2FullT (J h : ℝ) : ℝ := J / tfim2FullRadius J h
noncomputable def tfim2FullU (J h : ℝ) : ℝ := 2 * h / tfim2FullRadius J h
noncomputable def tfim2FullX (J h β : ℝ) : ℝ := β * tfim2FullRadius J h
def tfim2FullY (J β : ℝ) : ℝ := β * J

noncomputable def tfim2BasisS (J h : ℝ) : ℝ := J / Real.sqrt (tfim2FullNormSq J h 0)
noncomputable def tfim2BasisC (J h : ℝ) : ℝ :=
  (tfim2FullRadius J h + 2 * h) / Real.sqrt (tfim2FullNormSq J h 0)
noncomputable def tfim2BasisAltC (J h : ℝ) : ℝ := J / Real.sqrt (tfim2FullNormSq J h 3)
noncomputable def tfim2BasisAltS (J h : ℝ) : ℝ :=
  (tfim2FullRadius J h - 2 * h) / Real.sqrt (tfim2FullNormSq J h 3)
noncomputable def tfim2BasisP (J h : ℝ) : ℝ :=
  (tfim2BasisC J h + tfim2BasisS J h) / Real.sqrt 2
noncomputable def tfim2BasisQ (J h : ℝ) : ℝ :=
  (tfim2BasisC J h - tfim2BasisS J h) / Real.sqrt 2

theorem tfim2FullRadius_sq (J h : ℝ) :
    tfim2FullRadius J h ^ 2 = J ^ 2 + 4 * h ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem tfim2FullRadius_pos (J h : ℝ) (hJ : 0 < J) : 0 < tfim2FullRadius J h := by
  apply Real.sqrt_pos.2
  nlinarith [sq_pos_of_ne_zero (ne_of_gt hJ), sq_nonneg h]

theorem tfim2FullRadius_gt_two_h (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    2 * h < tfim2FullRadius J h := by
  have hR := tfim2FullRadius_sq J h
  have hRp := tfim2FullRadius_pos J h hJ
  nlinarith [sq_pos_of_ne_zero (ne_of_gt hJ)]

theorem tfim2FullRadius_gt_J (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    J < tfim2FullRadius J h := by
  have hR := tfim2FullRadius_sq J h
  have hRp := tfim2FullRadius_pos J h hJ
  nlinarith [sq_pos_of_ne_zero (ne_of_gt hh)]

theorem tfim2BasisS_pos (J h : ℝ) (hJ : 0 < J) : 0 < tfim2BasisS J h :=
  div_pos hJ (Real.sqrt_pos.2 (tfim2FullNormSq_pos J h (ne_of_gt hJ) 0))

theorem tfim2BasisC_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2BasisC J h :=
  div_pos (add_pos (tfim2FullRadius_pos J h hJ) (by positivity))
    (Real.sqrt_pos.2 (tfim2FullNormSq_pos J h (ne_of_gt hJ) 0))

theorem tfim2BasisAltC_pos (J h : ℝ) (hJ : 0 < J) : 0 < tfim2BasisAltC J h :=
  div_pos hJ (Real.sqrt_pos.2 (tfim2FullNormSq_pos J h (ne_of_gt hJ) 3))

theorem tfim2BasisAltS_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2BasisAltS J h :=
  div_pos (sub_pos.mpr (tfim2FullRadius_gt_two_h J h hJ hh))
    (Real.sqrt_pos.2 (tfim2FullNormSq_pos J h (ne_of_gt hJ) 3))

/-- The literal normalized basis before identifying its two even columns. -/
noncomputable def tfim2BasisRaw (J h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![tfim2BasisS J h, 0, 0, tfim2BasisAltC J h;
    0, 1 / Real.sqrt 2, 1 / Real.sqrt 2, 0;
    0, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 0;
    -tfim2BasisC J h, 0, 0, tfim2BasisAltS J h]

theorem tfim2FullBasisReal_eq_raw (J h : ℝ) :
    tfim2FullBasisReal J h = tfim2BasisRaw J h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2FullBasisReal_apply, tfim2BasisRaw, tfim2BasisS, tfim2BasisC,
      tfim2BasisAltC, tfim2BasisAltS, tfim2FullRadius, tfim2FullNormSq,
      tfim2V, tfim2v0, tfim2v1, tfim2w0, tfim2w1] <;> ring

theorem tfim2BasisS_sq_add_C_sq (J h : ℝ) (hJ : J ≠ 0) :
    tfim2BasisS J h ^ 2 + tfim2BasisC J h ^ 2 = 1 := by
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0)
    (tfim2FullBasisReal_transpose_mul J h hJ)
  rw [tfim2FullBasisReal_eq_raw] at he
  simpa [tfim2BasisRaw, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, pow_two] using he

theorem tfim2BasisAltC_sq_add_AltS_sq (J h : ℝ) (hJ : J ≠ 0) :
    tfim2BasisAltC J h ^ 2 + tfim2BasisAltS J h ^ 2 = 1 := by
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 3)
    (tfim2FullBasisReal_transpose_mul J h hJ)
  rw [tfim2FullBasisReal_eq_raw] at he
  simpa [tfim2BasisRaw, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, pow_two] using he

theorem tfim2Basis_even_columns_orthogonal (J h : ℝ) (hJ : J ≠ 0) :
    tfim2BasisS J h * tfim2BasisAltC J h -
      tfim2BasisC J h * tfim2BasisAltS J h = 0 := by
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3)
    (tfim2FullBasisReal_transpose_mul J h hJ)
  rw [tfim2FullBasisReal_eq_raw] at he
  simpa [tfim2BasisRaw, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, sub_eq_add_neg] using he

private theorem positive_complement_unique (s c k l : ℝ)
    (hs : 0 < s) (hc : 0 < c) (hk : 0 < k) (hl : 0 < l)
    (hn0 : s ^ 2 + c ^ 2 = 1) (hn3 : k ^ 2 + l ^ 2 = 1)
    (ho : s * k - c * l = 0) : k = c ∧ l = s := by
  have hk2 : k ^ 2 = c ^ 2 := by
    calc
      k ^ 2 = k ^ 2 * (s ^ 2 + c ^ 2) := by rw [hn0, mul_one]
      _ = c ^ 2 * (k ^ 2 + l ^ 2) + (s * k - c * l) * (s * k + c * l) := by ring
      _ = c ^ 2 := by rw [hn3, ho]; ring
  have hl2 : l ^ 2 = s ^ 2 := by nlinarith [hn0, hn3, hk2]
  have hkp : (k - c) * (k + c) = 0 := by nlinarith [hk2]
  have hlp : (l - s) * (l + s) = 0 := by nlinarith [hl2]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hkp).resolve_right (ne_of_gt (add_pos hk hc))),
    sub_eq_zero.mp ((mul_eq_zero.mp hlp).resolve_right (ne_of_gt (add_pos hl hs)))⟩

/-- The positive phases of the existing columns fix the otherwise ambiguous signs. -/
theorem tfim2Basis_even_phase (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2BasisAltC J h = tfim2BasisC J h ∧ tfim2BasisAltS J h = tfim2BasisS J h :=
  positive_complement_unique _ _ _ _ (tfim2BasisS_pos J h hJ)
    (tfim2BasisC_pos J h hJ hh) (tfim2BasisAltC_pos J h hJ)
    (tfim2BasisAltS_pos J h hJ hh)
    (tfim2BasisS_sq_add_C_sq J h (ne_of_gt hJ))
    (tfim2BasisAltC_sq_add_AltS_sq J h (ne_of_gt hJ))
    (tfim2Basis_even_columns_orthogonal J h (ne_of_gt hJ))

/-- The fixed complete real energy basis in the common sine/cosine coordinates. -/
noncomputable def tfim2BasisSC (s c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s, 0, 0, c; 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2, 0;
    0, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 0; -c, 0, 0, s]

theorem tfim2FullBasisReal_eq_SC (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2FullBasisReal J h = tfim2BasisSC (tfim2BasisS J h) (tfim2BasisC J h) := by
  rw [tfim2FullBasisReal_eq_raw]
  unfold tfim2BasisRaw
  rw [(tfim2Basis_even_phase J h hJ hh).1, (tfim2Basis_even_phase J h hJ hh).2]
  rfl

theorem tfim2FullBasis_eq_SC (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2FullBasis J h =
      (tfim2BasisSC (tfim2BasisS J h) (tfim2BasisC J h)).map Complex.ofReal := by
  rw [tfim2FullBasis, tfim2FullBasisReal_eq_SC J h hJ hh]

theorem tfim2Basis_eigen_left (J h : ℝ) :
    (tfim2FullRadius J h + 2 * h) * tfim2BasisS J h = J * tfim2BasisC J h := by
  unfold tfim2BasisS tfim2BasisC
  ring

theorem tfim2Basis_eigen_right (J h : ℝ) :
    J * tfim2BasisS J h = (tfim2FullRadius J h - 2 * h) * tfim2BasisC J h := by
  have hr : J ^ 2 = (tfim2FullRadius J h - 2 * h) * (tfim2FullRadius J h + 2 * h) := by
    nlinarith [tfim2FullRadius_sq J h]
  unfold tfim2BasisS tfim2BasisC
  calc
    J * (J / Real.sqrt (tfim2FullNormSq J h 0)) =
        J ^ 2 / Real.sqrt (tfim2FullNormSq J h 0) := by ring
    _ = _ := by rw [hr]; ring

theorem tfim2Basis_two_mul_S_C (J h : ℝ) (hJ : 0 < J) :
    2 * tfim2BasisS J h * tfim2BasisC J h = tfim2FullT J h := by
  have hl := tfim2Basis_eigen_left J h
  have hr := tfim2Basis_eigen_right J h
  have hn := tfim2BasisS_sq_add_C_sq J h (ne_of_gt hJ)
  have he : 2 * tfim2FullRadius J h * tfim2BasisS J h * tfim2BasisC J h = J := by
    linear_combination tfim2BasisC J h * hl - tfim2BasisS J h * hr + J * hn
  unfold tfim2FullT
  apply (eq_div_iff (ne_of_gt (tfim2FullRadius_pos J h hJ))).2
  nlinarith [he]

theorem tfim2Basis_C_sq_sub_S_sq (J h : ℝ) (hJ : 0 < J) :
    tfim2BasisC J h ^ 2 - tfim2BasisS J h ^ 2 = tfim2FullU J h := by
  have hl := tfim2Basis_eigen_left J h
  have hr := tfim2Basis_eigen_right J h
  have hn := tfim2BasisS_sq_add_C_sq J h (ne_of_gt hJ)
  have he : tfim2FullRadius J h * (tfim2BasisC J h ^ 2 - tfim2BasisS J h ^ 2) = 2 * h := by
    linear_combination -tfim2BasisS J h * hl - tfim2BasisC J h * hr + (2 * h) * hn
  unfold tfim2FullU
  apply (eq_div_iff (ne_of_gt (tfim2FullRadius_pos J h hJ))).2
  nlinarith [he]

theorem tfim2OddP0_eq_basisP (J h : ℝ) : tfim2OddP0 J h = tfim2BasisP J h := by
  unfold tfim2OddP0 tfim2BasisP tfim2BasisC tfim2BasisS tfim2FullRadius
  ring

theorem tfim2OddQ0_eq_basisQ (J h : ℝ) : tfim2OddQ0 J h = tfim2BasisQ J h := by
  unfold tfim2OddQ0 tfim2BasisQ tfim2BasisC tfim2BasisS tfim2FullRadius
  ring

theorem tfim2OddP3_eq_basisP (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2OddP3 J h = tfim2BasisP J h := by
  change (tfim2BasisAltC J h + tfim2BasisAltS J h) / Real.sqrt 2 = tfim2BasisP J h
  rw [(tfim2Basis_even_phase J h hJ hh).1, (tfim2Basis_even_phase J h hJ hh).2]
  rfl

theorem tfim2OddQ3_eq_basisQ (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2OddQ3 J h = tfim2BasisQ J h := by
  change (tfim2BasisAltC J h - tfim2BasisAltS J h) / Real.sqrt 2 = tfim2BasisQ J h
  rw [(tfim2Basis_even_phase J h hJ hh).1, (tfim2Basis_even_phase J h hJ hh).2]
  rfl

theorem tfim2BasisP_sq_add_Q_sq (J h : ℝ) (hJ : 0 < J) :
    tfim2BasisP J h ^ 2 + tfim2BasisQ J h ^ 2 = 1 := by
  rw [← tfim2OddP0_eq_basisP, ← tfim2OddQ0_eq_basisQ]
  exact tfim2OddP0_sq_add_Q0_sq J h (ne_of_gt hJ)

theorem tfim2BasisP_sq_sub_Q_sq (J h : ℝ) (hJ : 0 < J) :
    tfim2BasisP J h ^ 2 - tfim2BasisQ J h ^ 2 = tfim2FullT J h := by
  unfold tfim2BasisP tfim2BasisQ
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [tfim2Basis_two_mul_S_C J h hJ]

theorem tfim2Basis_two_mul_P_Q (J h : ℝ) (hJ : 0 < J) :
    2 * tfim2BasisP J h * tfim2BasisQ J h = tfim2FullU J h := by
  unfold tfim2BasisP tfim2BasisQ
  have hs : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    2 * ((tfim2BasisC J h + tfim2BasisS J h) / Real.sqrt 2) *
        ((tfim2BasisC J h - tfim2BasisS J h) / Real.sqrt 2) =
      2 * ((tfim2BasisC J h + tfim2BasisS J h) *
        (tfim2BasisC J h - tfim2BasisS J h) / (Real.sqrt 2 * Real.sqrt 2)) := by ring
    _ = tfim2BasisC J h ^ 2 - tfim2BasisS J h ^ 2 := by rw [hs]; ring
    _ = _ := tfim2Basis_C_sq_sub_S_sq J h hJ

theorem tfim2FullT_pos (J h : ℝ) (hJ : 0 < J) : 0 < tfim2FullT J h :=
  div_pos hJ (tfim2FullRadius_pos J h hJ)

theorem tfim2FullT_lt_one (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2FullT J h < 1 := by
  unfold tfim2FullT
  apply (div_lt_iff₀ (tfim2FullRadius_pos J h hJ)).2
  simpa using tfim2FullRadius_gt_J J h hJ hh

theorem tfim2FullU_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2FullU J h :=
  div_pos (by positivity) (tfim2FullRadius_pos J h hJ)

theorem tfim2FullU_sq_add_T_sq (J h : ℝ) (hJ : 0 < J) :
    tfim2FullU J h ^ 2 + tfim2FullT J h ^ 2 = 1 := by
  unfold tfim2FullU tfim2FullT
  field_simp [ne_of_gt (tfim2FullRadius_pos J h hJ)]
  nlinarith [tfim2FullRadius_sq J h]

theorem tfim2BasisP_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2BasisP J h :=
  div_pos (add_pos (tfim2BasisC_pos J h hJ hh) (tfim2BasisS_pos J h hJ))
    (Real.sqrt_pos.2 (by norm_num))

theorem tfim2BasisQ_pos (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    0 < tfim2BasisQ J h := by
  have hp := tfim2BasisP_pos J h hJ hh
  have hu := tfim2FullU_pos J h hJ hh
  have he := tfim2Basis_two_mul_P_Q J h hJ
  by_contra hn
  have hq : tfim2BasisQ J h ≤ 0 := le_of_not_gt hn
  have hprod : 2 * tfim2BasisP J h * tfim2BasisQ J h ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hq
  linarith

theorem tfim2FullY_pos (J β : ℝ) (hJ : 0 < J) (hβ : 0 < β) : 0 < tfim2FullY J β :=
  mul_pos hβ hJ

theorem tfim2FullY_lt_X (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    tfim2FullY J β < tfim2FullX J h β :=
  mul_lt_mul_of_pos_left (tfim2FullRadius_gt_J J h hJ hh) hβ

/-- Six unnormalized local Pauli matrices in the fixed energy-coordinate phases.
The proposal order remains `X0,Y0,Z0,X1,Y1,Z1`. -/
noncomputable def tfim2ProposalTable (p q u t : ℝ) : Fin 6 → Operator 4 :=
  ![!![0, -(p : ℂ), -(q : ℂ), 0; -(p : ℂ), 0, 0, -(q : ℂ);
        -(q : ℂ), 0, 0, (p : ℂ); 0, -(q : ℂ), (p : ℂ), 0],
    !![0, -Complex.I * (q : ℂ), -Complex.I * (p : ℂ), 0;
        Complex.I * (q : ℂ), 0, 0, -Complex.I * (p : ℂ);
        Complex.I * (p : ℂ), 0, 0, Complex.I * (q : ℂ);
        0, Complex.I * (p : ℂ), -Complex.I * (q : ℂ), 0],
    !![-(u : ℂ), 0, 0, (t : ℂ); 0, 0, 1, 0; 0, 1, 0, 0; (t : ℂ), 0, 0, (u : ℂ)],
    !![0, (p : ℂ), -(q : ℂ), 0; (p : ℂ), 0, 0, (q : ℂ);
        -(q : ℂ), 0, 0, (p : ℂ); 0, (q : ℂ), (p : ℂ), 0],
    !![0, Complex.I * (q : ℂ), -Complex.I * (p : ℂ), 0;
        -Complex.I * (q : ℂ), 0, 0, Complex.I * (p : ℂ);
        Complex.I * (p : ℂ), 0, 0, Complex.I * (q : ℂ);
        0, -Complex.I * (p : ℂ), -Complex.I * (q : ℂ), 0],
    !![-(u : ℂ), 0, 0, (t : ℂ); 0, 0, -1, 0; 0, -1, 0, 0; (t : ℂ), 0, 0, (u : ℂ)]]

set_option maxHeartbeats 4000000 in
/-- Finite matrix multiplication is performed before any physical radical substitutions. -/
theorem tfim2ProposalTable_from_SC (s c : ℝ) (P : Fin 6) :
    ((tfim2BasisSC s c).map Complex.ofReal)ᴴ * tfim2FullPauli P *
        (tfim2BasisSC s c).map Complex.ofReal =
      tfim2ProposalTable ((c + s) / Real.sqrt 2) ((c - s) / Real.sqrt 2)
        (c ^ 2 - s ^ 2) (2 * s * c) P := by
  have hs : (((Real.sqrt (2 : ℝ)) : ℂ)) ^ 2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hsi : (((Real.sqrt (2 : ℝ)) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    simpa only [inv_pow, one_div] using congrArg (fun z : ℂ => z⁻¹) hs
  ext i j
  fin_cases P <;> fin_cases i <;> fin_cases j <;>
    simp [tfim2BasisSC, tfim2FullPauli, tfim2ProposalTable,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.smul_apply, Fin.sum_univ_four, tfim2X0, tfim2X1,
      tfim2A0, tfim2A1, tfim2Z0, tfim2Z1, div_eq_mul_inv] <;>
    ring_nf <;> norm_num [hsi]

/-- Complete actual proposal contract consumed by population and coherence entries. -/
theorem tfim2FullProposal_eq_table (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) (P : Fin 6) :
    tfim2FullProposal J h P =
      tfim2ProposalTable (tfim2BasisP J h) (tfim2BasisQ J h)
        (tfim2FullU J h) (tfim2FullT J h) P := by
  unfold tfim2FullProposal
  rw [tfim2FullBasis_eq_SC J h hJ hh, tfim2ProposalTable_from_SC,
    tfim2Basis_C_sq_sub_S_sq J h hJ, tfim2Basis_two_mul_S_C J h hJ]
  rfl

end QuantumAlgorithmResearch.GibbsParentHamiltonian
