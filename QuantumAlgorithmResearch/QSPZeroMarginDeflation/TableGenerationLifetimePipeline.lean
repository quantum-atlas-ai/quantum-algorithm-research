import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeStorageBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetained
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem table_generation_prepared_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    (generalFloorPreparedTableGenerationRun d p source).previous = generalFloorPreparedTableExpRun d p source := by
  dsimp only [generalFloorPreparedTableGenerationRun,generalFloorPreparedTableExpRun]
  rw [table_generation_storage_previous,table_generation_storage_previous,
    table_generation_storage_previous,table_generation_storage_previous]

theorem table_generation_output_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeTableGenerationRun d t input).previous = gramCauchyDegreeTableExpRun d t input := by
  dsimp only [gramCauchyDegreeTableGenerationRun,gramCauchyDegreeTableExpRun]
  rw [table_generation_prepared_previous]

theorem table_generation_retained_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableGenerationRetainedRun d t input).previous = tableExpRetainedRun d t input := by
  dsimp only [tableGenerationRetainedRun,tableExpRetainedRun]
  rw [table_generation_output_previous]

private theorem sequential_four_bound (p1 p2 p3 p4 f1 f2 f3 P F : ℕ)
    (h1 : p1 ≤ P) (h2 : p2 ≤ P) (h3 : p3 ≤ P) (h4 : p4 ≤ P)
    (hf1 : f1 ≤ F) (hf2 : f2 ≤ F) (hf3 : f3 ≤ F) :
    max p1 (f1+max p2 (f2+max p3 (f3+p4))) ≤ 3*F+P := by omega

private theorem generation_table_plan_bound (b k A : ℕ) (_hA : 16 ≤ A) (hb : b ≤ 32*A) (hk : k+16 ≤ A) :
    (tableGenerationStorage b k).peak ≤ 1024*2^k*A+(2:ℕ)^88*A^4 := by
  have h1 : 2*b+k+16 ≤ 128*A := by omega
  have h2 : b+k+88 ≤ 128*A := by omega
  have hn := Nat.mul_le_mul_left (8*2^k) h1
  have hp := Nat.mul_le_mul_left ((2:ℕ)^60) (Nat.pow_le_pow_left h2 4)
  apply (table_generation_storage_bound b k).trans
  nlinarith only [hn,hp]

private theorem generation_table_plan_footprint (b k A : ℕ) (hb : b ≤ 32*A) (hk : k+16 ≤ A) :
    gaussianStoredTableFootprint (tableGenerationStorage b k).previous.previous.previous.previous ≤ 128*2^k*A := by
  rw [table_generation_storage_previous,table_exp_storage_previous]
  apply (gaussian_stored_table_footprint_bound b k).trans
  have h := Nat.mul_le_mul_left (2^k) (show 2*b+k+8 ≤ 128*A by omega)
  exact h.trans_eq (by ring)

theorem table_generation_prepared_peak (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) (A : ℕ)
    (hA : 16 ≤ A) (hk : p.k+16 ≤ A)
    (h1 : p.first ≤ 32*A) (h2 : p.log ≤ 32*A) (h3 : p.half ≤ 32*A) (h4 : p.last ≤ 32*A) :
    (generalFloorPreparedTableGenerationRun d p source).peak ≤
      2*tableGenerationPlanWords p + gaussianOuterSetupWords (gaussianOuterSetupScan p).value +
        gaussianVectorFootprint source+(d+1).size+16+1408*2^p.k*A+(2:ℕ)^88*A^4 := by
  have t1 := generation_table_plan_bound p.first p.k A hA h1 hk
  have t2 := generation_table_plan_bound p.log p.k A hA h2 hk
  have t3 := generation_table_plan_bound p.half p.k A hA h3 hk
  have t4 := generation_table_plan_bound p.last p.k A hA h4 hk
  have f1 := generation_table_plan_footprint p.first p.k A h1 hk
  have f2 := generation_table_plan_footprint p.log p.k A h2 hk
  have f3 := generation_table_plan_footprint p.half p.k A h3 hk
  have h := sequential_four_bound _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 f1 f2 f3
  dsimp only [generalFloorPreparedTableGenerationRun,GaussianParameterValues.precisions]
  rw [gaussian_outer_setup_lifetime_previous]
  have hh := Nat.add_le_add_left h
    (2*tableGenerationPlanWords p + gaussianOuterSetupWords (gaussianOuterSetupScan p).value + gaussianVectorFootprint source+(d+1).size+16)
  exact hh.trans_eq (by ring)

theorem table_generation_plan_words_envelope (p : GaussianParameterValues) (A : ℕ)
    (hs : p.s ≤ A) (hk : p.k ≤ A) (hv : p.v ≤ A)
    (h1 : p.first ≤ 32*A) (h2 : p.log ≤ 32*A) (h3 : p.half ≤ 32*A) (h4 : p.last ≤ 32*A)
    (he : p.exponent ≤ 33*A) (hA : 16 ≤ A) : tableGenerationPlanWords p ≤ 256*A := by
  have size (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have a := size p.s
  have b := size p.k
  have c := size p.v
  have d := size p.first
  have e := size p.log
  have f := size p.half
  have g := size p.last
  have h := size p.exponent
  dsimp only [tableGenerationPlanWords]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
