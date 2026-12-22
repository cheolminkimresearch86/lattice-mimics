module

public import Mimics.AnchorMean

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {P : Measure Counts} (ha : 0 < a)
  (F : SchwartzMap (Coordinates r) ℂ) (c : Coeff)

def weighted (P : Measure Counts) (y : ℝ) :=
  (pulse y:ℂ) * ∫ N, (base c N:ℂ) * readTest ha F y N ∂P

theorem weighted_eq (hp : Sampled a P) (y : ℝ) :
    weighted ha F c P y = ∑ S, (c S:ℂ) * partMean ha F P S y := by
  let g (S : Piece) := (Binary.occupied S.val).indicator
    (fun N => (c S:ℂ) * readTest ha F y N)
  have he (N) : (base c N:ℂ) * readTest ha F y N = ∑ S, g S N := by
    rw [base,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : N ∈ Binary.occupied S.val <;> simp [g,h]
  have hi (S) : Integrable (g S) P :=
    ((read_int ha F hp y).const_mul _).indicator (Binary.occupied_meas _)
  unfold weighted
  simp_rw [he]
  rw [integral_finsetSum _ (fun S _ => hi S),mul_sum]
  apply sum_congr rfl
  intro S _
  unfold g partMean
  rw [integral_indicator (Binary.occupied_meas _),integral_const_mul]
  ring

theorem weighted_int_all (hp : Sampled a P) : Integrable (weighted ha F c P) := by
  rw [funext (weighted_eq ha F c hp)]
  exact integrable_finsetSum _ fun S _ => (part_int ha F hp S).const_mul _

theorem weighted_zero (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) : (∫ y, weighted ha F c P y) = 0 := by
  simp_rw [weighted_eq ha F c hp]
  rw [integral_finsetSum _ (fun S _ => (part_int ha F hp S).const_mul _)]
  exact sum_eq_zero fun S _ => by rw [integral_const_mul,part_zero ha F hu hw hp hr hf,mul_zero]

theorem cells_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (j : ℤ) :
    (∫ y in Set.Ico (j:ℝ) (j+1), g y) = ∫ θ, g (θ+j) ∂uniform := by
  rw [uniform,←integral_indicator measurableSet_Ico,←integral_indicator measurableSet_Ico,
    ←integral_add_right_eq_self ((Set.Ico (j:ℝ) (j+1)).indicator g) (j:ℝ)]
  apply integral_congr_ae
  filter_upwards with θ
  have he : θ+j ∈ Set.Ico (j:ℝ) (j+1) ↔ θ ∈ Set.Ico (0:ℝ) 1 := by
    simp only [Set.mem_Ico]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  by_cases h : θ ∈ Set.Ico (0:ℝ) 1
  · rw [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (he.not.mpr h),Set.indicator_of_notMem h]

theorem integrate_lattice {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ θ, ∑' j : ℤ, g (θ+j) ∂uniform) = ∫ y, g y := by
  have hs := hasSum_integral_iUnion (fun _ : ℤ => measurableSet_Ico)
    (Set.pairwise_disjoint_Ico_intCast ℝ) (hg.integrableOn
      (s:=⋃ j : ℤ, Set.Ico (j:ℝ) (j+1)))
  rw [iUnion_Ico_intCast, setIntegral_univ] at hs
  have hh : Summable (fun j : ℤ => ∫ θ, ‖g (θ+j)‖ ∂uniform) := by
    have hh := hasSum_integral_iUnion (fun _ : ℤ => measurableSet_Ico)
      (Set.pairwise_disjoint_Ico_intCast ℝ) (hg.norm.integrableOn
        (s:=⋃ j : ℤ, Set.Ico (j:ℝ) (j+1)))
    apply hh.summable.congr
    intro j
    exact cells_integral (fun y => ‖g y‖) j
  have hi (j : ℤ) : Integrable (fun θ => g (θ+j)) uniform := (hg.comp_add_right (j:ℝ)).integrableOn
  rw [←integral_tsum_of_summable_integral_norm hi hh]
  exact (tsum_congr (fun j => (cells_integral g j).symm)).trans hs.tsum_eq

end Mimics.Coupling
