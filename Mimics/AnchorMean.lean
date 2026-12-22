module

public import Mimics.AnchorCancellation
public import Mimics.AnchorSeparation

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {P : Measure Counts}
  (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)

def readTest (y : ℝ) (N : Counts) := (grid ha y N).factorialSum F

theorem read_int (hp : Sampled a P) (y : ℝ) : Integrable (readTest ha F y) P := by
  let _ := hp.1
  exact (series_int ha y F).congr (hp.2.1.mono fun _ hn => (label_series ha y F hn).2.symm)

def partMean (P : Measure Counts) (S : Piece) (y : ℝ) :=
  (pulse y:ℂ) * ∫ N in Binary.occupied S.val, readTest ha F y N ∂P

def rowMean (P : Measure Counts) (S : Piece) (z : Sites r) (y : ℝ) :=
  slide (dilated F a ha) y (vec z) * (P.real (active z ∩ Binary.occupied S.val):ℂ)

theorem part_series (hp : Sampled a P) (S : Piece) (y : ℝ) :
    partMean ha F P S y = ∑' z, rowMean ha F P S z y := by
  let _ := hp.1
  let W := Binary.occupied S.val
  let t (z : Sites r) := W.indicator (term a y F z)
  have hi (z) : Integrable (t z) P := (term_int _ _ _ _).indicator (Binary.occupied_meas _)
  have ht : Summable (fun z => ∫ N, ‖t z N‖ ∂P) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (norm_series (P:=P) ha y F)
    intro z
    refine integral_mono (hi z).norm (term_int _ _ _ _).norm fun N => ?_
    by_cases h : N ∈ W <;> simp [t,h]
  have he : W.indicator (readTest ha F y) =ᵐ[P] (fun N => ∑' z, t z N) := by
    filter_upwards [hp.2.1] with N hN
    by_cases h : N ∈ W
    · simp only [t,Set.indicator_of_mem h]
      exact (label_series ha y F hN).2
    · simp [t,h]
  rw [partMean,←integral_indicator (Binary.occupied_meas _),integral_congr_ae he,
    ←integral_tsum_of_summable_integral_norm hi ht,←tsum_mul_left]
  apply tsum_congr
  intro z
  have he' : t z = (active z ∩ W).indicator (fun _ => F (loc a y z)) := by
    funext N
    by_cases hw : N ∈ W <;> by_cases hz : N ∈ active z <;> simp [t,term,hw,hz]
  rw [he',integral_indicator_const _ ((active_meas _).inter (Binary.occupied_meas _)),
    rowMean,slide,dilated_apply,loc_eq,Complex.real_smul]
  ring

theorem row_bound [IsProbabilityMeasure P] (S : Piece) (z : Sites r) (y : ℝ) :
    ‖rowMean ha F P S z y‖ ≤ cost (dilated F a ha) y * radial (vec z) := by
  rw [rowMean,norm_mul,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (slide_bound _ _ _)
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

theorem row_meas (P : Measure Counts) (S : Piece) (z : Sites r) :
    Measurable (rowMean ha F P S z) :=
  (((slide_cont (dilated F a ha)).comp (continuous_id.prodMk (continuous_const (y:=vec z)))
    ).mul continuous_const).measurable

theorem part_int (hp : Sampled a P) (S : Piece) :
    Integrable (partMean ha F P S) := by
  let _ := hp.1
  have he : partMean ha F P S = fun y => ∑' z, rowMean ha F P S z y :=
    funext (part_series ha F hp S)
  rw [he]
  apply ((cost_int (dilated F a ha)).mul_const (∑' z : Sites r, radial (vec z))).mono'
    (Measurable.tsum (row_meas ha F P S)).aestronglyMeasurable
  filter_upwards with y
  rw [←tsum_mul_left]
  have h := (summable_radial r).mul_left (cost (dilated F a ha) y)
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => row_bound ha F S z y (P:=P)) h
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum (fun z => row_bound ha F S z y) h)

theorem part_zero (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) (S : Piece) : (∫ y, partMean ha F P S y) = 0 := by
  let _ := hp.1
  let D := dilated F a ha
  have hi (z) : Integrable (rowMean ha F P S z) :=
    (slide_int D (vec z)).mul_const _
  have ht : Summable (fun z => ∫ y, ‖rowMean ha F P S z y‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((summable_radial r).mul_left (∫ y, cost D y))
    intro z
    rw [←integral_mul_const]
    exact integral_mono (hi z).norm ((cost_int D).mul_const _) (row_bound ha F S z)
  simp_rw [part_series ha F hp S]
  rw [←integral_tsum_of_summable_integral_norm hi ht]
  simp only [rowMean,integral_mul_const]
  exact anchored_zero ⟨ha,hu⟩ hw hf hr hp S

end Mimics.Coupling
